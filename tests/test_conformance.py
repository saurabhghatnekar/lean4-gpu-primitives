#!/usr/bin/env python3
"""
Executable Differential Conformance Suite for lean4-gpu-primitives.

Executes the compiled Lean 4 binary (`.lake/build/bin/conformance`) and checks
100% bit-exact agreement between the actual Lean 4 definitions and independent
reference implementations built on Python's IEEE-754 `struct`, exact `Fraction`
arithmetic, OCP FP8 v1.0 / MX v1.0 bit-layout rules, and CuTe `Swizzle<B, M, S>`
bit formulas (plus optional PyTorch cross-checks when `torch` is installed).
"""

from __future__ import annotations

import os
import struct
import subprocess
import sys
from fractions import Fraction
from pathlib import Path


def ref_bf16_scaled_nat(bits: int) -> int:
    """Independent IEEE-754 BF16 -> exact val * 2^133 via binary32 struct unpack."""
    f32_bits = bits << 16
    val = struct.unpack("<f", struct.pack("<I", f32_bits))[0]
    frac = Fraction(val)
    scaled = frac * (1 << 133)
    assert scaled.denominator == 1, f"Non-integer BF16 scaled value for 0x{bits:04x}"
    return scaled.numerator


def _round_bf16_rne_exact(val: Fraction) -> int:
    """Exact IEEE-754 round-to-nearest-even from non-negative rational to BF16 bits."""
    if val <= 0:
        return 0
    # Subnormal threshold: 2^-126; subnormal ULP: 2^-133
    min_normal = Fraction(1, 1 << 126)
    if val < min_normal:
        scaled = val * (1 << 133)
        q = scaled.numerator // scaled.denominator
        rem = scaled.numerator % scaled.denominator
        twice_rem = 2 * rem
        if twice_rem > scaled.denominator or (twice_rem == scaled.denominator and (q & 1)):
            q += 1
        if q == 128:
            return 0x0080  # rounds up to min normal
        return q
    # Find unbiased exponent e_unbiased such that 2^e <= val < 2^(e+1)
    # Using exact bit_length of numerator / denominator
    num, den = val.numerator, val.denominator
    e = num.bit_length() - den.bit_length()
    if (num << max(0, -e)) < (den << max(0, e)):
        e -= 1
    elif (num << max(0, -(e + 1))) >= (den << max(0, e + 1)):
        e += 1
    # Mantissa scaled to [128, 256): val / 2^(e - 7)
    shift = e - 7
    if shift >= 0:
        scaled = Fraction(num, den << shift)
    else:
        scaled = Fraction(num << (-shift), den)
    q = scaled.numerator // scaled.denominator
    rem = scaled.numerator % scaled.denominator
    twice_rem = 2 * rem
    if twice_rem > scaled.denominator or (twice_rem == scaled.denominator and (q & 1)):
        q += 1
    if q == 256:
        q = 128
        e += 1
    biased_e = e + 127
    if biased_e >= 0xFF:
        return 0x7F80
    return (biased_e << 7) | (q - 128)


def ref_stage2_clamped(pk: int) -> int:
    """Independent exact reference for PTX `add.s16 pk, 0x0040; fma.rn.relu.bf16(u, 0x3f3b, pk)`."""
    u_bits = (pk + 0x0040) & 0xFFFF
    u_val = Fraction(struct.unpack("<f", struct.pack("<I", u_bits << 16))[0])
    c0_val = Fraction(struct.unpack("<f", struct.pack("<I", 0x3F3B << 16))[0])
    pk_val = Fraction(struct.unpack("<f", struct.pack("<I", pk << 16))[0])
    exact_fma = u_val * c0_val + pk_val
    return _round_bf16_rne_exact(exact_fma)


def ref_fp16_scaled_nat(bits: int) -> int:
    """Independent IEEE-754 Binary16 -> exact val * 2^24 via struct('<e')."""
    val = struct.unpack("<e", struct.pack("<H", bits))[0]
    scaled = Fraction(val) * (1 << 24)
    assert scaled.denominator == 1, f"Non-integer FP16 scaled value for 0x{bits:04x}"
    return scaled.numerator


def ref_e4m3_scaled_nat(bits: int) -> int:
    """Independent OCP FP8 E4M3FN v1.0 reference (bias 7, no Inf, scale 2^9)."""
    e = (bits >> 3) & 0xF
    m = bits & 0x7
    val = Fraction(m, 1 << 9) if e == 0 else Fraction(8 + m, 8) * Fraction(2) ** (e - 7)
    scaled = val * (1 << 9)
    assert scaled.denominator == 1
    return scaled.numerator


def ref_e5m2_scaled_nat(bits: int) -> int:
    """Independent OCP FP8 E5M2 v1.0 reference (bias 15, IEEE Inf/NaN, scale 2^16)."""
    e = (bits >> 2) & 0x1F
    m = bits & 0x3
    val = Fraction(m, 1 << 16) if e == 0 else Fraction(4 + m, 4) * Fraction(2) ** (e - 15)
    scaled = val * (1 << 16)
    assert scaled.denominator == 1
    return scaled.numerator


def ref_stage1_prmt_fp32(num: int) -> int:
    """Independent IEEE-754 FP32 `fma.rn.f32(num/65536, 31488.0f, 12582912.0f)` low 16 bits."""
    # Exact FP32 arithmetic: u = num / 65536 has <= 17 sig bits, 31488 = 123 * 2^8 has 7 sig bits,
    # so u * 31488.0 is exact in binary32 and adding 12582912.0f performs exact FP32 RNE.
    u_f32 = struct.unpack("<f", struct.pack("<f", num / 65536.0))[0]
    prod_f32 = struct.unpack("<f", struct.pack("<f", u_f32 * 31488.0))[0]
    res_f32 = struct.unpack("<f", struct.pack("<f", prod_f32 + 12582912.0))[0]
    bits_u32 = struct.unpack("<I", struct.pack("<f", res_f32))[0]
    return bits_u32 & 0xFFFF


def ref_cute_swizzle(B: int, M: int, S: int, a: int) -> int:
    """Independent CuTe C++ `Swizzle<B, M, S>::apply(a)` formula (`cute/swizzle.hpp`)."""
    bit_msk = (1 << B) - 1
    yyy_msk = bit_msk << (M + max(0, S))
    return a ^ ((a & yyy_msk) >> S)


def optional_torch_crosscheck(bf16_vals: dict[int, int], fp16_vals: dict[int, int],
                              e4m3_vals: dict[int, int], e5m2_vals: dict[int, int]) -> int:
    """If PyTorch is installed locally, cross-check Lean outputs directly against torch dtypes."""
    try:
        import torch  # type: ignore
    except ImportError:
        return 0

    checks = 0
    # BF16
    u16 = torch.arange(0, 0x7F80, dtype=torch.int32).to(torch.uint16)
    f64 = u16.view(torch.bfloat16).to(torch.float64).tolist()
    for x, v in enumerate(f64):
        assert Fraction(v) * (1 << 133) == bf16_vals[x], f"torch BF16 mismatch at 0x{x:04x}"
        checks += 1

    # FP16
    u16 = torch.arange(0, 0x7C00, dtype=torch.int32).to(torch.uint16)
    f64 = u16.view(torch.float16).to(torch.float64).tolist()
    for x, v in enumerate(f64):
        assert Fraction(v) * (1 << 24) == fp16_vals[x], f"torch FP16 mismatch at 0x{x:04x}"
        checks += 1

    # FP8 E4M3FN
    if hasattr(torch, "float8_e4m3fn"):
        u8 = torch.arange(0, 0x7F, dtype=torch.uint8)
        f64 = u8.view(torch.float8_e4m3fn).to(torch.float64).tolist()
        for x, v in enumerate(f64):
            assert Fraction(v) * (1 << 9) == e4m3_vals[x], f"torch E4M3FN mismatch at 0x{x:02x}"
            checks += 1

    # FP8 E5M2
    if hasattr(torch, "float8_e5m2"):
        u8 = torch.arange(0, 0x7C, dtype=torch.uint8)
        f64 = u8.view(torch.float8_e5m2).to(torch.float64).tolist()
        for x, v in enumerate(f64):
            assert Fraction(v) * (1 << 16) == e5m2_vals[x], f"torch E5M2 mismatch at 0x{x:02x}"
            checks += 1

    return checks


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    exe = repo_root / ".lake" / "build" / "bin" / "conformance"
    if not exe.exists():
        print(f"ERROR: Lean conformance binary not found at {exe}. Run `lake build conformance` first.", file=sys.stderr)
        return 1

    proc = subprocess.run([str(exe)], capture_output=True, text=True, check=True)
    lines = proc.stdout.splitlines()

    counts: dict[str, int] = {
        "bf16": 0,
        "stage2": 0,
        "fp16": 0,
        "e4m3": 0,
        "e5m2": 0,
        "ue8m0": 0,
        "fp32sat": 0,
        "tma": 0,
        "atom": 0,
        "ring": 0,
        "clc": 0,
    }
    bf16_vals: dict[int, int] = {}
    fp16_vals: dict[int, int] = {}
    e4m3_vals: dict[int, int] = {}
    e5m2_vals: dict[int, int] = {}
    atom_grid: dict[tuple[int, int], int] = {}

    for line in lines:
        parts = line.split()
        tag = parts[0]
        if tag == "bf16":
            x, got = int(parts[1]), int(parts[2])
            exp = ref_bf16_scaled_nat(x)
            assert got == exp, f"BF16 mismatch at 0x{x:04x}: lean={got} ref={exp}"
            bf16_vals[x] = got
            counts["bf16"] += 1
        elif tag == "stage2":
            pk, got = int(parts[1]), int(parts[2])
            exp = ref_stage2_clamped(pk)
            assert got == exp, f"Stage2 mismatch at 0x{pk:04x}: lean=0x{got:04x} ref=0x{exp:04x}"
            counts["stage2"] += 1
        elif tag == "fp16":
            x, got = int(parts[1]), int(parts[2])
            exp = ref_fp16_scaled_nat(x)
            assert got == exp, f"FP16 mismatch at 0x{x:04x}: lean={got} ref={exp}"
            fp16_vals[x] = got
            counts["fp16"] += 1
        elif tag == "e4m3":
            x, got = int(parts[1]), int(parts[2])
            exp = ref_e4m3_scaled_nat(x)
            assert got == exp, f"E4M3FN mismatch at 0x{x:02x}: lean={got} ref={exp}"
            e4m3_vals[x] = got
            counts["e4m3"] += 1
        elif tag == "e5m2":
            x, got = int(parts[1]), int(parts[2])
            exp = ref_e5m2_scaled_nat(x)
            assert got == exp, f"E5M2 mismatch at 0x{x:02x}: lean={got} ref={exp}"
            e5m2_vals[x] = got
            counts["e5m2"] += 1
        elif tag == "ue8m0":
            e, got = int(parts[1]), int(parts[2])
            exp = 1 << e
            assert got == exp, f"UE8M0 mismatch at {e}: lean={got} ref={exp}"
            counts["ue8m0"] += 1
        elif tag == "fp32sat":
            num, got = int(parts[1]), int(parts[2])
            exp = ref_stage1_prmt_fp32(num)
            assert got == exp, f"FP32Sat stage1Prmt mismatch at {num}/65536: lean=0x{got:04x} ref=0x{exp:04x}"
            counts["fp32sat"] += 1
        elif tag == "tma":
            a, s32, s64, s128 = int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4])
            assert s32 == ref_cute_swizzle(1, 4, 3, a), f"TMA 32B mismatch at {a}"
            assert s64 == ref_cute_swizzle(2, 4, 3, a), f"TMA 64B mismatch at {a}"
            assert s128 == ref_cute_swizzle(3, 4, 3, a), f"TMA 128B mismatch at {a}"
            counts["tma"] += 3
        elif tag == "atom":
            r, c, out = int(parts[1]), int(parts[2]), int(parts[3])
            assert out == (c ^ r), f"swizzle128BAtom mismatch at ({r}, {c}): lean={out}"
            atom_grid[(r, c)] = out
            counts["atom"] += 1
        elif tag == "ring":
            n, step, idx, phase = int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4])
            assert idx == step % n and phase == (step // n) % 2, f"Ring mismatch at N={n}, step={step}"
            counts["ring"] += 1
        elif tag == "clc":
            t, prod, cons = int(parts[1]), int(parts[2]), int(parts[3])
            assert prod == (t + 1) % 2 and cons == t % 2 and (prod ^ cons) == 1, f"CLC mismatch at t={t}"
            counts["clc"] += 1
        else:
            raise AssertionError(f"Unknown oracle record tag: {tag}")

    # Verify exact expected domain cardinalities
    expected_counts = {
        "bf16": 32640,
        "stage2": 31489,
        "fp16": 31744,
        "e4m3": 127,
        "e5m2": 124,
        "ue8m0": 255,
        "fp32sat": 65537,
        "tma": 49152,
        "atom": 64,
        "ring": 320,
        "clc": 64,
    }
    assert counts == expected_counts, f"Domain count mismatch: got={counts} expected={expected_counts}"

    # Verify SMEM 32-bank conflict freedom on the emitted SWIZZLE_128B atom grid
    for r in range(8):
        banks = {b for c in range(8) for b in range(atom_grid[(r, c)] * 4, atom_grid[(r, c)] * 4 + 4)}
        assert len(banks) == 32, f"Row {r} bank conflict in SWIZZLE_128B"
    for c in range(8):
        banks = {b for r in range(8) for b in range(atom_grid[(r, c)] * 4, atom_grid[(r, c)] * 4 + 4)}
        assert len(banks) == 32, f"Col {c} bank conflict in SWIZZLE_128B"

    total = sum(counts.values())
    torch_checks = optional_torch_crosscheck(bf16_vals, fp16_vals, e4m3_vals, e5m2_vals)
    print(f"PASS: {total:,} live Lean 4 oracle evaluations matched IEEE-754 / OCP FP8 / CuTe / PTX references bit-for-bit.")
    for k, v in counts.items():
        print(f"  - {k:8s}: {v:,} / {v:,} bit-exact")
    if torch_checks:
        print(f"  - torch   : {torch_checks:,} / {torch_checks:,} extra dtype cross-checks")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
