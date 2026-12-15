# lean4-gpu-primitives

[![Lean 4 Build & Axiom Audit](https://github.com/saurabhghatnekar/lean4-gpu-primitives/actions/workflows/ci.yml/badge.svg)](https://github.com/saurabhghatnekar/lean4-gpu-primitives/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0-18181B.svg)](https://github.com/leanprover/lean4)
[![License](https://img.shields.io/badge/License-Apache_2.0-D4480F.svg)](LICENSE)

Zero-dependency Lean 4 (`v4.36.0`) formal verification primitives for low-level GPU kernels (NVIDIA Hopper / Blackwell SM90 / SM100 PTX, Triton TLX, and CUTLASS/CuTe).

Built to compile in seconds in CI with **no Mathlib dependency**, **no floating-point axioms**, **no `sorry`**, and **no `native_decide`**, backed by a compiled executable conformance oracle (**211,516 live Lean evaluations** checked bit-for-bit against independent IEEE-754, OCP FP8, and CuTe reference math on every push).

## Why This Package Exists

Standard `N(0, 1)` GPU microbenchmarks rarely expose the exact failure modes that break production kernels: bit-packing borrow-wraps on extreme logits (see [facebookexperimental/triton#5970](https://github.com/facebookexperimental/triton/issues/5970)), subnormal-to-normal carry transitions, OCP `E4M3FN` vs. `E5M2` finite bounds, SMEM XOR swizzle aliasing / bank conflicts, or asynchronous `mbarrier` phase-aliasing races.

Most formal verification libraries pull in heavy Mathlib dependencies that take minutes to build in CI, so GPU engineers skip them. This Lake package provides **7 focused, dependency-free modules (78 CI-audited theorems)** that compile on a standard CPU runner in seconds.

## Modules & Verified Primitives (`v0.2.1`)

| Module | Scope | Key Machine-Checked Theorems |
| :--- | :--- | :--- |
| `GpuPrimitives.BF16` | Exact 16-bit IEEE-754 BF16 (`Bits16`), scaled dyadic `bf16ScaledNat x = val(x) * 2^133`, `rneDivPow2`, and Stage-2 BF16 `exp2` RNE | `bf16ScaledNat_pos_of_isPosFinite`, `bf16ScaledNat_mono`, `stage2_lower_sat`, `stage2_upper_sat`, `subnormalStage2_step_mono`, `normalBaseStage2_step_mono`, `stage2_subnormal_to_normal`, `stage2_exp_boundary` |
| `GpuPrimitives.FP16` | Exact 16-bit IEEE-754 Binary16 (`1-5-10`, bias `15`), scaled dyadic `fp16ScaledNat x = val(x) * 2^24`, max finite `0x7BFF = 65504` | `fp16ScaledNat_one`, `fp16ScaledNat_maxFinite`, `fp16_inf_not_finite`, `fp16ScaledNat_pos_of_isPosFinite`, `fp16ScaledNat_mono`, `fp16_max_bound` |
| `GpuPrimitives.FP8` | OCP FP8 `E4M3FN` (no Inf, max `448`, scale `2^9`), `E5M2` (IEEE Inf/NaN, max `57344`, scale `2^16`), and Blackwell MXFP8 `UE8M0` exponent block scales | `e4m3_nonneg_finite_iff`, `e4m3ScaledNat_mono`, `e4m3_max_bound`, `e5m2ScaledNat_mono`, `e5m2_max_bound`, `ue8m0ScaledNat_strict_mono`, `mxfp8_e4m3_block_bound` |
| `GpuPrimitives.FP32Sat` | PTX hardware `[0.0, 1.0]` saturation (`UnitSat` for `fma.rn.sat.f32`), `rneDiv_mono`, and magic FP32 (`0x4B400000`) + `prmt.b32 0x5410` packing for any `span < 65536` | `rneDiv_le_bound`, `rneDiv_mono`, `magicPrmt_eq_offset`, `magicPrmt_le_span`, `magicPrmt_zero`, `magicPrmt_one`, `magicPrmt_mono`, plus `0x7B00` BF16 instantiations |
| `GpuPrimitives.TmaSwizzle` | Generic CuTe `Swizzle<B, M, S>` over `BitVec w` (`B <= S`), NVIDIA TMA `SWIZZLE_32B`/`64B`/`128B` involutions, and 16B atom SMEM bank-conflict freedom | `cuteSwizzle_involutive`, `cuteSwizzle_injective`, `tmaSwizzle32B`/`64B`/`128B_involutive`, `swizzle128B_row_conflict_free`, `swizzle128B_col_conflict_free`, `swizzle128B_tile_injective` |
| `GpuPrimitives.BarrierProtocol` | Generic `N`-slot TMA/MMA `mbarrier` ring buffers, generic 0-axiom topological-rank DAG acyclicity (plus 2-CTA `SWAP_Q1_V0`), and Hardware CLC phase lockstep | `ring_phase_flips_every_lap`, `ring_reach_safe`, `ring_no_overwrite`, `ring_deadlock_free`, `dag_acyclic_of_rank`, `swapQ1V0_acyclic` (0 axioms), `clc_phase_lockstep` |
| `GpuPrimitives.RowSumBounds` | Generic exact dyadic row-sum overflow/underflow certificate soundness over any non-negative scaled weight function `w : α -> Nat` | `sumWeights_ge_member`, `sumWeights_overflow_certificate`, `sumWeights_le_length_mul`, `sumWeights_underflow_certificate`, `sumWeights_mono`, `bf16_clamped_overflow_soundness`, `bf16_clamped_underflow_soundness` |

## Executable Conformance Oracle

Formal proofs are only as trustworthy as the correspondence between the Lean model and real IEEE-754 / OCP / hardware bit semantics. To close the specification-to-hardware gap directly in CI, `Conformance.lean` compiles as a native Lean 4 executable (`lake build conformance`) that runs the actual functions in `GpuPrimitives` and diffs **211,516 live Lean outputs** against independent Python `struct`, exact `Fraction`, OCP FP8, and CuTe C++ reference formulas (`tests/test_conformance.py`, plus optional `torch` dtype cross-checks when PyTorch is installed):

- `bf16ScaledNat`: all `32,640` non-negative finite BF16 patterns (`0x0000..0x7F7F`)
- `stage2Clamped`: all `31,489` clamped Stage-1 BF16 patterns (`0x0000..0x7B00`)
- `fp16ScaledNat`: all `31,744` non-negative finite Binary16 patterns (`0x0000..0x7BFF`)
- `e4m3ScaledNat`, `e5m2ScaledNat`, `ue8m0ScaledNat`: all `127`, `124`, and `255` non-negative finite OCP FP8 / MXFP8 encodings
- `stage1Prmt`: all `65,537` exact FP32 dyadic fractions `num / 65536` across `[0.0, 1.0]` (including `256` exact half-ULP ties-to-even)
- `tmaSwizzle32B/64B/128B` and `swizzle128BAtom`: `49,152` SMEM byte offsets + all `64` 16B-atom coordinates verified across all 32 SMEM banks
- `bufIdx`, `bufPhase`, `clcProducerPhase`, `clcConsumerPhase`: `384` ring-buffer and CLC phase lockstep checks

## Quickstart

Requires [elan](https://github.com/leanprover/elan) (automatically installs the pinned toolchain in `lean-toolchain`).

```bash
lake build
lake env lean scripts/audit_axioms.lean
lake build conformance && python3 tests/test_conformance.py
```

### Use as a Lake Dependency

Add to your project's `lakefile.toml`:

```toml
[[require]]
name = "lean4-gpu-primitives"
git = "https://github.com/saurabhghatnekar/lean4-gpu-primitives"
rev = "main"
```

Then import what you need in Lean 4:

```lean
import GpuPrimitives

open GpuPrimitives.BF16
open GpuPrimitives.FP16
open GpuPrimitives.FP8
open GpuPrimitives.FP32Sat
open GpuPrimitives.TmaSwizzle
open GpuPrimitives.BarrierProtocol
open GpuPrimitives.RowSumBounds
```

## Ecosystem & Scope

`lean4-gpu-primitives` is designed to complement, not replace, compiled IR / assembly analyzers and compiler-level verifiers in the Lean 4 GPU ecosystem:

| Project | Primary Layer & Strength | Relationship to `lean4-gpu-primitives` |
| :--- | :--- | :--- |
| **[TileCert](https://github.com/djsaunde/tilecert)** | Static Lean 4 analyzer for compiled `.ptx`, AMDGPU `.s`, and Triton/Gluon `.ttgir` shared-memory layouts, bank conflicts, TMA/TMEM descriptors, and conflict-free rewrite synthesis (calibrated against `ncu` / `rocprofv3`). | Explicitly excludes floating-point functional arithmetic and cross-warp `mbarrier` protocols: the exact layers where `lean4-gpu-primitives` provides reusable bit-level FP/PTX specs and async barrier state machines. |
| **[TensorLean](https://arxiv.org/abs/2612.05654)** | End-to-end tensor program and GPU compilation verification in Lean. | Targets full tensor-compiler lowering pipelines rather than standalone zero-dependency PTX/BF16/FP8/barrier kernel primitives. |
| **[Meta `lean_kernel_verify`](https://github.com/facebookresearch/lean_kernel_verify)** | Research framework for formal GPU kernel verification in Lean 4. | Focused on kernel-level equivalence proofs rather than a drop-in Lake primitive library for bit-packed low-precision arithmetic and hardware saturation guards. |
| **`lean4-gpu-primitives`** (this repo) | Zero-dependency Lake library for exact low-precision FP bit arithmetic (`BF16`/`FP16`/`FP8`/`UE8M0`), PTX `fma.rn.sat.f32` + `prmt` packing, dyadic row-sum guards, CuTe/TMA swizzle algebra, and `mbarrier`/CLC protocols. | Pairs directly with `TileCert` (for compiled `.ptx`/`.ttgir` layout & bank-conflict audits) and `cuobjdump --dump-sass` / live GPU tests (for post-`ptxas` lowering checks). |

## Verification Scope (Honest Boundary)

This library verifies **formal mathematical, bit-level, and state-machine specifications** of PTX arithmetic, TMA XOR swizzles, scaled dyadic sum guards, and asynchronous `mbarrier`/CLC protocols, cross-checked against independent IEEE-754 / OCP / CuTe references via the executable conformance oracle. It does **not** verify semantics-preserving compiler lowering from Triton/CUDA source down to SASS binaries; pair these proofs with compiled PTX/TTGIR analyzers like [TileCert](https://github.com/djsaunde/tilecert), `cuobjdump --dump-sass` codegen checks, and live GPU testing.

## License

Apache License 2.0. See [LICENSE](LICENSE).
