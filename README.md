# lean4-gpu-primitives

[![Lean 4 Build & Axiom Audit](https://github.com/saurabhghatnekar/lean4-gpu-primitives/actions/workflows/ci.yml/badge.svg)](https://github.com/saurabhghatnekar/lean4-gpu-primitives/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.36.0-18181B.svg)](https://github.com/leanprover/lean4)
[![License](https://img.shields.io/badge/License-Apache_2.0-D4480F.svg)](LICENSE)

Zero-dependency Lean 4 (`v4.36.0`) formal verification primitives for low-level GPU kernels (NVIDIA Hopper / Blackwell SM90 / SM100 PTX, Triton TLX, and CUTLASS).

Built to compile in seconds in CI with **no Mathlib dependency**, **no floating-point axioms**, **no `sorry`**, and **no `native_decide`**.

## Why This Package Exists

When writing warp-specialized GPU kernels with inline PTX bit-packing (`fma.rn.sat.f32`, `prmt.b32`, BF16 RNE) or multi-slot asynchronous `mbarrier` rings and Hardware Cluster Launch Control (CLC), random testing only samples a tiny subset of the `2^32` FP32 input space and warp scheduling interleavings.

This library extracts the reusable, domain-agnostic formal building blocks from Blackwell FlashAttention verification into a small standalone Lake package so any GPU kernel repository can prove bit-level numerical bounds and barrier safety inside standard CPU CI.

## Modules & Verified Primitives

| Module | Scope | Key Machine-Checked Theorems |
| :--- | :--- | :--- |
| `GpuPrimitives.BF16` | Exact 16-bit IEEE-754 BF16 representation (`Bits16`), scaled dyadic value `bf16ScaledNat x = val(x) * 2^133`, exact `rneDivPow2`, and Stage-2 BF16 `exp2` RNE model | `bf16ScaledNat_pos_of_isPosFinite`, `bf16ScaledNat_mono`, `stage2_lower_sat`, `stage2_upper_sat`, `subnormalStage2_step_mono`, `normalBaseStage2_step_mono`, `stage2_subnormal_to_normal`, `stage2_exp_boundary` |
| `GpuPrimitives.FP32Sat` | PTX hardware `[0.0, 1.0]` saturation (`UnitSat` for `fma.rn.sat.f32`), generic `rneDiv` monotonicity, and magic FP32 (`0x4B400000`) + `prmt.b32 0x5410` bit-packing for any `span < 65536` | `rneDiv_le_bound`, `rneDiv_mono`, `magicPrmt_eq_offset`, `magicPrmt_le_span`, `magicPrmt_zero`, `magicPrmt_one`, `magicPrmt_mono`, plus concrete `0x7B00` BF16 instantiations |
| `GpuPrimitives.BarrierProtocol` | Generic `N`-slot TMA/MMA `mbarrier` ring buffers, generic topological-rank DAG acyclicity, worked 2-CTA `SWAP_Q1_V0` proof, and Hardware CLC phase lockstep | `ring_phase_flips_every_lap`, `ring_reach_safe`, `ring_no_overwrite`, `ring_deadlock_free`, `dag_acyclic_of_rank`, `swapQ1V0_acyclic` (0 axioms), `clc_phase_lockstep` |

## Quickstart

Requires [elan](https://github.com/leanprover/elan) (which automatically fetches the pinned toolchain in `lean-toolchain`).

```bash
lake build
lake env lean scripts/audit_axioms.lean
```

### Use as a Lake Dependency

Add to your project's `lakefile.toml`:

```toml
[[require]]
name = "lean4-gpu-primitives"
git = "https://github.com/saurabhghatnekar/lean4-gpu-primitives"
rev = "main"
```

Then import in Lean 4:

```lean
import GpuPrimitives

open GpuPrimitives.BF16
open GpuPrimitives.FP32Sat
open GpuPrimitives.BarrierProtocol
```

## Verification Scope (Honest Boundary)

This library verifies **formal mathematical and state-machine models** of PTX bit-level arithmetic, scaled dyadic sum bounds, and asynchronous `mbarrier`/CLC protocols. It does **not** prove semantics-preserving compilation from Triton/CUDA source down to SASS binaries; pair these specification proofs with `cuobjdump --dump-sass` / PTX codegen audits and live GPU testing.

## License

Apache License 2.0. See [LICENSE](LICENSE).
