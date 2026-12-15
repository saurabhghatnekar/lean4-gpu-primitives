import GpuPrimitives

-- 1. BF16 & Exact Dyadic Arithmetic (13 theorems)
#print axioms GpuPrimitives.BF16.bf16ScaledNat_zero
#print axioms GpuPrimitives.BF16.bf16ScaledNat_minSubnormal
#print axioms GpuPrimitives.BF16.bf16ScaledNat_one
#print axioms GpuPrimitives.BF16.bf16ScaledNat_pos_of_isPosFinite
#print axioms GpuPrimitives.BF16.bf16ScaledNat_mono
#print axioms GpuPrimitives.BF16.stage2_lower_sat
#print axioms GpuPrimitives.BF16.stage2_upper_sat
#print axioms GpuPrimitives.BF16.subnormalStage2_bounds
#print axioms GpuPrimitives.BF16.subnormalStage2_step_mono
#print axioms GpuPrimitives.BF16.normalBaseStage2_bounds
#print axioms GpuPrimitives.BF16.normalBaseStage2_step_mono
#print axioms GpuPrimitives.BF16.stage2_subnormal_to_normal
#print axioms GpuPrimitives.BF16.stage2_exp_boundary

-- 2. FP16 IEEE-754 Binary16 (9 theorems)
#print axioms GpuPrimitives.FP16.fp16ScaledNat_zero
#print axioms GpuPrimitives.FP16.fp16ScaledNat_minSubnormal
#print axioms GpuPrimitives.FP16.fp16ScaledNat_minNormal
#print axioms GpuPrimitives.FP16.fp16ScaledNat_one
#print axioms GpuPrimitives.FP16.fp16ScaledNat_maxFinite
#print axioms GpuPrimitives.FP16.fp16_inf_not_finite
#print axioms GpuPrimitives.FP16.fp16ScaledNat_pos_of_isPosFinite
#print axioms GpuPrimitives.FP16.fp16ScaledNat_mono
#print axioms GpuPrimitives.FP16.fp16_max_bound

-- 3. OCP FP8 (E4M3FN, E5M2) & MXFP8 UE8M0 Block Scales (20 theorems)
#print axioms GpuPrimitives.FP8.e4m3ScaledNat_zero
#print axioms GpuPrimitives.FP8.e4m3ScaledNat_minSubnormal
#print axioms GpuPrimitives.FP8.e4m3ScaledNat_one
#print axioms GpuPrimitives.FP8.e4m3ScaledNat_maxFinite
#print axioms GpuPrimitives.FP8.e4m3_nonneg_finite_iff
#print axioms GpuPrimitives.FP8.e4m3ScaledNat_mono
#print axioms GpuPrimitives.FP8.e4m3ScaledNat_pos_of_posFinite
#print axioms GpuPrimitives.FP8.e4m3_max_bound
#print axioms GpuPrimitives.FP8.e5m2ScaledNat_zero
#print axioms GpuPrimitives.FP8.e5m2ScaledNat_minSubnormal
#print axioms GpuPrimitives.FP8.e5m2ScaledNat_one
#print axioms GpuPrimitives.FP8.e5m2ScaledNat_maxFinite
#print axioms GpuPrimitives.FP8.e5m2_inf_not_finite
#print axioms GpuPrimitives.FP8.e5m2ScaledNat_mono
#print axioms GpuPrimitives.FP8.e5m2ScaledNat_pos_of_posFinite
#print axioms GpuPrimitives.FP8.e5m2_max_bound
#print axioms GpuPrimitives.FP8.ue8m0ScaledNat_one
#print axioms GpuPrimitives.FP8.ue8m0ScaledNat_pos
#print axioms GpuPrimitives.FP8.ue8m0ScaledNat_strict_mono
#print axioms GpuPrimitives.FP8.mxfp8_e4m3_block_bound

-- 4. FP32 Saturation & Magic Bit-Packing (12 theorems)
#print axioms GpuPrimitives.FP32Sat.rneDiv_le_bound
#print axioms GpuPrimitives.FP32Sat.rneDiv_mono
#print axioms GpuPrimitives.FP32Sat.magicOffset_le_span
#print axioms GpuPrimitives.FP32Sat.magicPrmt_eq_offset
#print axioms GpuPrimitives.FP32Sat.magicPrmt_le_span
#print axioms GpuPrimitives.FP32Sat.magicPrmt_zero
#print axioms GpuPrimitives.FP32Sat.magicPrmt_one
#print axioms GpuPrimitives.FP32Sat.magicPrmt_mono
#print axioms GpuPrimitives.FP32Sat.stage1Prmt_le_max
#print axioms GpuPrimitives.FP32Sat.stage1Prmt_zero
#print axioms GpuPrimitives.FP32Sat.stage1Prmt_one
#print axioms GpuPrimitives.FP32Sat.stage1Prmt_mono

-- 5. TMA / CuTe SMEM XOR Swizzles & Bank-Conflict Freedom (10 theorems)
#print axioms GpuPrimitives.TmaSwizzle.cuteSwizzle_src_invariant
#print axioms GpuPrimitives.TmaSwizzle.cuteSwizzle_involutive
#print axioms GpuPrimitives.TmaSwizzle.cuteSwizzle_injective
#print axioms GpuPrimitives.TmaSwizzle.tmaSwizzle32B_involutive
#print axioms GpuPrimitives.TmaSwizzle.tmaSwizzle64B_involutive
#print axioms GpuPrimitives.TmaSwizzle.tmaSwizzle128B_involutive
#print axioms GpuPrimitives.TmaSwizzle.tmaSwizzle128B_injective
#print axioms GpuPrimitives.TmaSwizzle.swizzle128B_row_conflict_free
#print axioms GpuPrimitives.TmaSwizzle.swizzle128B_col_conflict_free
#print axioms GpuPrimitives.TmaSwizzle.swizzle128B_tile_injective

-- 6. Asynchronous mbarrier Rings, DAG Acyclicity & CLC Lockstep (7 theorems)
#print axioms GpuPrimitives.BarrierProtocol.ring_phase_flips_every_lap
#print axioms GpuPrimitives.BarrierProtocol.ring_reach_safe
#print axioms GpuPrimitives.BarrierProtocol.ring_no_overwrite
#print axioms GpuPrimitives.BarrierProtocol.ring_deadlock_free
#print axioms GpuPrimitives.BarrierProtocol.dag_acyclic_of_rank
#print axioms GpuPrimitives.BarrierProtocol.swapQ1V0_acyclic
#print axioms GpuPrimitives.BarrierProtocol.clc_phase_lockstep

-- 7. Generic Exact Dyadic Row-Sum & Epilogue Certificate Soundness (7 theorems)
#print axioms GpuPrimitives.RowSumBounds.sumWeights_ge_member
#print axioms GpuPrimitives.RowSumBounds.sumWeights_overflow_certificate
#print axioms GpuPrimitives.RowSumBounds.sumWeights_le_length_mul
#print axioms GpuPrimitives.RowSumBounds.sumWeights_underflow_certificate
#print axioms GpuPrimitives.RowSumBounds.sumWeights_mono
#print axioms GpuPrimitives.RowSumBounds.bf16_clamped_overflow_soundness
#print axioms GpuPrimitives.RowSumBounds.bf16_clamped_underflow_soundness
