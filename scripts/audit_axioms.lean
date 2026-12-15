import GpuPrimitives

-- BF16 & Exact Dyadic Arithmetic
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

-- FP32 Saturation & Magic Bit-Packing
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

-- Asynchronous mbarrier Rings, DAG Acyclicity & CLC Lockstep
#print axioms GpuPrimitives.BarrierProtocol.ring_phase_flips_every_lap
#print axioms GpuPrimitives.BarrierProtocol.ring_reach_safe
#print axioms GpuPrimitives.BarrierProtocol.ring_no_overwrite
#print axioms GpuPrimitives.BarrierProtocol.ring_deadlock_free
#print axioms GpuPrimitives.BarrierProtocol.dag_acyclic_of_rank
#print axioms GpuPrimitives.BarrierProtocol.swapQ1V0_acyclic
#print axioms GpuPrimitives.BarrierProtocol.clc_phase_lockstep
