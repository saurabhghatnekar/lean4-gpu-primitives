/-!
# Exact IEEE-754 Binary16 (`FP16`) Bit-Level Primitives and Dyadic Arithmetic

Zero-dependency Lean 4 model of 16-bit IEEE-754 half precision (`1` sign bit,
`5` exponent bits with bias `15`, `10` mantissa bits) and exact scaled dyadic
conversion `fp16ScaledNat x = val(x) * 2^24 : Nat` for all non-negative finite
patterns (`0x0000 ≤ x < 0x7C00`, max finite `0x7BFF = 65504`).

All proofs compile on pure Lean 4 standard library with zero external
dependencies, zero floating-point axioms, zero `sorry`, and zero `native_decide`.
-/

namespace GpuPrimitives.FP16

/-- Raw 16-bit IEEE-754 binary16 pattern. -/
abbrev Bits16 := Nat

/-- Sign bit (`0` = non-negative, `1` = negative). -/
def signBit (x : Nat) : Nat := (x >>> 15) &&& 1

/-- 5-bit biased exponent field (`0..31`, bias `15`). -/
def expField (x : Nat) : Nat := (x >>> 10) &&& 0x1F

/-- 10-bit trailing significand field (`0..1023`). -/
def mantField (x : Nat) : Nat := x &&& 0x3FF

/-- Max finite FP16 bit pattern (`0x7BFF = 65504`). -/
def maxFiniteBits : Nat := 0x7BFF

/-- Positive infinity bit pattern (`0x7C00`). -/
def posInfBits : Nat := 0x7C00

/-- A 16-bit FP16 pattern is finite iff `x < 0x10000` and `expField x < 31`. -/
def isFinite (x : Nat) : Prop := x < 0x10000 ∧ expField x < 0x1F

/-- A 16-bit FP16 pattern is strictly positive and finite iff `0x0001 ≤ x < 0x7C00`. -/
def isPosFinite (x : Nat) : Prop := 0x0001 ≤ x ∧ x < 0x7C00

/-- Exact integer value `val(x) * 2^24` for any non-negative finite FP16 pattern `x < 0x7C00`:
    - Subnormal (`e = 0`): `m * 2^-24 ↦ m`
    - Normal (`1 ≤ e ≤ 30`): `(1024 + m) * 2^(e - 25) = (1024 + m) * 2^(e - 1) * 2^-24 ↦ (1024 + m) * 2^(e - 1)` -/
def fp16ScaledNat (x : Nat) : Nat :=
  let e := expField x
  let m := mantField x
  if e == 0 then m
  else (1024 + m) * (2 ^ (e - 1))

theorem fp16ScaledNat_zero : fp16ScaledNat 0x0000 = 0 := by
  decide

theorem fp16ScaledNat_minSubnormal : fp16ScaledNat 0x0001 = 1 := by
  decide

theorem fp16ScaledNat_minNormal : fp16ScaledNat 0x0400 = 1024 := by
  decide

theorem fp16ScaledNat_one : fp16ScaledNat 0x3C00 = 2 ^ 24 := by
  decide

theorem fp16ScaledNat_maxFinite : fp16ScaledNat 0x7BFF = 65504 * (2 ^ 24) := by
  decide

theorem fp16_inf_not_finite : ¬ isFinite 0x7C00 := by
  unfold isFinite expField
  decide

theorem expField_eq_div_of_nonneg (x : Nat) (h : x < 0x7C00) : expField x = x / 1024 := by
  unfold expField
  have h1 : x >>> 10 = x / 1024 := Nat.shiftRight_eq_div_pow x 10
  rw [h1]
  have hlt : x / 1024 < 32 := by omega
  simpa [Nat.and_two_pow_sub_one_eq_mod (n := 5)] using Nat.mod_eq_of_lt hlt

theorem mantField_eq_mod (x : Nat) : mantField x = x % 1024 := by
  unfold mantField
  simp [Nat.and_two_pow_sub_one_eq_mod (n := 10)]

/-- Every strictly positive finite FP16 pattern has a strictly positive scaled dyadic value. -/
theorem fp16ScaledNat_pos_of_isPosFinite (x : Nat) (h : isPosFinite x) :
    0 < fp16ScaledNat x := by
  unfold fp16ScaledNat
  rw [expField_eq_div_of_nonneg x h.2, mantField_eq_mod x]
  have hlo : 1 ≤ x := h.1
  by_cases hz : x / 1024 = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte]
    omega
  · simp only [beq_iff_eq, hz, ↓reduceIte]
    have hpow : 0 < 2 ^ (x / 1024 - 1) := Nat.two_pow_pos _
    exact Nat.mul_pos (by omega) hpow

/-- `fp16ScaledNat` is order-preserving on all non-negative finite FP16 patterns (`x ≤ y < 0x7C00`). -/
theorem fp16ScaledNat_mono (x y : Nat) (hle : x ≤ y) (hy : y < 0x7C00) :
    fp16ScaledNat x ≤ fp16ScaledNat y := by
  unfold fp16ScaledNat
  rw [expField_eq_div_of_nonneg x (Nat.lt_of_le_of_lt hle hy),
      expField_eq_div_of_nonneg y hy,
      mantField_eq_mod x, mantField_eq_mod y]
  have hmx : x % 1024 < 1024 := Nat.mod_lt x (by omega)
  have hmy : y % 1024 < 1024 := Nat.mod_lt y (by omega)
  have he_le : x / 1024 ≤ y / 1024 := Nat.div_le_div_right hle
  by_cases hzx : x / 1024 = 0
  · by_cases hzy : y / 1024 = 0
    · simp only [hzx, hzy, beq_self_eq_true, ↓reduceIte]
      omega
    · simp only [hzx, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hzy]
      have hpow : 1 ≤ 2 ^ (y / 1024 - 1) := Nat.two_pow_pos _
      calc x % 1024
          ≤ 1024 + y % 1024 := by omega
        _ = (1024 + y % 1024) * 1 := (Nat.mul_one _).symm
        _ ≤ (1024 + y % 1024) * 2 ^ (y / 1024 - 1) := Nat.mul_le_mul_left _ hpow
  · have hzy : y / 1024 ≠ 0 := by omega
    simp only [beq_iff_eq, hzx, hzy, ↓reduceIte]
    by_cases heq : x / 1024 = y / 1024
    · rw [heq]
      have hml : x % 1024 ≤ y % 1024 := by omega
      exact Nat.mul_le_mul_right _ (by omega)
    · have hstep : x / 1024 - 1 + 1 ≤ y / 1024 - 1 := by omega
      have hpow_le : 2 ^ (x / 1024 - 1 + 1) ≤ 2 ^ (y / 1024 - 1) :=
        Nat.pow_le_pow_right (by omega) hstep
      have h2048 : 2048 * 2 ^ (x / 1024 - 1) = 1024 * (2 * 2 ^ (x / 1024 - 1)) := by
        rw [← Nat.mul_assoc]
      calc (1024 + x % 1024) * 2 ^ (x / 1024 - 1)
          ≤ 2048 * 2 ^ (x / 1024 - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 1024 * (2 * 2 ^ (x / 1024 - 1)) := h2048
        _ = 1024 * 2 ^ (x / 1024 - 1 + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ (x / 1024 - 1)) 2]
        _ ≤ 1024 * 2 ^ (y / 1024 - 1) := Nat.mul_le_mul_left 1024 hpow_le
        _ ≤ (1024 + y % 1024) * 2 ^ (y / 1024 - 1) := Nat.mul_le_mul_right _ (by omega)

/-- Universal upper bound: every non-negative finite FP16 pattern satisfies `val(x) ≤ 65504`. -/
theorem fp16_max_bound (x : Nat) (hx : x < 0x7C00) :
    fp16ScaledNat x ≤ 65504 * (2 ^ 24) := by
  have hle : x ≤ 0x7BFF := by omega
  have hm := fp16ScaledNat_mono x 0x7BFF hle (by decide)
  rw [fp16ScaledNat_maxFinite] at hm
  exact hm

end GpuPrimitives.FP16
