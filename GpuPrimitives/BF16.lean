/-!
# Exact IEEE-754 BF16 (`Bits16`) Primitives and Dyadic Arithmetic

Zero-dependency Lean 4 model of 16-bit BFloat16 bit-level representation,
exact scaled dyadic values (`val(x) * 2^133 : Nat`), and exact infinite-precision
round-to-nearest-even (RNE) semantics for bit-packed PTX `fma.rn.relu.bf16x2`
evaluation (e.g. Stage 2 of clamped Schraudolph BF16 `exp2`).

All proofs compile on pure Lean 4 standard library with zero external
dependencies, zero floating-point axioms, zero `sorry`, and zero `native_decide`.
-/

namespace GpuPrimitives.BF16

/-- Raw 16-bit BFloat16 pattern. -/
abbrev Bits16 := Nat

/-- Sign bit of a 16-bit BF16 pattern (`0` = non-negative, `1` = negative). -/
def signBit (x : Bits16) : Nat := (x >>> 15) &&& 1

/-- 8-bit biased exponent field of a 16-bit BF16 pattern (`0..255`). -/
def expField (x : Bits16) : Nat := (x >>> 7) &&& 0xFF

/-- 7-bit trailing significand field of a 16-bit BF16 pattern (`0..127`). -/
def mantField (x : Bits16) : Nat := x &&& 0x7F

/-- A 16-bit BF16 pattern is finite iff its exponent field is strictly less than `0xFF`. -/
def isFinite (x : Bits16) : Prop := x < 0x10000 ∧ expField x < 0xFF

/-- A 16-bit BF16 pattern is strictly positive and finite iff `0x0001 ≤ x < 0x7F80`. -/
def isPosFinite (x : Bits16) : Prop := 0x0001 ≤ x ∧ x < 0x7F80

/-- Exact integer value `val(x) * 2^133` for any non-negative finite BF16 pattern `x < 0x7F80`:
    - Subnormal (`e = 0`): `m * 2^-133 ↦ m`
    - Normal (`e ≥ 1`): `(128 + m) * 2^(e - 134) = (128 + m) * 2^(e - 1) * 2^-133 ↦ (128 + m) * 2^(e - 1)`
    This avoids floating-point axioms when proving exact sum, threshold, or guard bounds. -/
def bf16ScaledNat (x : Bits16) : Nat :=
  let e := expField x
  let m := mantField x
  if e == 0 then m
  else (128 + m) * (2 ^ (e - 1))

theorem bf16ScaledNat_zero : bf16ScaledNat 0x0000 = 0 := by
  decide

theorem bf16ScaledNat_minSubnormal : bf16ScaledNat 0x0001 = 1 := by
  decide

theorem bf16ScaledNat_one : bf16ScaledNat 0x3F80 = 2 ^ 133 := by
  decide

theorem expField_eq_div_of_nonneg (x : Nat) (h : x < 0x7F80) : expField x = x / 128 := by
  unfold expField
  have h1 : x >>> 7 = x / 128 := Nat.shiftRight_eq_div_pow x 7
  rw [h1]
  have hlt : x / 128 < 256 := by omega
  simpa [Nat.and_two_pow_sub_one_eq_mod (n := 8)] using Nat.mod_eq_of_lt hlt

theorem mantField_eq_mod (x : Nat) : mantField x = x % 128 := by
  unfold mantField
  simp [Nat.and_two_pow_sub_one_eq_mod (n := 7)]

/-- Every strictly positive finite BF16 pattern has a strictly positive scaled dyadic value. -/
theorem bf16ScaledNat_pos_of_isPosFinite (x : Nat) (h : isPosFinite x) :
    0 < bf16ScaledNat x := by
  unfold bf16ScaledNat
  rw [expField_eq_div_of_nonneg x h.2, mantField_eq_mod x]
  have hlo : 1 ≤ x := h.1
  by_cases hz : x / 128 = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte]
    omega
  · simp only [beq_iff_eq, hz, ↓reduceIte]
    have hpow : 0 < 2 ^ (x / 128 - 1) := Nat.two_pow_pos _
    exact Nat.mul_pos (by omega) hpow

/-- `bf16ScaledNat` is order-preserving on all non-negative finite BF16 patterns (`x ≤ y < 0x7F80`). -/
theorem bf16ScaledNat_mono (x y : Nat) (hle : x ≤ y) (hy : y < 0x7F80) :
    bf16ScaledNat x ≤ bf16ScaledNat y := by
  unfold bf16ScaledNat
  rw [expField_eq_div_of_nonneg x (Nat.lt_of_le_of_lt hle hy),
      expField_eq_div_of_nonneg y hy,
      mantField_eq_mod x, mantField_eq_mod y]
  have hmx : x % 128 < 128 := Nat.mod_lt x (by omega)
  have hmy : y % 128 < 128 := Nat.mod_lt y (by omega)
  have he_le : x / 128 ≤ y / 128 := Nat.div_le_div_right hle
  by_cases hzx : x / 128 = 0
  · by_cases hzy : y / 128 = 0
    · simp only [hzx, hzy, beq_self_eq_true, ↓reduceIte]
      omega
    · simp only [hzx, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hzy]
      have hpow : 1 ≤ 2 ^ (y / 128 - 1) := Nat.two_pow_pos _
      calc x % 128
          ≤ 128 + y % 128 := by omega
        _ = (128 + y % 128) * 1 := (Nat.mul_one _).symm
        _ ≤ (128 + y % 128) * 2 ^ (y / 128 - 1) := Nat.mul_le_mul_left _ hpow
  · have hzy : y / 128 ≠ 0 := by omega
    simp only [beq_iff_eq, hzx, hzy, ↓reduceIte]
    by_cases heq : x / 128 = y / 128
    · rw [heq]
      have hml : x % 128 ≤ y % 128 := by omega
      exact Nat.mul_le_mul_right _ (by omega)
    · have hstep : x / 128 - 1 + 1 ≤ y / 128 - 1 := by omega
      have hpow_le : 2 ^ (x / 128 - 1 + 1) ≤ 2 ^ (y / 128 - 1) :=
        Nat.pow_le_pow_right (by omega) hstep
      have h256 : 256 * 2 ^ (x / 128 - 1) = 128 * (2 * 2 ^ (x / 128 - 1)) := by
        rw [← Nat.mul_assoc]
      calc (128 + x % 128) * 2 ^ (x / 128 - 1)
          ≤ 256 * 2 ^ (x / 128 - 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 128 * (2 * 2 ^ (x / 128 - 1)) := h256
        _ = 128 * 2 ^ (x / 128 - 1 + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ (x / 128 - 1)) 2]
        _ ≤ 128 * 2 ^ (y / 128 - 1) := Nat.mul_le_mul_left 128 hpow_le
        _ ≤ (128 + y % 128) * 2 ^ (y / 128 - 1) := Nat.mul_le_mul_right _ (by omega)

/-- Exact IEEE-754 RNE rounding of a non-negative dyadic rational `num / 2^shift`,
    returning the rounded integer `q`. -/
def rneDivPow2 (num shift : Nat) : Nat :=
  let q := num >>> shift
  let mask := (1 <<< shift) - 1
  let rem := num &&& mask
  let half := 1 <<< (shift - 1)
  if shift == 0 then num
  else if rem > half then q + 1
  else if rem == half && (q &&& 1) == 1 then q + 1
  else q

/-! ## Stage 2 Bit-Packed BF16 `exp2` Primitive (`add.s16x2` + `fma.rn.relu.bf16x2`) -/

/-- PTX constant `c0 = 0x3f3b = bf16(0.73046875) = 187 / 256`. -/
def c0Bits : Bits16 := 0x3f3b

/-- Exact numerator of `c0 = 187 / 256`. -/
def c0Num : Nat := 187

/-- PTX `add.s16` half-bin offset `0x0040`. -/
def halfBinMask : Bits16 := 0x0040

/-- Exact IEEE-754 RNE evaluation of `fma.rn.relu.bf16(pk + 0x0040, 0x3f3b, pk)` on subnormal `pk` (`e = 0`). -/
def subnormalStage2 (m : Nat) : Bits16 :=
  let num := 187 * (m + 64) + 256 * m
  if num < 65536 then
    let q := rneDivPow2 num 8
    if q < 128 then q
    else if q < 256 then (1 <<< 7) ||| (q - 128)
    else (2 <<< 7)
  else
    let q := rneDivPow2 num 9
    if q < 256 then (2 <<< 7) ||| (q - 128)
    else (3 <<< 7)

/-- Base `e = 1` normal mantissa output (`128 ≤ pk ≤ 255`). -/
def normalBaseStage2 (m : Nat) : Bits16 :=
  let uuScaled := if m < 64 then 192 + m else 128 + 2 * m
  let num := 187 * uuScaled + 256 * (128 + m)
  if num < 131072 then
    let q := rneDivPow2 num 9
    if q < 256 then (2 <<< 7) ||| (q - 128)
    else (3 <<< 7)
  else
    let q := rneDivPow2 num 10
    if q < 256 then (3 <<< 7) ||| (q - 128)
    else (4 <<< 7)

/-- Full Stage 2 PTX primitive (`add.s16x2` + `fma.rn.relu.bf16x2`) on `pk ∈ [0x0000, 0x7B00]`. -/
def stage2Clamped (pk : Bits16) : Bits16 :=
  let e := expField pk
  let m := mantField pk
  if e == 0 then
    subnormalStage2 m
  else
    ((e - 1) <<< 7) + normalBaseStage2 m

/-- Exact lower-saturation bit pattern: `pk = 0x0000 ↦ 0x002F` (`4.316268e-39`). -/
theorem stage2_lower_sat : stage2Clamped 0x0000 = 0x002F := by
  decide

/-- Exact upper-saturation bit pattern: `pk = 0x7B00 ↦ 0x7B86` (`1.391536e+36`). -/
theorem stage2_upper_sat : stage2Clamped 0x7B00 = 0x7B86 := by
  decide

/-- All 128 subnormal inputs `m < 128` produce outputs in `[0x002F, 0x0105]`. -/
theorem subnormalStage2_bounds : ∀ m : Fin 128,
    0x002F ≤ subnormalStage2 m.val ∧ subnormalStage2 m.val ≤ 0x0105 := by
  decide

/-- Subnormal Stage 2 is monotonically non-decreasing on all `m < 127`. -/
theorem subnormalStage2_step_mono : ∀ m : Fin 127,
    subnormalStage2 m.val ≤ subnormalStage2 (m.val + 1) := by
  decide

/-- Base normal (`e = 1`) outputs for all 128 mantissas lie in `[0x0106, 0x0186]`. -/
theorem normalBaseStage2_bounds : ∀ m : Fin 128,
    0x0106 ≤ normalBaseStage2 m.val ∧ normalBaseStage2 m.val ≤ 0x0186 := by
  decide

/-- Base normal (`e = 1`) is monotonically non-decreasing on all `m < 127`. -/
theorem normalBaseStage2_step_mono : ∀ m : Fin 127,
    normalBaseStage2 m.val ≤ normalBaseStage2 (m.val + 1) := by
  decide

/-- Continuity across the subnormal to normal boundary (`0x007F -> 0x0080`). -/
theorem stage2_subnormal_to_normal :
    subnormalStage2 127 ≤ normalBaseStage2 0 := by
  decide

/-- Continuity across every normal exponent boundary (`(e, 127) -> (e + 1, 0)`). -/
theorem stage2_exp_boundary :
    normalBaseStage2 127 ≤ (1 <<< 7) + normalBaseStage2 0 := by
  decide

/-- Exact value of `normalBaseStage2 0` (used for upper endpoint proofs). -/
theorem normalBaseStage2_zero : normalBaseStage2 0 = 0x0106 := by
  decide

end GpuPrimitives.BF16
