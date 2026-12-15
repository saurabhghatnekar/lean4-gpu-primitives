import GpuPrimitives.BF16
import GpuPrimitives.FP32Sat

/-!
# Generic Exact Dyadic Row-Sum & Epilogue Certificate Soundness

Zero-dependency Lean 4 soundness theorems for on-GPU epilogue overflow/underflow
certificates over any non-negative scaled weight function `w : α → Nat`
(for example `bf16ScaledNat`, `fp16ScaledNat`, `e4m3ScaledNat`, or clamped
fixed-shift softmax weights).

Because weights are mapped to exact scaled natural numbers (`Nat`), every proof
is 100% free of floating-point rounding axioms and mathematically rules out
silent wrap cancellation.
-/

namespace GpuPrimitives.RowSumBounds

open GpuPrimitives.BF16
open GpuPrimitives.FP32Sat

/-- Exact scaled sum of non-negative weights `w x` across a row `xs`. -/
def sumWeights {α : Type} (w : α → Nat) (xs : List α) : Nat :=
  xs.foldl (fun acc x => acc + w x) 0

private theorem foldl_add_shift {α : Type} (w : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + w x) init = init + sumWeights w xs := by
  induction xs generalizing init with
  | nil => simp [sumWeights]
  | cons x rest ih =>
    simp only [List.foldl, sumWeights]
    rw [ih (init + w x), ih (0 + w x)]
    omega

/-- **Zero Silent Cancellation:** Every element `x ∈ xs` contributes at least `w x`
    to `sumWeights w xs`. -/
theorem sumWeights_ge_member {α : Type} (w : α → Nat) (xs : List α) (x : α) (hmem : x ∈ xs) :
    w x ≤ sumWeights w xs := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [sumWeights, List.foldl]
    rw [foldl_add_shift]
    cases hmem with
    | head => omega
    | tail _ htail =>
      have hsub := ih htail
      omega

/-- **Generic Overflow Certificate Soundness:**
    If ANY single entry `x ∈ xs` exceeds `thresh`, then the entire row sum strictly exceeds
    `thresh` regardless of all other entries in `xs`. -/
theorem sumWeights_overflow_certificate {α : Type} (w : α → Nat) (xs : List α) (thresh : Nat)
    (x : α) (hmem : x ∈ xs) (hgt : thresh < w x) :
    thresh < sumWeights w xs :=
  Nat.lt_of_lt_of_le hgt (sumWeights_ge_member w xs x hmem)

/-- **Generic Uniform Upper Bound:**
    If every entry in `xs` satisfies `w x ≤ hi`, then `sumWeights w xs ≤ hi * xs.length`. -/
theorem sumWeights_le_length_mul {α : Type} (w : α → Nat) (xs : List α) (hi : Nat)
    (hall : ∀ x ∈ xs, w x ≤ hi) :
    sumWeights w xs ≤ hi * xs.length := by
  induction xs with
  | nil => simp [sumWeights]
  | cons y ys ih =>
    have hy : w y ≤ hi := hall y (List.Mem.head ys)
    have hys : ∀ x ∈ ys, w x ≤ hi := fun x hx => hall x (List.Mem.tail y hx)
    have hrec := ih hys
    simp only [sumWeights, List.foldl, List.length_cons]
    rw [foldl_add_shift]
    have hmul : hi * (ys.length + 1) = hi * ys.length + hi := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- **Generic Underflow / All-NaN Certificate Soundness:**
    For any row of length `≤ maxLen` where every entry satisfies `w x ≤ lo`,
    if `lo * maxLen * invThresh < scale`, then `(sumWeights w xs) * invThresh < scale`
    (i.e. `sum < 1 / invThresh` in exact rational arithmetic). -/
theorem sumWeights_underflow_certificate {α : Type} (w : α → Nat) (xs : List α)
    (lo maxLen invThresh scale : Nat)
    (hlen : xs.length ≤ maxLen)
    (hall : ∀ x ∈ xs, w x ≤ lo)
    (hbound : lo * maxLen * invThresh < scale) :
    sumWeights w xs * invThresh < scale := by
  have hsum : sumWeights w xs ≤ lo * xs.length := sumWeights_le_length_mul w xs lo hall
  have hlen_mul : lo * xs.length ≤ lo * maxLen := Nat.mul_le_mul_left lo hlen
  have htot : sumWeights w xs * invThresh ≤ lo * maxLen * invThresh :=
    Nat.mul_le_mul_right invThresh (Nat.le_trans hsum hlen_mul)
  exact Nat.lt_of_le_of_lt htot hbound

/-- **Pointwise Monotonicity:** If `w₁ x ≤ w₂ x` for all `x ∈ xs`, then `sumWeights w₁ xs ≤ sumWeights w₂ xs`. -/
theorem sumWeights_mono {α : Type} (w₁ w₂ : α → Nat) (xs : List α)
    (hle : ∀ x ∈ xs, w₁ x ≤ w₂ x) :
    sumWeights w₁ xs ≤ sumWeights w₂ xs := by
  induction xs with
  | nil => simp [sumWeights]
  | cons y ys ih =>
    have hy : w₁ y ≤ w₂ y := hle y (List.Mem.head ys)
    have hys : ∀ x ∈ ys, w₁ x ≤ w₂ x := fun x hx => hle x (List.Mem.tail y hx)
    have hrec := ih hys
    simp only [sumWeights, List.foldl]
    rw [foldl_add_shift, foldl_add_shift]
    omega

/-! ## Concrete Instantiation: Clamped BF16 Exp2 Epilogue Guards -/

/-- Exact scaled BF16 weight of hardware-saturated `_s2_exp2_bf16_clamped`. -/
def clampedBF16Weight (u : UnitSat) : Nat :=
  bf16ScaledNat (stage2Clamped (stage1Prmt u))

theorem bf16_clamped_overflow_soundness (row : List UnitSat) (hmem : UnitSat.one ∈ row) :
    1000000 * (2 ^ 133) < sumWeights clampedBF16Weight row := by
  apply sumWeights_overflow_certificate clampedBF16Weight row (1000000 * (2 ^ 133)) UnitSat.one hmem
  unfold clampedBF16Weight
  rw [stage1Prmt_one, stage2_upper_sat]
  decide

theorem bf16_clamped_underflow_soundness (row : List UnitSat)
    (hlen : row.length ≤ 32768)
    (hall : ∀ u ∈ row, u = UnitSat.zero) :
    sumWeights clampedBF16Weight row * 10000000 < 2 ^ 133 := by
  apply sumWeights_underflow_certificate clampedBF16Weight row 47 32768 10000000 (2 ^ 133) hlen
  · intro u hu
    rw [hall u hu]
    unfold clampedBF16Weight
    rw [stage1Prmt_zero, stage2_lower_sat]
    decide
  · decide

end GpuPrimitives.RowSumBounds
