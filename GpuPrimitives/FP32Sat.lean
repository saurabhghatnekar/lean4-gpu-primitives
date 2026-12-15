/-!
# PTX Unit-Interval Saturation (`fma.rn.sat.f32`) and Magic FP32 Bit-Packing

Models NVIDIA PTX hardware `[0.0, 1.0]` writeback saturation (`fma.rn.sat.f32`)
combined with IEEE-754 magic-float integer rounding (`1.5 * 2^23 = 0x4B400000`,
where FP32 ULP = `1.0`) and `prmt.b32 ..., 0x5410` low-16-bit lane extraction:

```ptx
fma.rn.sat.f32 v0, $1, $3, $5;
fma.rn.f32x2   rd, rd, rspan, rmag;   // rmag = 0x4B400000 (12582912.0f)
prmt.b32       pk, v0, v1, 0x5410;    // extracts low 16 bits in [0, span]
```

Provides both:
1. Generic theorems valid for ANY `span < 65536` (`magicPrmt`, `magicPrmt_le_span`,
   `magicPrmt_mono`, `magicPrmt_zero`, `magicPrmt_one`, plus generic `rneDiv_mono`), and
2. The concrete BF16 clamped-exp2 instantiation (`clampSpan = 31488 = 0x7B00`).
-/

namespace GpuPrimitives.FP32Sat

/-- PTX magic float `rmag = 0x4B400000 = 12582912.0f = 1.5 * 2^23` (FP32 ULP = `1.0`). -/
def exp2MagicBits : Nat := 0x4B400000

/-- Concrete BF16 clamped-exp2 span `rspan = 0x46F60000 = 31488.0f = 0x7B00`. -/
def clampSpan : Nat := 31488

/-- Exact rational value `num / den` guaranteed to lie in `[0, 1]` by `fma.rn.sat.f32`.
    Every finite FP32 value in `[0.0, 1.0]` is an exact dyadic rational `m / 2^e`
    satisfying `0 ≤ num ≤ den` and `0 < den`. -/
structure UnitSat where
  num : Nat
  den : Nat
  den_pos : 0 < den
  le_one : num ≤ den

/-- Saturated zero (`u = 0.0f`: produced by underflow, `-∞`, or `NaN`). -/
def UnitSat.zero : UnitSat where
  num := 0
  den := 1
  den_pos := by omega
  le_one := by omega

/-- Saturated one (`u = 1.0f`: produced by overflow or `+∞`). -/
def UnitSat.one : UnitSat where
  num := 1
  den := 1
  den_pos := by omega
  le_one := by omega

/-- Order relation `u₁ ≤ u₂` on `[0, 1]` via cross-multiplication (`n₁ * d₂ ≤ n₂ * d₁`). -/
def UnitSat.le (u₁ u₂ : UnitSat) : Prop :=
  u₁.num * u₂.den ≤ u₂.num * u₁.den

/-- Exact IEEE-754 round-to-nearest-even of `p / q` (for `q > 0`). -/
def rneDiv (p q : Nat) : Nat :=
  let k := p / q
  let r := p % q
  if 2 * r > q then k + 1
  else if 2 * r == q && (k &&& 1) == 1 then k + 1
  else k

/-- Generic integer offset `k = rne(span * u)` added to `0x4B400000`. -/
def magicOffset (span : Nat) (u : UnitSat) : Nat :=
  rneDiv (span * u.num) u.den

/-- Full 32-bit IEEE-754 FP32 bit pattern produced by `fma.rn.f32(u, span, 12582912.0)`. -/
def magicFP32Bits (span : Nat) (u : UnitSat) : Nat :=
  exp2MagicBits + magicOffset span u

/-- Low 16-bit lane extracted by `prmt.b32 pk, v0, v1, 0x5410`. -/
def magicPrmt (span : Nat) (u : UnitSat) : Nat :=
  magicFP32Bits span u &&& 0xFFFF

theorem rneDiv_le_bound (p q B : Nat) (hq : 0 < q) (hp : p ≤ B * q) :
    rneDiv p q ≤ B := by
  unfold rneDiv
  dsimp only
  have hdiv_le : p / q ≤ B := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hp)
  by_cases hlt : p / q < B
  · split
    · omega
    · split <;> omega
  · have heq : p / q = B := by omega
    have hrem_zero : p % q = 0 := by
      have hdm := Nat.div_add_mod p q
      rw [heq] at hdm
      have hcomm : q * B = B * q := Nat.mul_comm q B
      omega
    rw [hrem_zero]
    split
    · omega
    · split
      · rename_i hcond
        simp only [Nat.mul_zero, Bool.and_eq_true, beq_iff_eq] at hcond
        omega
      · omega

/-- Round-to-nearest-even division is monotone in the rational value `p₁ / q₁ ≤ p₂ / q₂`. -/
theorem rneDiv_mono (p₁ q₁ p₂ q₂ : Nat) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hle : p₁ * q₂ ≤ p₂ * q₁) : rneDiv p₁ q₁ ≤ rneDiv p₂ q₂ := by
  unfold rneDiv
  dsimp only
  have hdm₁ := Nat.div_add_mod p₁ q₁
  have hdm₂ := Nat.div_add_mod p₂ q₂
  have hr₁ := Nat.mod_lt p₁ hq₁
  have hr₂ := Nat.mod_lt p₂ hq₂
  have hcross : (q₁ * (p₁ / q₁) + p₁ % q₁) * q₂ ≤ (q₂ * (p₂ / q₂) + p₂ % q₂) * q₁ := by
    rw [hdm₁, hdm₂]; exact hle
  have hk_le : p₁ / q₁ ≤ p₂ / q₂ := by
    apply Classical.byContradiction
    intro hgt
    have hk : p₂ / q₂ + 1 ≤ p₁ / q₁ := by omega
    have h1 : (q₂ * (p₂ / q₂ + 1)) * q₁ ≤ (q₁ * (p₁ / q₁)) * q₂ := by
      have ha : (q₂ * (p₂ / q₂ + 1)) * q₁ = (q₁ * q₂) * (p₂ / q₂ + 1) := by
        rw [Nat.mul_right_comm, Nat.mul_comm q₂ q₁]
      have hb : (q₁ * (p₁ / q₁)) * q₂ = (q₁ * q₂) * (p₁ / q₁) := by
        rw [Nat.mul_right_comm]
      rw [ha, hb]
      exact Nat.mul_le_mul_left (q₁ * q₂) hk
    have h2 : (q₂ * (p₂ / q₂) + p₂ % q₂) * q₁ < (q₂ * (p₂ / q₂ + 1)) * q₁ := by
      have : q₂ * (p₂ / q₂) + p₂ % q₂ < q₂ * (p₂ / q₂ + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      exact Nat.mul_lt_mul_of_pos_right this hq₁
    have h3 : (q₁ * (p₁ / q₁)) * q₂ ≤ (q₁ * (p₁ / q₁) + p₁ % q₁) * q₂ := by
      rw [Nat.add_mul]; omega
    omega
  by_cases hlt : p₁ / q₁ < p₂ / q₂
  · split <;> (try split) <;> (try split) <;> (try split) <;> omega
  · have hkeq : p₁ / q₁ = p₂ / q₂ := by omega
    rw [hkeq] at hcross ⊢
    have hr_cross : (p₁ % q₁) * q₂ ≤ (p₂ % q₂) * q₁ := by
      have hcomm : q₁ * (p₂ / q₂) * q₂ = q₂ * (p₂ / q₂) * q₁ := by
        rw [Nat.mul_right_comm, Nat.mul_comm q₁ q₂, Nat.mul_right_comm]
      rw [Nat.add_mul, Nat.add_mul, hcomm] at hcross
      omega
    have hqcomm : q₁ * q₂ = q₂ * q₁ := Nat.mul_comm q₁ q₂
    have h2cross : (2 * (p₁ % q₁)) * q₂ ≤ (2 * (p₂ % q₂)) * q₁ := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hr_cross
    by_cases h1 : 2 * (p₁ % q₁) > q₁
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 2 * (p₂ % q₂) > q₂
      · simp only [h2, ↓reduceIte]; omega
      · have hlt1 : q₁ * q₂ < (2 * (p₁ % q₁)) * q₂ := Nat.mul_lt_mul_of_pos_right h1 hq₂
        have hle2 : (2 * (p₂ % q₂)) * q₁ ≤ q₂ * q₁ := Nat.mul_le_mul_right q₁ (by omega)
        omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (2 * (p₁ % q₁) == q₁ && (p₂ / q₂ &&& 1) == 1) = true
      · simp only [h2, ↓reduceIte]
        have h2eq : 2 * (p₁ % q₁) = q₁ := by
          simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.1
        have hkodd : (p₂ / q₂ &&& 1) = 1 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.2
        by_cases h3 : 2 * (p₂ % q₂) > q₂
        · simp only [h3, ↓reduceIte]; omega
        · simp only [h3, ↓reduceIte]
          have h2r2_ge : q₂ ≤ 2 * (p₂ % q₂) := by
            apply Classical.byContradiction
            intro hlt2
            have : (2 * (p₂ % q₂)) * q₁ < q₂ * q₁ := Nat.mul_lt_mul_of_pos_right (by omega) hq₁
            rw [h2eq] at h2cross
            omega
          have h2r2_eq : 2 * (p₂ % q₂) = q₂ := by omega
          have h4 : (2 * (p₂ % q₂) == q₂ && (p₂ / q₂ &&& 1) == 1) = true := by
            simp [h2r2_eq, hkodd]
          simp only [h4, ↓reduceIte]; omega
      · rw [ite_eq_right h2]
        split
        · omega
        · split <;> omega

/-- Generic bound: every `u ∈ [0, 1]` maps to `magicOffset span u ≤ span`. -/
theorem magicOffset_le_span (span : Nat) (u : UnitSat) : magicOffset span u ≤ span := by
  unfold magicOffset
  apply rneDiv_le_bound (span * u.num) u.den span u.den_pos
  exact Nat.mul_le_mul_left span u.le_one

/-- For any `span < 65536`, `prmt.b32 0x5410` extracts `magicOffset span u` verbatim
    with zero 16-bit wraparound because `0x4B400000` has zero low 16 bits. -/
theorem magicPrmt_eq_offset (span : Nat) (hspan : span < 65536) (u : UnitSat) :
    magicPrmt span u = magicOffset span u := by
  unfold magicPrmt magicFP32Bits exp2MagicBits
  have hle : magicOffset span u ≤ span := magicOffset_le_span span u
  have hmod : (0x4B400000 + magicOffset span u) % 65536 = magicOffset span u := by
    omega
  simpa [Nat.and_two_pow_sub_one_eq_mod (n := 16)] using hmod

/-- Generic 16-bit range invariant: `magicPrmt span u ≤ span` for any `span < 65536`. -/
theorem magicPrmt_le_span (span : Nat) (hspan : span < 65536) (u : UnitSat) :
    magicPrmt span u ≤ span := by
  rw [magicPrmt_eq_offset span hspan u]
  exact magicOffset_le_span span u

/-- Generic lower endpoint: `u = 0.0 ⇒ magicPrmt span u = 0`. -/
theorem magicPrmt_zero (span : Nat) (hspan : span < 65536) :
    magicPrmt span UnitSat.zero = 0 := by
  rw [magicPrmt_eq_offset span hspan UnitSat.zero]
  unfold magicOffset UnitSat.zero rneDiv
  simp

/-- Generic upper endpoint: `u = 1.0 ⇒ magicPrmt span u = span`. -/
theorem magicPrmt_one (span : Nat) (hspan : span < 65536) :
    magicPrmt span UnitSat.one = span := by
  rw [magicPrmt_eq_offset span hspan UnitSat.one]
  unfold magicOffset UnitSat.one rneDiv
  simp [Nat.mod_one]

/-- Generic monotonicity: `u₁ ≤ u₂ ⇒ magicPrmt span u₁ ≤ magicPrmt span u₂`. -/
theorem magicPrmt_mono (span : Nat) (hspan : span < 65536) (u₁ u₂ : UnitSat)
    (hle : UnitSat.le u₁ u₂) : magicPrmt span u₁ ≤ magicPrmt span u₂ := by
  rw [magicPrmt_eq_offset span hspan u₁, magicPrmt_eq_offset span hspan u₂]
  unfold magicOffset
  apply rneDiv_mono _ _ _ _ u₁.den_pos u₂.den_pos
  unfold UnitSat.le at hle
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.mul_le_mul_left span hle

/-! ## Concrete BF16 Clamped-Exp2 Specialization (`span = 31488 = 0x7B00`) -/

def stage1Offset (u : UnitSat) : Nat := magicOffset clampSpan u
def stage1FP32Bits (u : UnitSat) : Nat := magicFP32Bits clampSpan u
def stage1Prmt (u : UnitSat) : Nat := magicPrmt clampSpan u

theorem stage1Prmt_le_max (u : UnitSat) : stage1Prmt u ≤ 0x7B00 :=
  magicPrmt_le_span clampSpan (by decide) u

theorem stage1Prmt_zero : stage1Prmt UnitSat.zero = 0x0000 :=
  magicPrmt_zero clampSpan (by decide)

theorem stage1Prmt_one : stage1Prmt UnitSat.one = 0x7B00 :=
  magicPrmt_one clampSpan (by decide)

theorem stage1Prmt_mono (u₁ u₂ : UnitSat) (hle : UnitSat.le u₁ u₂) :
    stage1Prmt u₁ ≤ stage1Prmt u₂ :=
  magicPrmt_mono clampSpan (by decide) u₁ u₂ hle

end GpuPrimitives.FP32Sat
