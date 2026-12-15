/-!
# OCP FP8 (`E4M3FN`, `E5M2`) and Blackwell MXFP8 `UE8M0` Block-Scale Primitives

Zero-dependency Lean 4 bit-level specification for NVIDIA Hopper / Blackwell
(SM90 / SM100) 8-bit floating-point formats per OCP FP8 v1.0 and OCP MX v1.0:

1. **`E4M3FN`** (`1` sign, `4` exp [bias `7`], `3` mant): no Infinity; only `0x7F` / `0xFF`
   are `NaN`; max finite is `0x7E = 448`. Exact scaled dyadic value `val(x) * 2^9 : Nat`.
2. **`E5M2`** (`1` sign, `5` exp [bias `15`], `2` mant): IEEE Inf (`0x7C`/`0xFC`) and NaN;
   max finite is `0x7B = 57344`. Exact scaled dyadic value `val(x) * 2^16 : Nat`.
3. **`UE8M0`** (MXFP8 unsigned 8-bit exponent-only scale): `0x00..0xFE` represent exact
   powers of two `2^(e - 127)`, `0xFF = NaN`. Exact scaled value `2^e = val(e) * 2^127 : Nat`,
   plus exact `E4M3FN * UE8M0` block-scaled upper bounds.
-/

namespace GpuPrimitives.FP8

/-! ## 1. OCP FP8 `E4M3FN` (`1-4-3`, bias `7`, no Inf, max `448`) -/

def e4m3Sign (x : Nat) : Nat := (x >>> 7) &&& 1
def e4m3Exp (x : Nat) : Nat := (x >>> 3) &&& 0xF
def e4m3Mant (x : Nat) : Nat := x &&& 0x7

/-- In OCP `E4M3FN`, there is no Infinity: only `0x7F` and `0xFF` are `NaN`. -/
def e4m3IsFinite (x : Nat) : Prop := x < 256 ∧ (x &&& 0x7F) < 0x7F

/-- Strictly positive finite `E4M3FN` patterns: `0x01 ≤ x ≤ 0x7E`. -/
def e4m3IsPosFinite (x : Nat) : Prop := 0x01 ≤ x ∧ x ≤ 0x7E

/-- Exact integer value `val(x) * 2^9` for non-negative finite `E4M3FN` (`x ≤ 0x7E`):
    - Subnormal (`e = 0`): `m * 2^-9 ↦ m`
    - Normal (`1 ≤ e ≤ 15`, `x ≤ 0x7E`): `(8 + m) * 2^(e - 10) * 2^9 = (8 + m) * 2^(e - 1)` -/
def e4m3ScaledNat (x : Nat) : Nat :=
  let e := e4m3Exp x
  let m := e4m3Mant x
  if e == 0 then m
  else (8 + m) * (2 ^ (e - 1))

theorem e4m3ScaledNat_zero : e4m3ScaledNat 0x00 = 0 := by decide
theorem e4m3ScaledNat_minSubnormal : e4m3ScaledNat 0x01 = 1 := by decide
theorem e4m3ScaledNat_one : e4m3ScaledNat 0x38 = 2 ^ 9 := by decide
theorem e4m3ScaledNat_maxFinite : e4m3ScaledNat 0x7E = 448 * (2 ^ 9) := by decide

/-- Only `0x7F` is non-finite in the non-negative half `[0x00, 0x7F]` (no Infinity in `E4M3FN`). -/
theorem e4m3_nonneg_finite_iff : ∀ x : Fin 128, e4m3IsFinite x.val ↔ x.val ≠ 0x7F := by
  unfold e4m3IsFinite
  decide

private theorem e4m3ScaledNat_step_mono : ∀ x : Fin 126,
    e4m3ScaledNat x.val ≤ e4m3ScaledNat (x.val + 1) := by
  decide

/-- `e4m3ScaledNat` is monotonically non-decreasing across all non-negative finite `E4M3FN` (`x ≤ y ≤ 0x7E`). -/
theorem e4m3ScaledNat_mono (x y : Nat) (hle : x ≤ y) (hy : y ≤ 0x7E) :
    e4m3ScaledNat x ≤ e4m3ScaledNat y := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    have hlt : m < 126 := by omega
    exact Nat.le_trans (ih (by omega)) (e4m3ScaledNat_step_mono ⟨m, hlt⟩)

/-- Every strictly positive finite `E4M3FN` pattern has a strictly positive scaled dyadic value. -/
theorem e4m3ScaledNat_pos_of_posFinite (x : Nat) (h : e4m3IsPosFinite x) :
    0 < e4m3ScaledNat x := by
  have hm := e4m3ScaledNat_mono 1 x h.1 h.2
  rw [e4m3ScaledNat_minSubnormal] at hm
  omega

/-- Universal upper bound: every non-negative finite `E4M3FN` satisfies `val(x) ≤ 448`. -/
theorem e4m3_max_bound (x : Nat) (hx : x ≤ 0x7E) :
    e4m3ScaledNat x ≤ 448 * (2 ^ 9) := by
  have hm := e4m3ScaledNat_mono x 0x7E hx (Nat.le_refl _)
  rw [e4m3ScaledNat_maxFinite] at hm
  exact hm

/-! ## 2. OCP FP8 `E5M2` (`1-5-2`, bias `15`, IEEE Inf/NaN, max `57344`) -/

def e5m2Sign (x : Nat) : Nat := (x >>> 7) &&& 1
def e5m2Exp (x : Nat) : Nat := (x >>> 2) &&& 0x1F
def e5m2Mant (x : Nat) : Nat := x &&& 0x3

/-- `E5M2` follows IEEE-754: exponent `31` (`0x7C..0x7F` and `0xFC..0xFF`) is Inf/NaN. -/
def e5m2IsFinite (x : Nat) : Prop := x < 256 ∧ e5m2Exp x < 31

/-- Strictly positive finite `E5M2` patterns: `0x01 ≤ x ≤ 0x7B`. -/
def e5m2IsPosFinite (x : Nat) : Prop := 0x01 ≤ x ∧ x ≤ 0x7B

/-- Exact integer value `val(x) * 2^16` for non-negative finite `E5M2` (`x ≤ 0x7B`):
    - Subnormal (`e = 0`): `m * 2^-16 ↦ m`
    - Normal (`1 ≤ e ≤ 30`): `(4 + m) * 2^(e - 17) * 2^16 = (4 + m) * 2^(e - 1)` -/
def e5m2ScaledNat (x : Nat) : Nat :=
  let e := e5m2Exp x
  let m := e5m2Mant x
  if e == 0 then m
  else (4 + m) * (2 ^ (e - 1))

theorem e5m2ScaledNat_zero : e5m2ScaledNat 0x00 = 0 := by decide
theorem e5m2ScaledNat_minSubnormal : e5m2ScaledNat 0x01 = 1 := by decide
theorem e5m2ScaledNat_one : e5m2ScaledNat 0x3C = 2 ^ 16 := by decide
theorem e5m2ScaledNat_maxFinite : e5m2ScaledNat 0x7B = 57344 * (2 ^ 16) := by decide

theorem e5m2_inf_not_finite : ¬ e5m2IsFinite 0x7C := by
  unfold e5m2IsFinite e5m2Exp
  decide

private theorem e5m2ScaledNat_step_mono : ∀ x : Fin 123,
    e5m2ScaledNat x.val ≤ e5m2ScaledNat (x.val + 1) := by
  decide

/-- `e5m2ScaledNat` is monotonically non-decreasing across all non-negative finite `E5M2` (`x ≤ y ≤ 0x7B`). -/
theorem e5m2ScaledNat_mono (x y : Nat) (hle : x ≤ y) (hy : y ≤ 0x7B) :
    e5m2ScaledNat x ≤ e5m2ScaledNat y := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    have hlt : m < 123 := by omega
    exact Nat.le_trans (ih (by omega)) (e5m2ScaledNat_step_mono ⟨m, hlt⟩)

theorem e5m2ScaledNat_pos_of_posFinite (x : Nat) (h : e5m2IsPosFinite x) :
    0 < e5m2ScaledNat x := by
  have hm := e5m2ScaledNat_mono 1 x h.1 h.2
  rw [e5m2ScaledNat_minSubnormal] at hm
  omega

theorem e5m2_max_bound (x : Nat) (hx : x ≤ 0x7B) :
    e5m2ScaledNat x ≤ 57344 * (2 ^ 16) := by
  have hm := e5m2ScaledNat_mono x 0x7B hx (Nat.le_refl _)
  rw [e5m2ScaledNat_maxFinite] at hm
  exact hm

/-! ## 3. OCP MXFP8 `UE8M0` Unsigned Exponent Block Scale -/

/-- `UE8M0` scale byte is finite iff `e < 0xFF` (`0xFF` encodes `NaN`). -/
def ue8m0IsFinite (e : Nat) : Prop := e < 0xFF

/-- Exact integer value `val(e) * 2^127 = 2^e` for finite `UE8M0` scale `e ∈ [0, 254]`. -/
def ue8m0ScaledNat (e : Nat) : Nat := 2 ^ e

theorem ue8m0ScaledNat_one : ue8m0ScaledNat 127 = 2 ^ 127 := by rfl

theorem ue8m0ScaledNat_pos (e : Nat) : 0 < ue8m0ScaledNat e :=
  Nat.two_pow_pos e

theorem ue8m0ScaledNat_strict_mono (e₁ e₂ : Nat) (h : e₁ < e₂) :
    ue8m0ScaledNat e₁ < ue8m0ScaledNat e₂ :=
  Nat.pow_lt_pow_right (by omega) h

/-- Exact MXFP8 (`E4M3FN * UE8M0`) scaled product bound (scaled by `2^136 = 2^9 * 2^127`):
    for every non-negative finite `E4M3FN` element `x ≤ 0x7E` and `UE8M0` scale `e`,
    `(val(x) * val(e)) * 2^136 ≤ 448 * 2^(9 + e)`. -/
theorem mxfp8_e4m3_block_bound (x e : Nat) (hx : x ≤ 0x7E) :
    e4m3ScaledNat x * ue8m0ScaledNat e ≤ 448 * (2 ^ 9) * (2 ^ e) := by
  unfold ue8m0ScaledNat
  exact Nat.mul_le_mul_right (2 ^ e) (e4m3_max_bound x hx)

end GpuPrimitives.FP8
