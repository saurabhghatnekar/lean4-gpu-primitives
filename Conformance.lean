import GpuPrimitives

/-!
# Executable Conformance Oracle for `lean4-gpu-primitives`

Evaluates the actual Lean 4 definitions in `GpuPrimitives` exhaustively across
their bit-level domains and emits deterministic records for differential
verification against independent IEEE-754, OCP FP8, CuTe, and PTX reference
implementations (`tests/test_conformance.py`).
-/

open GpuPrimitives.BF16
open GpuPrimitives.FP16
open GpuPrimitives.FP8
open GpuPrimitives.FP32Sat
open GpuPrimitives.TmaSwizzle
open GpuPrimitives.BarrierProtocol

def main : IO Unit := do
  let stdout ← IO.getStdout
  let bufRef ← IO.mkRef ""
  let cntRef ← IO.mkRef (0 : Nat)

  let emit (line : String) : IO Unit := do
    let buf ← bufRef.get
    let cnt ← cntRef.get
    let buf' := buf ++ line ++ "\n"
    let cnt' := cnt + 1
    if cnt' ≥ 256 then
      stdout.putStr buf'
      bufRef.set ""
      cntRef.set 0
    else
      bufRef.set buf'
      cntRef.set cnt'

  -- 1. BF16: all 32,640 non-negative finite patterns (0x0000..0x7F7F)
  let mut x := 0
  while x < 0x7F80 do
    emit s!"bf16 {x} {bf16ScaledNat x}"
    x := x + 1

  -- 2. Stage-2 clamped BF16 exp2: all 31,489 clamped Stage-1 outputs (0x0000..0x7B00)
  let mut pk := 0
  while pk ≤ 0x7B00 do
    emit s!"stage2 {pk} {stage2Clamped pk}"
    pk := pk + 1

  -- 3. FP16: all 31,744 non-negative finite Binary16 patterns (0x0000..0x7BFF)
  let mut h := 0
  while h < 0x7C00 do
    emit s!"fp16 {h} {fp16ScaledNat h}"
    h := h + 1

  -- 4. OCP FP8 E4M3FN: all 127 non-negative finite patterns (0x00..0x7E)
  let mut e4 := 0
  while e4 ≤ 0x7E do
    emit s!"e4m3 {e4} {e4m3ScaledNat e4}"
    e4 := e4 + 1

  -- 5. OCP FP8 E5M2: all 124 non-negative finite patterns (0x00..0x7B)
  let mut e5 := 0
  while e5 ≤ 0x7B do
    emit s!"e5m2 {e5} {e5m2ScaledNat e5}"
    e5 := e5 + 1

  -- 6. OCP MXFP8 UE8M0: all 255 finite exponent block scales (0x00..0xFE)
  let mut u8 := 0
  while u8 < 0xFF do
    emit s!"ue8m0 {u8} {ue8m0ScaledNat u8}"
    u8 := u8 + 1

  -- 7. FP32Sat: all 65,537 exact FP32 dyadic rationals u = num / 65536 in [0, 1]
  --    (covers every integer endpoint and 256 exact half-ULP ties-to-even)
  let mut num := 0
  while num ≤ 65536 do
    if hle : num ≤ 65536 then
      let u : UnitSat := { num := num, den := 65536, den_pos := by decide, le_one := hle }
      emit s!"fp32sat {num} {stage1Prmt u}"
    num := num + 1

  -- 8. TMA / CuTe XOR Swizzle: 16,384 byte offsets x 3 modes (49,152 evaluations)
  let mut a := 0
  while a < 16384 do
    let av := BitVec.ofNat 32 a
    let s32 := (tmaSwizzle32B av).toNat
    let s64 := (tmaSwizzle64B av).toNat
    let s128 := (tmaSwizzle128B av).toNat
    emit s!"tma {a} {s32} {s64} {s128}"
    a := a + 1

  -- 9. SWIZZLE_128B 16B-atom coordinates: all 8 x 8 = 64 pairs
  let mut r := 0
  while r < 8 do
    let mut c := 0
    while c < 8 do
      let out := (swizzle128BAtom (BitVec.ofNat 3 r) (BitVec.ofNat 3 c)).toNat
      emit s!"atom {r} {c} {out}"
      c := c + 1
    r := r + 1

  -- 10. BarrierProtocol: N-slot ring indices/phases and CLC lockstep phases
  for n in [1, 2, 3, 4, 8] do
    let mut step := 0
    while step < 64 do
      emit s!"ring {n} {step} {bufIdx step n} {bufPhase step n}"
      step := step + 1

  let mut t := 0
  while t < 64 do
    emit s!"clc {t} {clcProducerPhase t} {clcConsumerPhase t}"
    t := t + 1

  let rem ← bufRef.get
  if !rem.isEmpty then
    stdout.putStr rem
  stdout.flush
