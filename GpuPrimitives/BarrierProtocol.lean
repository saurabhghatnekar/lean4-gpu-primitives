/-!
# Asynchronous GPU `mbarrier` Ring Buffers, Happens-Before DAGs, and CLC Lockstep

Zero-dependency Lean 4 state-machine models for warp-specialized NVIDIA Hopper /
Blackwell (SM90 / SM100) asynchronous barrier protocols:

1. **Generic `N`-Slot `mbarrier` Ring Buffers (`bufIdx`, `bufPhase`, `RingState`):**
   Proves per-lap phase-bit flipping (`ring_phase_flips_every_lap`), invariant
   preservation (`ring_reach_safe`), slot data-race freedom (`ring_no_overwrite`),
   and deadlock-freedom (`ring_deadlock_free`) for any ring size `N ≥ 1`.
2. **Generic Topological-Rank DAG Acyclicity (`dag_acyclic_of_rank`):**
   Zero-axiom proof schema showing that any cross-task `mbarrier` happens-before
   graph admitting a strictly increasing rank function is deadlock-free,
   instantiated on a 2-CTA `SWAP_Q1_V0` (`Q0 -> V0 -> Q1`) TMA/MMA schedule.
3. **Hardware Cluster Launch Control (CLC) Phase-Toggle Lockstep (`clc_phase_lockstep`):**
   Proves exact opposite phase parity (`producer = 1`, consumers `= 0`, toggled
   via `^= 1`) across arbitrarily many tiles `t ≥ 0` with zero phase drift.
-/

namespace GpuPrimitives.BarrierProtocol

/-! ## 1. Generic `N`-Slot `mbarrier` Ring-Buffer Safety -/

/-- Ring slot index `step % N`. -/
def bufIdx (step N : Nat) : Nat := step % N

/-- Phase parity bit `(step / N) % 2` matching Hopper/Blackwell `mbarrier` wait/arrive semantics. -/
def bufPhase (step N : Nat) : Nat := (step / N) % 2

/-- Bit-flip (`phase ^ 1`) on `{0, 1}`. -/
def flipPhase (p : Nat) : Nat := 1 - (p % 2)

/-- Consecutive visits to the same ring slot `b` at `step` and `step + N` always
    have strictly opposite phase bits, preventing stale-phase aliasing. -/
theorem ring_phase_flips_every_lap (step N : Nat) (hN : 0 < N) :
    bufIdx (step + N) N = bufIdx step N ∧
    bufPhase (step + N) N = flipPhase (bufPhase step N) := by
  unfold bufIdx bufPhase flipPhase
  constructor
  · exact Nat.add_mod_right step N
  · rw [Nat.add_div_right step hN]
    omega

/-- Abstract state of an `N`-slot TMA/MMA `mbarrier` ring buffer.
    - `prodStep`: completed producer writes (`async_descriptor_load` commits)
    - `consStep`: completed consumer reads (`tcgen05_commit` / `barrier_arrive`)
    - `prodInFlight`: whether producer is currently writing slot `prodStep % N`
    - `consInFlight`: whether consumer is currently reading slot `consStep % N` -/
structure RingState (N : Nat) where
  prodStep : Nat
  consStep : Nat
  prodInFlight : Bool
  consInFlight : Bool

/-- Initial state before tile 0: all `N` slots empty, nothing in flight. -/
def RingState.init (N : Nat) : RingState N where
  prodStep := 0
  consStep := 0
  prodInFlight := false
  consInFlight := false

/-- Number of slots currently occupied or being written by the producer. -/
def RingState.occupied {N : Nat} (s : RingState N) : Nat :=
  s.prodStep + (if s.prodInFlight then 1 else 0)

/-- Safety invariant for an `N`-slot `mbarrier` ring buffer:
    1. Consumer never reads ahead of completed producer writes.
    2. Producer never writes more than `N` slots ahead of completed consumer releases. -/
def RingState.Safe {N : Nat} (s : RingState N) : Prop :=
  s.consStep + (if s.consInFlight then 1 else 0) ≤ s.prodStep ∧
  s.prodStep + (if s.prodInFlight then 1 else 0) ≤ s.consStep + N

/-- Valid hardware `mbarrier` ring transitions:
    - `prodAcquire`: `barrier_wait(empties[prodStep % N], phase ^ 1)` succeeds iff `prodStep < consStep + N`
    - `prodCommit`: async load completes and arrives on `fulls[prodStep % N]`
    - `consAcquire`: `barrier_wait(fulls[consStep % N], phase)` succeeds iff `consStep < prodStep`
    - `consRelease`: consumer commits/arrives on `empties[consStep % N]` -/
inductive RingStep {N : Nat} : RingState N → RingState N → Prop where
  | prodAcquire (s : RingState N) (hfree : s.prodInFlight = false)
      (hwait : s.prodStep < s.consStep + N) :
      RingStep s { s with prodInFlight := true }
  | prodCommit (s : RingState N) (hbusy : s.prodInFlight = true) :
      RingStep s { s with prodStep := s.prodStep + 1, prodInFlight := false }
  | consAcquire (s : RingState N) (hfree : s.consInFlight = false)
      (hwait : s.consStep < s.prodStep) :
      RingStep s { s with consInFlight := true }
  | consRelease (s : RingState N) (hbusy : s.consInFlight = true) :
      RingStep s { s with consStep := s.consStep + 1, consInFlight := false }

/-- Reflexive-transitive closure of `RingStep` (all reachable states). -/
inductive RingReach {N : Nat} : RingState N → RingState N → Prop where
  | refl (s : RingState N) : RingReach s s
  | step {s₁ s₂ s₃ : RingState N} : RingReach s₁ s₂ → RingStep s₂ s₃ → RingReach s₁ s₃

theorem ring_init_safe (N : Nat) : (RingState.init N).Safe := by
  unfold RingState.Safe RingState.init
  simp

theorem ring_step_preserves_safe {N : Nat} {s₁ s₂ : RingState N}
    (hs : s₁.Safe) (ht : RingStep s₁ s₂) : s₂.Safe := by
  unfold RingState.Safe at hs ⊢
  cases ht with
  | prodAcquire hfree hwait =>
    simp only [hfree, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    omega
  | prodCommit hbusy =>
    simp only [hbusy, ↓reduceIte, Bool.false_eq_true] at hs ⊢
    omega
  | consAcquire hfree hwait =>
    simp only [hfree, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    omega
  | consRelease hbusy =>
    simp only [hbusy, ↓reduceIte, Bool.false_eq_true] at hs ⊢
    omega

/-- Every state reachable from `RingState.init N` satisfies `Safe`. -/
theorem ring_reach_safe {N : Nat} {s : RingState N}
    (hr : RingReach (RingState.init N) s) : s.Safe := by
  induction hr with
  | refl => exact ring_init_safe N
  | step _ hstep ih => exact ring_step_preserves_safe ih hstep

/-- Data-race freedom (no-overwrite) for any `N`-slot ring buffer: whenever producer
    and consumer are simultaneously in flight, they operate on strictly distinct slots. -/
theorem ring_no_overwrite {N : Nat} {s : RingState N}
    (hr : RingReach (RingState.init N) s)
    (hp : s.prodInFlight = true) (hc : s.consInFlight = true) :
    bufIdx s.prodStep N ≠ bufIdx s.consStep N := by
  have hs := ring_reach_safe hr
  unfold RingState.Safe at hs
  simp only [hp, hc, ↓reduceIte] at hs
  unfold bufIdx
  intro heq
  have hdiff_pos : 0 < s.prodStep - s.consStep := by omega
  have hdiff_lt : s.prodStep - s.consStep < N := by omega
  have hdm1 := Nat.div_add_mod s.prodStep N
  have hdm2 := Nat.div_add_mod s.consStep N
  have hq : s.consStep / N < s.prodStep / N := by
    apply Classical.byContradiction
    intro hle
    have hmul : N * (s.prodStep / N) ≤ N * (s.consStep / N) :=
      Nat.mul_le_mul_left N (by omega)
    omega
  have hge : N * (s.consStep / N) + N ≤ N * (s.prodStep / N) := by
    have : s.consStep / N + 1 ≤ s.prodStep / N := by omega
    calc N * (s.consStep / N) + N
        = N * (s.consStep / N + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ N * (s.prodStep / N) := Nat.mul_le_mul_left N this
  omega

/-- Progress (deadlock-freedom): for any `N ≥ 1`, at every reachable state,
    at least one hardware `RingStep` transition is enabled. -/
theorem ring_deadlock_free {N : Nat} {s : RingState N} (hN : 0 < N)
    (hr : RingReach (RingState.init N) s) :
    ∃ s', RingStep s s' := by
  have hs := ring_reach_safe hr
  unfold RingState.Safe at hs
  cases hp : s.prodInFlight with
  | true => exact ⟨_, RingStep.prodCommit s hp⟩
  | false =>
    cases hc : s.consInFlight with
    | true => exact ⟨_, RingStep.consRelease s hc⟩
    | false =>
      by_cases hlt : s.consStep < s.prodStep
      · exact ⟨_, RingStep.consAcquire s hc hlt⟩
      · have hcan : s.prodStep < s.consStep + N := by
          simp only [hp, hc, Bool.false_eq_true, ↓reduceIte] at hs
          omega
        exact ⟨_, RingStep.prodAcquire s hp hcan⟩

/-! ## 2. Generic Topological-Rank DAG Acyclicity (Zero Axioms) -/

/-- Non-empty directed path in an arbitrary happens-before dependency relation `Dep`. -/
inductive DepPath {E : Type} (Dep : E → E → Prop) : E → E → Prop where
  | single {a b : E} : Dep a b → DepPath Dep a b
  | trans {a b c : E} : DepPath Dep a b → Dep b c → DepPath Dep a c

theorem depPath_increases_rank {E : Type} {Dep : E → E → Prop} (rank : E → Nat)
    (hstep : ∀ {a b}, Dep a b → rank a < rank b)
    {a b : E} (h : DepPath Dep a b) : rank a < rank b := by
  induction h with
  | single hdep => exact hstep hdep
  | trans _ hdep ih => exact Nat.lt_trans ih (hstep hdep)

/-- Generic zero-axiom acyclicity theorem: any happens-before graph admitting
    a strictly increasing topological rank has zero deadlock cycles. -/
theorem dag_acyclic_of_rank {E : Type} {Dep : E → E → Prop} (rank : E → Nat)
    (hstep : ∀ {a b}, Dep a b → rank a < rank b) (e : E) :
    ¬ DepPath Dep e e := by
  intro hcycle
  exact Nat.lt_irrefl (rank e) (depPath_increases_rank rank hstep hcycle)

/-! ### Worked Example: 2-CTA `SWAP_Q1_V0` (`Q0 -> V0 -> Q1`) Schedule Acyclicity -/

/-- Events in one tile iteration of a 2-CTA `SWAP_Q1_V0` warp-specialized pipeline. -/
inductive SwapQ1V0Event where
  | loadK0
  | loadQ0
  | loadV0
  | loadQ1
  | mmaQK0
  | mmaQK1
  | mmaPV0
  deriving DecidableEq

/-- Program-order (`po`) and cross-task `mbarrier` synchronizes-with (`sw`) edges. -/
inductive SwapQ1V0Dep : SwapQ1V0Event → SwapQ1V0Event → Prop where
  | po_Q0_V0   : SwapQ1V0Dep .loadQ0 .loadV0
  | po_V0_Q1   : SwapQ1V0Dep .loadV0 .loadQ1
  | po_QK0_QK1 : SwapQ1V0Dep .mmaQK0 .mmaQK1
  | po_QK1_PV0 : SwapQ1V0Dep .mmaQK1 .mmaPV0
  | sw_K0      : SwapQ1V0Dep .loadK0 .mmaQK0
  | sw_Q0      : SwapQ1V0Dep .loadQ0 .mmaQK0
  | sw_Q1      : SwapQ1V0Dep .loadQ1 .mmaQK1
  | sw_V0      : SwapQ1V0Dep .loadV0 .mmaPV0

/-- Topological rank witnessing acyclicity of `SwapQ1V0Dep`. -/
def swapRank : SwapQ1V0Event → Nat
  | .loadK0 => 0
  | .loadQ0 => 0
  | .loadV0 => 1
  | .loadQ1 => 2
  | .mmaQK0 => 1
  | .mmaQK1 => 3
  | .mmaPV0 => 4

/-- 2-CTA `SWAP_Q1_V0` deadlock-freedom (zero axioms). -/
theorem swapQ1V0_acyclic (e : SwapQ1V0Event) : ¬ DepPath SwapQ1V0Dep e e :=
  dag_acyclic_of_rank swapRank (fun h => by cases h <;> decide) e

/-! ## 3. Hardware CLC Producer / Consumer Phase-Toggle Lockstep -/

/-- CLC producer phase on tile `t`: initialized to `1`, toggled via `^= 1` each tile. -/
def clcProducerPhase : Nat → Nat
  | 0     => 1
  | t + 1 => flipPhase (clcProducerPhase t)

/-- CLC consumer phase on tile `t` (shared across all consumer warp groups):
    initialized to `0`, toggled via `^= 1` each tile. -/
def clcConsumerPhase : Nat → Nat
  | 0     => 0
  | t + 1 => flipPhase (clcConsumerPhase t)

/-- For every tile `t ≥ 0`, producer and all consumers stay in exact opposite
    phase parity (`clcProducerPhase t = flipPhase (clcConsumerPhase t)`) with zero drift. -/
theorem clc_phase_lockstep (t : Nat) :
    clcProducerPhase t = (t + 1) % 2 ∧
    clcConsumerPhase t = t % 2 ∧
    clcProducerPhase t = flipPhase (clcConsumerPhase t) := by
  induction t with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨hp, hc, _⟩
    unfold clcProducerPhase clcConsumerPhase flipPhase
    rw [hp, hc]
    omega

end GpuPrimitives.BarrierProtocol
