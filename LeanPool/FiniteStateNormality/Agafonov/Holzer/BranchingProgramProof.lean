/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.BranchingProgram
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.LemmaTwo
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators

/-!
# Configuration slots for layered branching programs

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), Lemma 12.
The bounded marked positions admit exactly the required polynomial
number of configuration slots. A timed configuration graph recognizes
the nonuniform language only at program exhaustion.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- The state and the k bounded head positions constitute a slot;
the right marker is included, also at length zero. -/
abbrev ProgramSlot (k q n : ℕ) := Fin q × (Fin k → Fin (n+2))

/-- An explicit slot encoding, independent of input letters. -/
def programSlot {k q n : ℕ} (c : HolzerConfig k q n) : ProgramSlot k q n :=
  (c.state,c.pos)

/-- Decode a slot as an actual bounded configuration. -/
def slotConfig {k q n : ℕ} (s : ProgramSlot k q n) : HolzerConfig k q n :=
  ⟨s.1,s.2⟩

/-- Equivalence between machine configurations and branching-program slots. -/
def programSlotEquiv (k q n : ℕ) : HolzerConfig k q n ≃ ProgramSlot k q n where
  toFun := programSlot
  invFun := slotConfig
  left_inv c := by cases c; rfl
  right_inv s := by cases s; rfl

/-- The exact layer width before refining a simultaneous view into
single-variable queries and bounded action choices. -/
theorem programSlot_card (k q n : ℕ) :
    Fintype.card (ProgramSlot k q n) = q * (n+2)^k := by
  simp [ProgramSlot]

/-- The slot encoding to a numbered layer has the same width at all
times for a given input length. -/
noncomputable def programSlotCode (k q n : ℕ) :
    ProgramSlot k q n ≃ Fin (Fintype.card (ProgramSlot k q n)) :=
  Fintype.equivFin _

/-- Timed configuration edges can be computed from the k observed
symbols. Their definition retains legal movement, so a blocked
configuration has no outgoing graph edge. -/
def SlotEdge {k q : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (w : List Bool) (t : ℕ) (s r : ProgramSlot k q w.length) : Prop :=
  HolzerStep (HolzerNonuniformExecution M) w t (slotConfig s) (slotConfig r)

/-- Reachability in the timed slot graph, including the empty program. -/
def SlotReach {k q : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (w : List Bool) : ℕ → ProgramSlot k q w.length → Prop
  | 0,s => s = programSlot (HolzerInitial M.start)
  | t+1,s => ∃ r, SlotReach M w t r ∧ SlotEdge M w t r s

theorem slotReach_iff_run {k q : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (w : List Bool) (t : ℕ) (s : ProgramSlot k q w.length) :
    SlotReach M w t s ↔ HolzerRun (HolzerNonuniformExecution M) w t (slotConfig s) := by
  induction t generalizing s with
  | zero =>
      constructor
      · intro hs
        change s = programSlot (HolzerInitial M.start) at hs
        subst s
        rfl
      · intro hs
        change slotConfig s = HolzerInitial M.start at hs
        change s = programSlot (HolzerInitial M.start)
        cases s with
        | mk p v =>
          exact congrArg programSlot hs
  | succ t ih =>
      constructor
      · rintro ⟨r,hr,he⟩
        exact ⟨slotConfig r,(ih r).mp hr,he⟩
      · rintro ⟨c,hc,he⟩
        exact ⟨programSlot c,(ih (programSlot c)).mpr hc,he⟩

/-- Graph acceptance is exactly the nonuniform completed-program
acceptance, not entry into an accepting state at an intermediate layer. -/
theorem slotAccepts_iff {k q : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (w : List Bool) :
    HolzerNonuniformAccepts M w ↔
      ∃ s : ProgramSlot k q w.length,
        SlotReach M w (M.program w.length).length s ∧ s.1 ∈ M.final := by
  constructor
  · rintro ⟨c,hc,hf⟩
    exact ⟨programSlot c,(slotReach_iff_run M w _ _).mpr hc,hf⟩
  · rintro ⟨s,hs,hf⟩
    exact ⟨slotConfig s,(slotReach_iff_run M w _ s).mp hs,hf⟩

/-- A graph edge is determined by its effective action and bounded
source configuration. This is useful when refining the finite
choice of legal actions into binary split nodes. -/
theorem slotEdge_unique {k q : ℕ} (M : HolzerNonuniformMachine Bool k q)
    (hd : HolzerNuDeterministic M) (w : List Bool) (t : ℕ)
    (s r v : ProgramSlot k q w.length)
    (hr : SlotEdge M w t s r) (hv : SlotEdge M w t s v) : r = v := by
  obtain ⟨a,δ,hδ,ha,hs,hp⟩ := hr
  obtain ⟨b,η,hη,hb,hs',hp'⟩ := hv
  change (M.program w.length)[t]? = some δ at hδ
  change (M.program w.length)[t]? = some η at hη
  have he : δ = η := Option.some.inj (hδ.symm.trans hη)
  subst η
  have hm : δ ∈ M.program w.length := List.mem_of_getElem? hδ
  have hab := hd w.length δ hm (slotConfig s).state
    (HolzerObserve w (slotConfig s)) a b ha hb
  subst b
  apply Prod.ext
  · exact hs.trans hs'.symm
  · funext i
    apply Fin.ext
    have hi := hp i
    have hj := hp' i
    change Int.ofNat (r.2 i).val =
      Int.ofNat (s.2 i).val + HolzerOffset (a.2 i) at hi
    change Int.ofNat (v.2 i).val =
      Int.ofNat (s.2 i).val + HolzerOffset (a.2 i) at hj
    simp only [Int.ofNat_eq_natCast] at hi hj
    omega

/-- The exact polynomial width bound of the configuration layers.
The state set is nonempty because the machine has a start state. -/
theorem slotWidth_bound {k q : ℕ} (M : HolzerNonuniformMachine Bool k q) :
    ∃ C : ℕ, 0 < C ∧ ∀ n, Fintype.card (ProgramSlot k q n) ≤ C*(n+2)^k := by
  refine ⟨q,?_,?_⟩
  · exact Nat.zero_lt_of_lt M.start.isLt
  · intro n
    rw [programSlot_card]

end Agafonov.Holzer
