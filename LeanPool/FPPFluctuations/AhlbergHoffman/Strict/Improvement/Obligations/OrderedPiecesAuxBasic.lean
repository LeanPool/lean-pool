/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-!
# One-coordinate helper lemmas for `orderedPieces`

The running maximum `runMax f i = max_{k ≤ i} f k` of a real walk and the first-crossing length `fcl
f m i`
of step `i` towards the level `f m` (the length of `I_i = (M_i, min {f m, f (i+1)}]`).
A step is `CoordKeep`: it is an upward step of size at most `B` whose first-crossing interval has
length at least
half of the step. For such a step the left endpoint `runMax f i` of the interval represents the
start of the step:
it lies within `B` of `f i`, between `f 0` and `f m`, and the representatives of two kept steps `i <
j` are separated
by half of the step at `i`. Finally a counting lemma for a finite set of indices whose values are
separated by a
fixed gap inside a bounded interval.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Strict.Improvement.OrderedPiecesAux

/-- The running maximum `max_{k ≤ i} f k` of a real walk. -/
noncomputable def runMax (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | i + 1 => max (runMax f i) (f (i + 1))

/-- The running maximum is the greatest earlier value. -/
theorem isGreatest_runMax (f : ℕ → ℝ) (i : ℕ) : IsGreatest (f '' Set.Iic i) (runMax f i) := by
  induction i with
  | zero =>
    refine ⟨⟨0, Set.mem_Iic.2 (le_refl _), rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    have : k = 0 := Nat.le_zero.1 hk
    subst this
    exact le_refl _
  | succ i ih =>
    constructor
    · rcases le_total (runMax f i) (f (i + 1)) with h | h
      · have e : runMax f (i + 1) = f (i + 1) := max_eq_right h
        rw [e]
        exact ⟨i + 1, Set.mem_Iic.2 (le_refl _), rfl⟩
      · have e : runMax f (i + 1) = runMax f i := max_eq_left h
        rw [e]
        obtain ⟨k, hk, hk'⟩ := ih.1
        exact ⟨k, Nat.le_succ_of_le hk, hk'⟩
    · rintro _ ⟨k, hk, rfl⟩
      rcases Nat.lt_or_ge k (i + 1) with h | h
      · exact le_trans (ih.2 ⟨k, Nat.le_of_lt_succ h, rfl⟩) (le_max_left _ _)
      · have : k = i + 1 := le_antisymm hk h
        subst this
        exact le_max_right _ _

/-- Every earlier value of the walk is at most the running maximum. -/
theorem le_runMax (f : ℕ → ℝ) {k i : ℕ} (h : k ≤ i) : f k ≤ runMax f i :=
  (isGreatest_runMax f i).2 ⟨k, h, rfl⟩

/-- The length of the first-crossing interval `(M_i, min {f m, f (i + 1)}]` of step `i`. -/
noncomputable def fcl (f : ℕ → ℝ) (m i : ℕ) : ℝ := max 0 (min (f m) (f (i + 1)) - runMax f i)

/-- Step `i` of the walk `f` (with `m` steps) is an upward step of size at most `B` whose
first-crossing interval has
length at least half of the step. -/
def CoordKeep (f : ℕ → ℝ) (m i : ℕ) (B : ℝ) : Prop :=
  0 < f (i + 1) - f i ∧ f (i + 1) - f i ≤ B ∧ (f (i + 1) - f i) / 2 ≤ fcl f m i

variable {f : ℕ → ℝ} {m i j : ℕ} {B : ℝ}

/-- The representative of the start of a kept step plus half of the step still lies below the next
value and the
terminal value. -/
theorem CoordKeep.add_le (h : CoordKeep f m i B) :
    runMax f i + (f (i + 1) - f i) / 2 ≤ min (f m) (f (i + 1)) := by
  obtain ⟨hpos, -, hlen⟩ := h
  unfold fcl at hlen
  rcases le_max_iff.1 hlen with h0 | h0
  · linarith
  · linarith

/-- The representative is at least the true start. -/
theorem CoordKeep.le_runMax (_h : CoordKeep f m i B) : f i ≤ runMax f i :=
  OrderedPiecesAux.le_runMax f le_rfl

/-- The representative is within `B` of the true start. -/
theorem CoordKeep.runMax_lt (h : CoordKeep f m i B) : runMax f i < f i + B := by
  have h1 := h.add_le
  have h2 := min_le_right (f m) (f (i + 1))
  obtain ⟨hpos, hB, -⟩ := h
  linarith

/-- The representative lies below the terminal value. -/
theorem CoordKeep.runMax_le_end (h : CoordKeep f m i B) : runMax f i ≤ f m := by
  have h1 := h.add_le
  have h2 := min_le_left (f m) (f (i + 1))
  obtain ⟨hpos, -, -⟩ := h
  linarith

/-- A kept start is at most `B` below the initial value. -/
theorem CoordKeep.start (h : CoordKeep f m i B) : f 0 - B ≤ f i := by
  have h1 := h.runMax_lt
  have h2 := OrderedPiecesAux.le_runMax f (Nat.zero_le i)
  linarith

/-- A kept start is at most the terminal value. -/
theorem CoordKeep.le_end (h : CoordKeep f m i B) : f i ≤ f m :=
  h.le_runMax.trans h.runMax_le_end

/-- Kept starts are ordered up to `B`. -/
theorem CoordKeep.order (hi : CoordKeep f m i B) (hj : CoordKeep f m j B) (hij : i < j) :
    f i - B ≤ f j := by
  have h1 := hj.runMax_lt
  have h2 := OrderedPiecesAux.le_runMax f (show i + 1 ≤ j by omega)
  have h3 := hi.1
  linarith

/-- The representatives of kept steps `i < j` are separated by half of the step at `i`. -/
theorem CoordKeep.gap (hi : CoordKeep f m i B) (hij : i < j) :
    runMax f i + (f (i + 1) - f i) / 2 ≤ runMax f j := by
  have h1 := hi.add_le
  have h2 := min_le_right (f m) (f (i + 1))
  have h3 := OrderedPiecesAux.le_runMax f (show i + 1 ≤ j by omega)
  linarith

/-- A finite set of indices whose values are pairwise separated by `g` in increasing order and lie
in `[lo, hi]` has
`(card - 1) g ≤ hi - lo`. -/
theorem card_sub_one_mul_le (s : ℕ → ℝ) (g lo : ℝ) (S : Finset ℕ) :
    ∀ hi : ℝ, (∀ i ∈ S, lo ≤ s i ∧ s i ≤ hi) → (∀ i ∈ S, ∀ j ∈ S, i < j → s i + g ≤ s j) →
      S.Nonempty → ((S.card : ℝ) - 1) * g ≤ hi - lo := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro hi _ _ hS
    exact absurd hS (by simp)
  | insert a S ha ih =>
    intro hi hb hgap _
    have haS : a ∉ S := fun h => lt_irrefl _ (ha a h)
    have hba := hb a (Finset.mem_insert_self a S)
    rw [Finset.card_insert_of_notMem haS]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
      linarith [hba.1, hba.2]
    · have hle : ∀ i ∈ S, s i ≤ s a - g := fun i hi' => by
        have := hgap i (Finset.mem_insert_of_mem hi') a (Finset.mem_insert_self a S) (ha i hi')
        linarith
      have := ih (s a - g) (fun i hi' => ⟨(hb i (Finset.mem_insert_of_mem hi')).1, hle i hi'⟩)
        (fun i hi' j hj' hij => hgap i (Finset.mem_insert_of_mem hi') j (Finset.mem_insert_of_mem
        hj') hij) hne
      push_cast
      linarith [hba.2]

end AhlbergHoffman.Strict.Improvement.OrderedPiecesAux
