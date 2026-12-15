/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Predictable exploration rules and the values they read. -/

@[expose] public section

namespace FPPFluctuations.Explore

noncomputable section

open MeasureTheory

variable {I Ξ : Type*} [MeasurableSpace Ξ]

/-- A predictable reading rule: the `k`-th index read is a function of the `k` values already read,
and it is never an index read before. -/
structure ReadingRule (I Ξ : Type*) [MeasurableSpace Ξ] where
  /-- Index of the next entry to read, as a function of the values already read. -/
  next : (k : ℕ) → (Fin k → Ξ) → I
  measurableSet_next : ∀ k i, MeasurableSet {v : Fin k → Ξ | next k v = i}
  fresh : ∀ (k : ℕ) (v : Fin k → Ξ) (j : Fin k),
    next k v ≠ next j (fun l => v (Fin.castLE (le_of_lt j.isLt) l))

/-- The sequence of values read from an array `W` by a reading rule. -/
def readValues (R : ReadingRule I Ξ) (W : I → Ξ) : ℕ → Ξ
  | k => W (R.next k fun l => readValues R W l)
termination_by k => k
decreasing_by exact l.isLt

/-- The first `k` values read. -/
def readPrefix (R : ReadingRule I Ξ) (W : I → Ξ) (k : ℕ) : Fin k → Ξ :=
  fun l => readValues R W l

/-- The old-cell reading rule of a selection `(old cell, destination)`. -/
def oldRule [Countable I] (sel : (k : ℕ) → (Fin k → Ξ) → I × I)
    (hmeas : ∀ k p, MeasurableSet {v : Fin k → Ξ | sel k v = p})
    (hfresh : ∀ (k : ℕ) (v : Fin k → Ξ) (j : Fin k),
      (sel k v).1 ≠ (sel j (fun l => v (Fin.castLE (le_of_lt j.isLt) l))).1) :
    ReadingRule I Ξ where
  next k v := (sel k v).1
  measurableSet_next k i := by
    have h : {v : Fin k → Ξ | (sel k v).1 = i} =
        ⋃ d : I, {v : Fin k → Ξ | sel k v = (i, d)} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hv
        exact ⟨(sel k v).2, Prod.ext hv rfl⟩
      · rintro ⟨d, hd⟩
        exact congrArg Prod.fst hd
    rw [h]
    exact MeasurableSet.iUnion fun d => hmeas k (i, d)
  fresh := hfresh

theorem readValues_eq (R : ReadingRule I Ξ) (W : I → Ξ) (k : ℕ) :
    readValues R W k = W (R.next k (readPrefix R W k)) := by
  rw [readValues]
  rfl

/-- The index visited at a given step of a run. -/
def readIndex (R : ReadingRule I Ξ) (W : I → Ξ) (k : ℕ) : I :=
  R.next k (readPrefix R W k)

theorem readIndex_ne_of_lt (R : ReadingRule I Ξ) (W : I → Ξ) {l k : ℕ} (h : l < k) :
    readIndex R W k ≠ readIndex R W l :=
  R.fresh k (readPrefix R W k) ⟨l, h⟩

theorem readPrefix_congr (R : ReadingRule I Ξ) {W V : I → Ξ} {k : ℕ}
    (h : ∀ l < k, V (readIndex R W l) = W (readIndex R W l)) :
    readPrefix R V k = readPrefix R W k := by
  have he : ∀ l < k, readValues R V l = readValues R W l := by
    intro l
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      intro hl
      have hp : readPrefix R V l = readPrefix R W l :=
        funext fun j => ih j j.isLt (j.isLt.trans hl)
      rw [readValues_eq R V, readValues_eq R W, hp]
      exact h l hl
  exact funext fun j => he j j.isLt

/-- A countable choice among measurable maps with measurable choice fibers is measurable. -/
theorem measurable_countable_choice {α β κ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable κ] (c : α → κ) (f : κ → α → β)
    (hc : ∀ j, MeasurableSet {a | c a = j}) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun a => f (c a) a) := by
  intro s hs
  have he : (fun a => f (c a) a) ⁻¹' s =
      ⋃ j, {a | c a = j} ∩ (f j) ⁻¹' s := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · exact fun ha => ⟨c a, rfl, ha⟩
    · rintro ⟨j, rfl, ha⟩
      exact ha
  rw [he]
  exact MeasurableSet.iUnion fun j => (hc j).inter (hf j hs)

theorem measurable_readValues [Countable I] (R : ReadingRule I Ξ) :
    Measurable (readValues R) := by
  apply measurable_pi_iff.mpr
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hp : Measurable (fun W => readPrefix R W k) :=
      measurable_pi_iff.mpr fun j => ih j j.isLt
    simp only [readValues_eq]
    exact measurable_countable_choice (fun W => readIndex R W k) (fun i W => W i)
      (fun i => hp (R.measurableSet_next k i)) measurable_pi_apply

theorem measurable_readPrefix [Countable I] (R : ReadingRule I Ξ) (k : ℕ) :
    Measurable (fun W => readPrefix R W k) :=
  measurable_pi_iff.mpr fun j => (measurable_pi_apply j.val).comp (measurable_readValues R)

theorem measurableSet_readIndex [Countable I] (R : ReadingRule I Ξ) (k : ℕ) (i : I) :
    MeasurableSet {W | readIndex R W k = i} :=
  measurable_readPrefix R k (R.measurableSet_next k i)

end

end FPPFluctuations.Explore
