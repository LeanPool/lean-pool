/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets

/-! When a stabilizer has been checked for a catalogue count, reuse the
verified numerical actions in later checks of the individual keys. -/

@[expose] public section

namespace EN.Certificate

/-- Compare the two marked edges first. The leaf vector only matters when
both of the mark indices tie. -/
def compactTargetCompare {n : Fin 6} (T : LabelledPattern (n.val + 2)) (p : CompactAction) : Bool :=
  let a := LabelledPattern.pairIndex T.firstMark.1 T.firstMark.2
  let b := LabelledPattern.pairIndex T.secondMark.1 T.secondMark.2
  let edge (e : Fin (n.val + 2) × Fin (n.val + 2)) :=
    pairNumber (n.val + 2) p.images[e.1.val]! p.images[e.2.val]!
  let c := min (edge T.firstMark) (edge T.secondMark)
  let d := max (edge T.firstMark) (edge T.secondMark)
  decide (min a b < c) || (decide (min a b = c) &&
    (decide (max a b < d) || (decide (max a b = d) &&
      decide (List.ofFn (fun i => (T.leaves i).val) ≤
        List.ofFn (fun i : Fin (n.val + 2) => (T.leaves (Fin.ofNat _ p.inverse[i.val]!)).val)))))

private theorem compareNatPrefix (a b : ℕ) (x y : List ℕ) :
    a :: x ≤ b :: y ↔ a < b ∨ a = b ∧ x ≤ y := by
  constructor
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · change List.Lex (· < ·) (a :: x) (b :: y) at h
      rcases List.cons_lex_cons_iff.mp h with h | ⟨he, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨he, le_of_lt h⟩
    · obtain ⟨he, hs⟩ := List.cons.inj h
      exact Or.inr ⟨he, hs.le⟩
  · rintro (h | ⟨rfl, h⟩)
    · exact le_of_lt (List.Lex.rel h)
    · exact List.cons_le_cons _ h

theorem compactTargetCompare_eq {n : Fin 6} (T : LabelledPattern (n.val + 2)) (p : CompactAction) :
    compactTargetCompare T p = decide (keyWithMask T T.mask (Equiv.refl _) ≤ compactKey T p) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [compactTargetCompare, keyWithMask, compactKey, Equiv.refl_apply, Equiv.refl_symm,
    List.cons_append, List.nil_append, compareNatPrefix, lt_irrefl, false_or, true_and,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

/-- Verify the key fields before applying the short-circuit comparison to
all the supplied automorphisms. -/
def preparedTargetOK {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction)
    (key : PatternKey) : Bool :=
  (markAtIndex m key.firstMark).any fun p =>
    (markAtIndex m key.secondMark).any fun q =>
      let T := candidateTargetLabel m key p q
      decide (replayLabelFields T = key ∧ n.val + 2 + (List.ofFn fun i => (T.leaves i).val).sum
        ≤ 7 ∧
        markIndex p ≤ markIndex q) && actions.all (compactTargetCompare T)

theorem preparedTargetOK_eq {n : Fin 6} (m : ActiveMask n) (actions : List CompactAction)
    (key : PatternKey) : preparedTargetOK m actions key = compactTargetOK m actions key := by
  unfold preparedTargetOK compactTargetOK
  have hf (T : LabelledPattern (n.val + 2)) : compactTargetCompare T =
      fun a => decide (keyWithMask T T.mask (Equiv.refl _) ≤ compactKey T a) :=
    funext (compactTargetCompare_eq T)
  simp only [hf, candidateTargetLabel]
  rfl

/-- Check target keys using a common list of stabilizer actions. -/
def sharedTargetsWithActionsOK {n : Fin 6} (m : ActiveMask n)
    (actions : List CompactAction) (targets : List PatternKey) : Bool :=
  decide (graphFromMask (n.val + 2) m.val).Connected && targets.all (preparedTargetOK m actions)

theorem sharedTargetsWithActionsOK_sound {n : Fin 6} (m : ActiveMask n)
    (hmin : ∀ p, m ≤ permuteMask m p) (actions : List CompactAction)
    (hactions : compactStabilizer m = actions) (targets : List PatternKey)
    (h : sharedTargetsWithActionsOK m actions targets = true)
    (key : PatternKey) (hk : key ∈ targets) : ∃ K, serialize K = key := by
  apply sharedTargetsOK_sound m hmin targets _ key hk
  have hf : preparedTargetOK m actions = compactTargetOK m actions := funext
    (preparedTargetOK_eq m actions)
  simpa only [sharedTargetsOK, sharedTargetsWithActionsOK, hactions, hf] using h

/-- Reuse the forward permutation images checked by a seven-vertex count. -/
def sevenTargetsWithImagesOK (m : ActiveMask 5) (images : List (Array ℕ))
    (targets : List PatternKey) : Bool :=
  if m = completeSeven then canonicalTargetsOKSeven m targets
  else decide (graphFromMask 7 m.val).Connected && targets.all (sevenTargetOK m images)

theorem sevenTargetsWithImagesOK_sound (m : ActiveMask 5) (hmin : ∀ p, m ≤ permuteMask m p)
    (images : List (Array ℕ)) (himages : backtrackImages m = images) (targets : List PatternKey)
    (h : sevenTargetsWithImagesOK m images targets = true)
    (key : PatternKey) (hk : key ∈ targets) : ∃ K, serialize K = key := by
  apply sharedTargetsOK_seven_sound m hmin targets _ key hk
  simpa only [sharedTargetsOKSeven, sevenTargetsWithImagesOK, himages] using h

end EN.Certificate
