/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.IsoSplitInvariant
public import LeanPool.DegreeFibreSwitches.BoxFacts
public import LeanPool.DegreeFibreSwitches.BoxDegrees

/-!
# The obstruction from two odd walks at the original capacities

Adapted from the finite-box proof in BoxSeparated.lean.
The original widths bound the concatenation directly. Internal returns to
the common root change both root counts by the same amount, leaving an
excess of two for the first colour on the first side.
-/

@[expose] public section
namespace DegreeBox

variable {n : Nat} {c : Caps n} {a : Fin n} {u v : List (Fin n)}

namespace SplitProof

private theorem sides (a : Fin n) (u : List (Fin n)) :
    onSide a u (evens (walk a u a)) ∧ onSide a u (odds (walk a u a)) := by
  have both : onSide a u (evens (walk a u a) ++ odds (walk a u a)) := by
    intro e he
    obtain ⟨h₁, h₂⟩ := walk_mem ((alt_perm (walk a u a)).mem_iff.mp he)
    simp only [List.mem_cons] at h₁ h₂ ⊢
    grind
  exact ⟨fun e he => both e (List.mem_append_left _ he),
    fun e he => both e (List.mem_append_right _ he)⟩

/-- The scores differ by two even when opposite colours use copies
of the same unordered pair. -/
theorem disconnected (h : SplitOdd c a u v) :
    ¬ Reach (Fits c) (evens (walk a u a ++ walk a v a))
      (odds (walk a u a ++ walk a v a)) := by
  have odd : (walk a u a).length % 2 = 1 := by
    rw [walk_length]
    have hu := h.1
    omega
  rw [evens_append_odd _ _ odd, odds_append_odd _ _ odd]
  intro r
  obtain ⟨eu, ou⟩ := sides a u
  obtain ⟨ev, ov⟩ := sides a v
  obtain ⟨cu, cv⟩ := clean_append.mp h.2.2.1.1
  obtain ⟨ce, co⟩ := clean_append.mp ((clean_perm (alt_perm _)).mpr cv)
  have eq := (invariant h r (support_join eu ov)).2
  rw [score_append, score_append, score_left eu, score_left ou,
    score_right h ov co, score_right h ev ce] at eq
  have diff := odd_ends cu h.1 a
  simp only [ite_true, Nat.add_zero] at eq diff
  omega

end SplitProof

/-- Alternating the concatenated odd trails supplies a disconnected pair.
Cancellation of common coordinates can only reduce the discrepancy. -/
theorem split_broken (h : SplitOdd c a u v) :
    Broken (Fits c) (u.length + v.length + 2) := by
  have fit : Fits c (walk a u a ++ walk a v a) := h.2.2.1
  have both := (fits_perm (alt_perm _)).mpr fit
  refine broken_of_pair [] (evens (walk a u a ++ walk a v a))
    (odds (walk a u a ++ walk a v a)) (fits_left both) (fits_right both) ?_
    (SplitProof.disconnected h) ?_
  · rw [← walk_split]
    apply closed_same
    · rw [walk_split]
      exact fit.1
    · rw [List.length_append, List.length_cons]
      have hu := h.1
      have hv := h.2.1
      omega
  · rw [alt_length, List.length_append, walk_length, walk_length]
    omega

end DegreeBox
