/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.DegreeFibreSwitches.BoxMinDefs

/-!
# Feasibility of partial changes of a minimum pair

Copy counts are compared separately at each coordinate. The two halves
of one color may contain copies of the same pair, but a pair cannot occur
in opposite colors once the common background has been removed.
-/

@[expose] public section
namespace DegreeBox.MinMix

variable {n : Nat} {c : Caps n} {U R B R₁ R₂ B₁ B₂ : Graph n} {e : Edge n}

/-- Any independent choice of a red part and a blue part stays within the box. -/
theorem combine (h : Minimal c U R B) (p : R.Perm (R₁ ++ R₂)) (q : B.Perm (B₁ ++ B₂)) :
    Fits c (U ++ (R₁ ++ B₁)) := by
  have red (f : Edge n) (hf : f ∈ R₁) : f ∈ R :=
    p.mem_iff.mpr (List.mem_append.mpr (.inl hf))
  have blue (f : Edge n) (hf : f ∈ B₁) : f ∈ B :=
    q.mem_iff.mpr (List.mem_append.mpr (.inl hf))
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with base | either
    · exact h.left.1 f (List.mem_append.mpr (.inl base))
    rcases List.mem_append.mp either with r | b
    · exact h.left.1 f (List.mem_append.mpr (.inr (red f r)))
    · exact h.right.1 f (List.mem_append.mpr (.inr (blue f b)))
  · intro f
    by_cases r : f ∈ R₁
    · have none : f ∉ B₁ := fun b => h.apart f (red f r) (blue f b)
      have bound := h.left.2 f
      rw [List.count_append, p.count_eq f, List.count_append] at bound
      rw [List.count_append, List.count_append, List.count_eq_zero.mpr none]
      omega
    · have bound := h.right.2 f
      rw [List.count_append, q.count_eq f, List.count_append] at bound
      rw [List.count_append, List.count_append, List.count_eq_zero.mpr r]
      omega

/-- If the chord has a spare unit, add it to the mixed state. -/
theorem push (h : Minimal c U R B) (p : R.Perm (R₁ ++ R₂)) (q : B.Perm (B₁ ++ B₂))
    (he : e.1.val < e.2.val) (hr : e ∉ R) (hb : e ∉ B) (room : U.count e < c e) :
    Fits c (e :: (U ++ (R₁ ++ B₁))) := by
  have mix := combine h p q
  have r : e ∉ R₁ := fun m => hr (p.mem_iff.mpr (List.mem_append.mpr (.inl m)))
  have b : e ∉ B₁ := fun m => hb (q.mem_iff.mpr (List.mem_append.mpr (.inl m)))
  constructor
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | tail
    · exact he
    · exact mix.1 f tail
  · intro f
    by_cases eq : e = f
    · subst f
      simp only [List.count_cons, List.count_append, List.count_eq_zero.mpr r,
        List.count_eq_zero.mpr b, beq_self_eq_true, ite_true]
      omega
    · simpa [List.count_cons, eq] using mix.2 f

/-- A full positive coordinate supplies a copy from the common background. -/
theorem take {U : Graph n} (hc : 0 < c e) (full : ¬ U.count e < c e) :
    U.Perm (e :: U.erase e) := by
  apply List.perm_cons_erase
  by_cases mem : e ∈ U
  · exact mem
  have zero := List.count_eq_zero.mpr mem
  omega

/-- Swap parts of a presentation without imposing an order on its copies. -/
theorem swap {X Y Z : Graph n} (p : X.Perm (Y ++ Z)) : X.Perm (Z ++ Y) :=
  p.trans List.perm_append_comm

end DegreeBox.MinMix
end
