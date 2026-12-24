/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section4.UniformTesting

/-! # Infra86 order -/

@[expose] public section

namespace AEC
section

universe u

/-- Lower sets of a well-order are indexed, in order, by their first missing
point, with a top index for the whole order. -/
noncomputable def lowerSetIndex {X : Type u} [LinearOrder X] [WellFoundedLT X]
    (s : LowerSet X) : WithTop X := by
  classical
  by_cases h : s.carrier = Set.univ
  · exact ⊤
  · exact ↑(Classical.choose (s.lower'.eq_univ_or_Iio.resolve_left h) : X)

theorem lowerSetIndex_strictMono {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    StrictMono (lowerSetIndex (X := X)) := by
  classical
  intro s t hst
  have hsub : s.carrier ⊆ t.carrier := le_of_lt hst
  by_cases ht : t.carrier = Set.univ
  · have hs : s.carrier ≠ Set.univ := by
      intro hs
      have : s = t := LowerSet.ext (hs.trans ht.symm)
      exact (ne_of_lt hst) this
    simp only [lowerSetIndex, dite_eq_right hs, dite_eq_left ht, WithTop.coe_lt_top]
  · have hs : s.carrier ≠ Set.univ := by
      intro hs
      apply ht
      exact Set.eq_univ_of_forall (fun x => hsub (hs.symm ▸ Set.mem_univ x))
    let a : X := Classical.choose (s.lower'.eq_univ_or_Iio.resolve_left hs)
    let b : X := Classical.choose (t.lower'.eq_univ_or_Iio.resolve_left ht)
    have ha : s.carrier = Set.Iio a :=
      Classical.choose_spec (s.lower'.eq_univ_or_Iio.resolve_left hs)
    have hb : t.carrier = Set.Iio b :=
      Classical.choose_spec (t.lower'.eq_univ_or_Iio.resolve_left ht)
    have hlt : a < b := by
      by_contra hn
      have hba : b ≤ a := le_of_not_gt hn
      have hts : t.carrier ⊆ s.carrier := by
        rw [ha, hb]
        exact Set.Iio_subset_Iio hba
      have : s = t := LowerSet.ext (Set.Subset.antisymm hsub hts)
      exact (ne_of_lt hst) this
    simpa only [lowerSetIndex, dite_eq_right hs, dite_eq_right ht, WithTop.coe_lt_coe] using hlt

instance lowerSetWellFoundedLT {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    WellFoundedLT (LowerSet X) := by
  exact Subrelation.wf (fun h => lowerSetIndex_strictMono h)
    (InvImage.wf lowerSetIndex wellFounded_lt)

/-- Two well-orders admit a well-ordered amalgam over any common suborder. -/
theorem exists_wellOrder_amalgam {X I J : Type u} [LinearOrder X] [LinearOrder I]
    [LinearOrder J] [WellFoundedLT X] [WellFoundedLT I] [WellFoundedLT J]
    (e : X ↪o I) (f : X ↪o J) :
    ∃ (L : Type u) (_ : LinearOrder L) (_ : WellFoundedLT L)
      (F : I ↪o L) (H : J ↪o L), ∀ x, F (e x) = H (f x) := by
  refine ⟨LowerSet X ×ₗ WithTop (I ⊕ₗ J), inferInstance, inferInstance,
    OrderEmbedding.ofStrictMono (OrderAmalgam.place e Sum.inlₗ)
      (OrderAmalgam.place_strictMono e _ fun _ _ h => Sum.Lex.inl_lt_inl_iff.mpr h),
    OrderEmbedding.ofStrictMono (OrderAmalgam.place f Sum.inrₗ)
      (OrderAmalgam.place_strictMono f _ fun _ _ h => Sum.Lex.inr_lt_inr_iff.mpr h),
    fun x => ?_⟩
  simp only [OrderEmbedding.coe_ofStrictMono]
  rw [OrderAmalgam.place_apply, OrderAmalgam.place_apply]

end
end AEC
