/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4LowerSpan

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), pieces of a witnessing
  partition are relative bases
- excerpt: aec.tex 4358 "D_s(X) = cl(⋃_{u∈L, u⊊s} H_u)"; with Equation (12) at s and independence
  of the whole partition, H_s is a basis of P(X_s) over D_s(X) (used at 4364 "Preservation implies
  that B_s is independent over D_s(Y)").
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_11_4_piece_relbasis (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (R : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hR : X.IsWitnessingPartition R) (s : Finset (Fin n)) (hs : s ∈ L) :
    X.IsRelBasis s (R s hs) := by
  -- aec.tex 4358: `D_s(X) = cl(⋃_{u⊊s} H_u)`; the whole partition is independent, so `H_s` is
  -- independent over the pieces strictly below `s`, and Equation (12) at `s` gives the span.
  classical
  set T := PX.mat hD hls0 hX Finset.univ
  set Ms := PX.mat hD hls0 hX s
  set ι := X.le (Finset.subset_univ s)
  have hlab : ∀ {w v : Finset (Fin n)} (hw : w ∈ L) (hv : v ∈ L) {a b}, a ∈ R w hw → b ∈ R v hv →
      X.le (Finset.subset_univ w) a = X.le (Finset.subset_univ v) b → w = v := by
    intro w v hw hv a b ha hb he
    by_contra hne
    exact Set.disjoint_left.1 (hR.1 w hw v hv hne) ⟨a, ha, rfl⟩ ⟨b, hb, he.symm⟩
  set All : Set (X.vertex Finset.univ).carrier :=
    {y | ∃ w, ∃ hw : w ∈ L, ∃ z, z ∈ R w hw ∧ X.le (Finset.subset_univ w) z = y}
  have hAll : T.Indep All := Matroid.indep_of_forall_finite_subset_indep _ fun S hS hSf =>
    ((PX.indep_iff hD hls0 hX _ S).1 (hR.2.1 S hSf hS)).2
  set Cs : Set (X.vertex s).carrier :=
    {y | ∃ w, ∃ hw : w ∈ L, ∃ hws : w ⊂ s, ∃ z, z ∈ R w hw ∧ X.le (le_of_lt hws) z = y}
  have hCsE : Cs ⊆ Ms.E := by
    rintro _ ⟨w, hw, hws, z, hz, rfl⟩
    exact PX.piece_le_mem_E hD hls0 hX hR hw _ hz
  have himg : ∀ {w : Finset (Fin n)} (hws : w ⊆ s) (z : (X.vertex w).carrier),
      ι (X.le hws z) = X.le (Finset.subset_univ w) z := fun hws z => X.le_le_apply hws _ _ z
  have hMs : Ms = T.comap ι := PX.mat_le hD hls0 hX (Finset.subset_univ s)
  have hindS : ∀ S, Ms.Indep S ↔ T.Indep (ι '' S) := fun S => by
    rw [hMs]; exact Matroid.indep_comap_image ι.injective
  have hDs : RelativeSpan K X s = Ms.closure Cs := by
    rw [infra_11_4_lower_span K D hD hls0 X PX hX R hR s]
    exact PX.pcl_eq hD hls0 hX s (by rw [← PX.mat_E hD hls0 hX s]; exact hCsE)
  set Rs := R s hs
  have hunion : ι '' (Rs ∪ Cs) ⊆ All := by
    rintro _ ⟨y, hy | ⟨w, hw, hws, z, hz, rfl⟩, rfl⟩
    · exact ⟨s, hs, y, hy, rfl⟩
    · exact ⟨w, hw, z, hz, (himg _ z).symm⟩
  have hRC : Ms.Indep (Rs ∪ Cs) := (hindS _).2 (hAll.subset hunion)
  have hCsI : Ms.Indep Cs := hRC.subset Set.subset_union_right
  have hdisj : Disjoint Rs Cs := by
    refine Set.disjoint_left.2 fun r hr hrC => ?_
    obtain ⟨w, hw, hws, z, hz, he⟩ := hrC
    exact (ne_of_lt hws) (hlab hw hs hz hr (by rw [← he]; exact (himg _ z).symm))
  have hRsE : Rs ⊆ Ms.E := hRC.subset_ground.trans' Set.subset_union_left
  refine ⟨?_, ?_⟩
  · rw [PX.indepOver_iff hD hls0 hX s, hDs, Matroid.contract_closure_eq_contract_delete,
      Matroid.delete_indep_iff]
    refine ⟨(hCsI.contract_indep_iff).2 ⟨hdisj, hRC⟩, Set.disjoint_left.2 fun r hr hrc => ?_⟩
    have hsub : Cs ⊆ (Rs ∪ Cs) \ {r} := fun c hc =>
      ⟨Or.inr hc, fun h => hrc.2 ((Set.mem_singleton_iff.1 h) ▸ hc)⟩
    exact hRC.notMem_closure_sdiff_of_mem (Or.inl hr) (Ms.closure_subset_closure hsub hrc.1)
  · rw [hDs, PX.pcl_eq hD hls0 hX s (by
        rw [← PX.mat_E hD hls0 hX s]; exact Set.union_subset hRsE (Ms.closure_subset_ground _)),
      Ms.closure_union_closure_right_eq, PX.inP_eq_closure hD hls0 hX hR s]
    congr 1
    ext y
    constructor
    · rintro ⟨w, hw, hws, z, hz, rfl⟩
      rcases eq_or_ne w s with rfl | hne
      · left
        rw [X.le_refl]; exact hz
      · exact Or.inr ⟨w, hw, Finset.ssubset_iff_subset_ne.2 ⟨hws, hne⟩, z, hz, rfl⟩
    · rintro (hy | ⟨w, hw, hws, z, hz, rfl⟩)
      · exact ⟨s, hs, subset_rfl, y, hy, by rw [X.le_refl]; rfl⟩
      · exact ⟨w, hw, le_of_lt hws, z, hz, rfl⟩

end
end AEC
