/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part10TbStage
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4LowerSpan
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4CriterionFwd

/-!
- result: Claim 11.10, internal lemma
- source: source/openai-tex/build/sections/11-geometric-systems.tex:627
- step: exchange of chosen basis pieces: the image of any witnessing partition of X, with the
  complementary pieces of Y over X, is a witnessing partition of Y.
- excerpt: aec.tex 4494 "Extend chosen basis pieces at every step."; aec.tex 4356 (Lemma 11.4)
  "Replacing H_s by any basis of the same flat over its lower span" (4360).
- note: stub (Dec 14), REPAIR OF STUB DECOMPOSITION: split of `infra_11_10_tb_build` into its
  smallest steps; no hypothesis beyond `infra_11_10_tb_build`'s own. This is what lets the marked
  tuples of a transported witness stay fresh over the node: the return isomorphism need not carry
  the named pieces of V onto those of X, only onto another witnessing partition of X.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Exchange of chosen basis pieces (aec.tex 4494, Lemma 11.4): for a pointed arrow `g : X → Y`
with complementary pieces `extra` and any witnessing partition `R` of `X`, the pieces
`g(R_s) ∪ extra_s` form a witnessing partition of `Y`, and `g(R_s)` misses `extra_s`. -/
theorem infra_11_10_tb_exchange (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (g : GeometricArrow K X Y) (hg : g.IsPointed PX PY)
    (extra : ∀ s, s ∈ L → Set (Y.vertex s).carrier) (hpe : IsPieceExtension g extra)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (hR : X.IsWitnessingPartition R) :
    Y.IsWitnessingPartition (fun s hs => g.onVertex s '' R s hs ∪ extra s hs) ∧
      ∀ s (hs : s ∈ L), Disjoint (g.onVertex s '' R s hs) (extra s hs) := by
  -- Closure algebra in the point matroids (aec.tex 4360 "Replacing H_s by any basis of the
  -- same flat over its lower span"): the images of two witnessing partitions of X span the same
  -- flat at every vertex of Y, so contracting either one leaves the complementary pieces
  -- independent.
  classical
  have hcX : X.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PX.copy t).injective
  have hcY : Y.LargeVertices D := fun t => by
    rw [← D.card_eq]; exact Cardinal.mk_le_of_injective (PY.copy t).injective
  let gEmb : PointedSystemEmb PX PY :=
    { onVertex := g.onVertex, onVertex_strong := g.onVertex_strong, comm := g.comm,
      pointed := hg }
  have hcomap : ∀ t, PX.mat hD hls0 hcX t = (PY.mat hD hls0 hcY t).comap (g.onVertex t) :=
    fun t => gEmb.mat_comap hD hls0 hcX hcY t
  have hca : ∀ {s t : Finset (Fin n)} (h : s ⊆ t) (x : (X.vertex s).carrier),
      g.onVertex t (X.le h x) = Y.le h (g.onVertex s x) := fun h x =>
    DFunLike.congr_fun (g.comm h) x
  have hpY : (fun s hs => g.onVertex s '' X.piece s hs ∪ extra s hs) = Y.piece := by
    funext s hs; exact (hpe s hs).2
  have hYw : Y.IsWitnessingPartition (fun s hs => g.onVertex s '' X.piece s hs ∪ extra s hs) := by
    rw [hpY]; exact PY.piece_witnessing
  have hpbImg : ∀ (R' : ∀ s, s ∈ L → Set (X.vertex s).carrier) t,
      Y.piecesBelow (fun s hs => g.onVertex s '' R' s hs) t =
        g.onVertex t '' X.piecesBelow R' t := by
    intro R' t
    ext y
    constructor
    · rintro ⟨s, hs, hst, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨X.le hst z, ⟨s, hs, hst, z, hz, rfl⟩, hca hst z⟩
    · rintro ⟨_, ⟨s, hs, hst, z, hz, rfl⟩, rfl⟩
      exact ⟨s, hs, hst, g.onVertex s z, ⟨z, hz, rfl⟩, (hca hst z).symm⟩
  have hpbUnion : ∀ (A B : ∀ s, s ∈ L → Set (Y.vertex s).carrier) t,
      Y.piecesBelow (fun s hs => A s hs ∪ B s hs) t =
        Y.piecesBelow A t ∪ Y.piecesBelow B t := by
    intro A B t
    ext y
    constructor
    · rintro ⟨s, hs, hst, z, hz | hz, rfl⟩
      · exact Or.inl ⟨s, hs, hst, z, hz, rfl⟩
      · exact Or.inr ⟨s, hs, hst, z, hz, rfl⟩
    · rintro (⟨s, hs, hst, z, hz, rfl⟩ | ⟨s, hs, hst, z, hz, rfl⟩)
      · exact ⟨s, hs, hst, z, Or.inl hz, rfl⟩
      · exact ⟨s, hs, hst, z, Or.inr hz, rfl⟩
  have hclX : ∀ {R1 R2 : ∀ s, s ∈ L → Set (X.vertex s).carrier}, X.IsWitnessingPartition R1 →
      X.IsWitnessingPartition R2 → ∀ t,
      (PY.mat hD hls0 hcY t).closure (g.onVertex t '' X.piecesBelow R1 t) ⊆
        (PY.mat hD hls0 hcY t).closure (g.onVertex t '' X.piecesBelow R2 t) := by
    intro R1 R2 h1 h2 t
    apply Matroid.closure_subset_closure_of_subset_closure
    rintro _ ⟨a, ha, rfl⟩
    have h1' : a ∈ (PX.mat hD hls0 hcX t).closure (X.piecesBelow R2 t) := by
      rw [← PX.inP_eq_closure hD hls0 hcX h2 t, PX.inP_eq_closure hD hls0 hcX h1 t]
      exact Matroid.subset_closure _ _ (PX.piecesBelow_subset_E hD hls0 hcX h1 t) ha
    rw [hcomap t, Matroid.comap_closure_eq] at h1'
    exact h1'
  have hcl : ∀ t, (PY.mat hD hls0 hcY t).closure (g.onVertex t '' X.piecesBelow R t) =
      (PY.mat hD hls0 hcY t).closure (g.onVertex t '' X.piecesBelow X.piece t) := fun t =>
    (hclX hR PX.piece_witnessing t).antisymm (hclX PX.piece_witnessing hR t)
  have hgE : ∀ {R1 : ∀ s, s ∈ L → Set (X.vertex s).carrier}, X.IsWitnessingPartition R1 → ∀ t,
      g.onVertex t '' X.piecesBelow R1 t ⊆ (PY.mat hD hls0 hcY t).E := by
    intro R1 h1 t
    rintro _ ⟨a, ha, rfl⟩
    have := PX.piecesBelow_subset_E hD hls0 hcX h1 t ha
    rw [hcomap t, Matroid.comap_ground_eq] at this
    exact this
  have hEE : ∀ t, Y.piecesBelow extra t ⊆ (PY.mat hD hls0 hcY t).E := fun t =>
    (Set.subset_union_right.trans
      (hpbUnion (fun s hs => g.onVertex s '' X.piece s hs) extra t).symm.subset).trans
      (PY.piecesBelow_subset_E hD hls0 hcY hYw t)
  have hspanN : ∀ t, Y.inP t = (PY.mat hD hls0 hcY t).closure
      (Y.piecesBelow (fun s hs => g.onVertex s '' R s hs ∪ extra s hs) t) := by
    intro t
    rw [PY.inP_eq_closure hD hls0 hcY hYw t,
      hpbUnion (fun s hs => g.onVertex s '' X.piece s hs) extra t,
      hpbUnion (fun s hs => g.onVertex s '' R s hs) extra t, hpbImg X.piece t, hpbImg R t]
    conv_lhs => rw [← Matroid.closure_union_closure_left_eq, ← hcl t]
    exact Matroid.closure_union_closure_left_eq _ _ _
  have hIX : ∀ {R1 : ∀ s, s ∈ L → Set (X.vertex s).carrier}, X.IsWitnessingPartition R1 →
      (PY.mat hD hls0 hcY Finset.univ).Indep
        (g.onVertex Finset.univ '' X.piecesBelow R1 Finset.univ) := by
    intro R1 h1
    have hI : (PX.mat hD hls0 hcX Finset.univ).Indep (X.piecesBelow R1 Finset.univ) :=
      Matroid.indep_of_forall_finite_subset_indep _ fun S hS hSf =>
        ((PX.indep_iff hD hls0 hcX _ S).1 (h1.2.1 S hSf (fun y hy => by
          obtain ⟨s, hs, hst, z, hz, rfl⟩ := hS hy
          exact ⟨s, hs, z, hz, rfl⟩))).2
    rw [hcomap, Matroid.comap_indep_iff] at hI
    exact hI.1
  have hIY : (PY.mat hD hls0 hcY Finset.univ).Indep (Y.piecesBelow Y.piece Finset.univ) :=
    Matroid.indep_of_forall_finite_subset_indep _ fun S hS hSf =>
      ((PY.indep_iff hD hls0 hcY _ S).1 (PY.piece_witnessing.2.1 S hSf (fun y hy => by
        obtain ⟨s, hs, hst, z, hz, rfl⟩ := hS hy
        exact ⟨s, hs, z, hz, rfl⟩))).2
  have hdisj1 : Disjoint (Y.piecesBelow extra Finset.univ)
      (g.onVertex Finset.univ '' X.piecesBelow X.piece Finset.univ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, hsu, e, he, rfl⟩ ⟨_, ⟨w, hw, hwu, p, hp, rfl⟩, hEq⟩
    rw [hca] at hEq
    have hgp : g.onVertex w p ∈ Y.piece w hw := by
      rw [← (hpe w hw).2]; exact Or.inl ⟨p, hp, rfl⟩
    have hePc : e ∈ Y.piece s hs := by
      rw [← (hpe s hs).2]; exact Or.inr he
    obtain rfl := PY.piece_witnessing.label_eq hw hs hwu hsu hgp hePc hEq
    have hge : g.onVertex w p = e := (Y.le hwu).injective hEq
    exact Set.disjoint_left.1 (hpe w hw).1 ⟨p, hp, rfl⟩ (by rw [hge]; exact he)
  have hEI1 : (PY.mat hD hls0 hcY Finset.univ).Indep (Y.piecesBelow extra Finset.univ ∪
      g.onVertex Finset.univ '' X.piecesBelow X.piece Finset.univ) := by
    refine hIY.subset ?_
    rw [← hpY, hpbUnion (fun s hs => g.onVertex s '' X.piece s hs) extra Finset.univ,
      hpbImg X.piece Finset.univ]
    exact (Set.union_comm _ _).subset
  have hE2 : Disjoint (Y.piecesBelow extra Finset.univ)
      (g.onVertex Finset.univ '' X.piecesBelow R Finset.univ) ∧
      (PY.mat hD hls0 hcY Finset.univ).Indep (Y.piecesBelow extra Finset.univ ∪
        g.onVertex Finset.univ '' X.piecesBelow R Finset.univ) := by
    have h1 := ((hIX PX.piece_witnessing).contract_indep_iff).2 ⟨hdisj1, hEI1⟩
    have hdl := h1.disjoint_loops
    rw [Matroid.contract_loops_eq] at hdl
    have h2 : ((PY.mat hD hls0 hcY Finset.univ).contract ((PY.mat hD hls0 hcY Finset.univ).closure
        (g.onVertex Finset.univ '' X.piecesBelow X.piece Finset.univ))).Indep
        (Y.piecesBelow extra Finset.univ) := by
      rw [Matroid.contract_closure_eq_contract_delete, Matroid.delete_indep_iff]
      exact ⟨h1, hdl⟩
    rw [← hcl Finset.univ, Matroid.contract_closure_eq_contract_delete,
      Matroid.delete_indep_iff] at h2
    exact ((hIX hR).contract_indep_iff).1 h2.1
  refine ⟨⟨?_, ?_, fun t => ?_⟩, ?_⟩
  · intro s hs t ht hst
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rcases ha with ⟨r, hr, rfl⟩ | ha <;> rcases hb with ⟨r', hr', rfl⟩ | hb
    · rw [← hca, ← hca] at hab
      exact Set.disjoint_left.1 (hR.1 s hs t ht hst) ⟨r, hr, rfl⟩
        ⟨r', hr', (g.onVertex _).injective hab⟩
    · exact Set.disjoint_left.1 hE2.1 ⟨t, ht, Finset.subset_univ t, b, hb, rfl⟩
        ⟨X.le (Finset.subset_univ s) r, ⟨s, hs, Finset.subset_univ s, r, hr, rfl⟩,
          by rw [hca, hab]⟩
    · exact Set.disjoint_left.1 hE2.1 ⟨s, hs, Finset.subset_univ s, a, ha, rfl⟩
        ⟨X.le (Finset.subset_univ t) r', ⟨t, ht, Finset.subset_univ t, r', hr', rfl⟩,
          by rw [hca, hab]⟩
    · have ha' : a ∈ Y.piece s hs := by rw [← (hpe s hs).2]; exact Or.inr ha
      have hb' : b ∈ Y.piece t ht := by rw [← (hpe t ht).2]; exact Or.inr hb
      exact Set.disjoint_left.1 (PY.piece_disjoint s hs t ht hst) ⟨a, ha', rfl⟩ ⟨b, hb', hab⟩
  · intro F hF hsub
    refine (PY.indep_iff hD hls0 hcY _ F).2 ⟨hF, hE2.2.subset ?_⟩
    intro y hy
    obtain ⟨s, hs, z, hz, rfl⟩ := hsub hy
    rcases hz with ⟨r, hr, rfl⟩ | hz
    · exact Or.inr ⟨X.le (Finset.subset_univ s) r, ⟨s, hs, Finset.subset_univ s, r, hr, rfl⟩,
        hca _ _⟩
    · exact Or.inl ⟨s, hs, Finset.subset_univ s, z, hz, rfl⟩
  · have hsubE : Y.piecesBelow (fun s hs => g.onVertex s '' R s hs ∪ extra s hs) t ⊆
        (PY.mat hD hls0 hcY t).E := by
      rw [hpbUnion (fun s hs => g.onVertex s '' R s hs) extra t, hpbImg R t]
      exact Set.union_subset (hgE hR t) (hEE t)
    have hsubP : Y.piecesBelow (fun s hs => g.onVertex s '' R s hs ∪ extra s hs) t ⊆
        Y.inP t := by
      rw [hspanN t]; exact Matroid.subset_closure _ _ hsubE
    exact (hspanN t).trans (PY.pcl_eq hD hls0 hcY t hsubP).symm
  · intro s hs
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ he
    exact Set.disjoint_left.1 hE2.1 ⟨s, hs, Finset.subset_univ s, _, he, rfl⟩
      ⟨X.le (Finset.subset_univ s) r, ⟨s, hs, Finset.subset_univ s, r, hr, rfl⟩, hca _ _⟩

end
end AEC
