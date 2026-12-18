/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114

/-!
# Lemma 11.4: the vertex pregeometries as matroids

The pregeometry of Theorem 10.5 at each vertex of a pointed system, as the finitary matroid
`pointMatroid` (AEC/Section10/PointMatroid.lean), and its transport along strong embeddings over
M₀ (aec.tex 4012 "Strong embeddings over M₀ preserve and reflect both membership in P and finite
independence"): the matroid of the source is the comap of the matroid of the target. This is the
convention of aec.tex 4340 "All closures and independence assertions are computed in a common
containing pointed model. Theorem 10.5 makes this convention independent of the chosen common
strong extension."
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

/-- **Transport of the point matroid** (aec.tex 4012): along a strong embedding over `M₀`, the
point matroid of the source is the comap of the point matroid of the target. -/
theorem pointMatroid_comap (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    (M M' : Model K.τ) (incl : Language.Embedding K.τ D.M0.carrier M.carrier)
    (incl' : Language.Embedding K.τ D.M0.carrier M'.carrier)
    (f : Language.Embedding K.τ M.carrier M'.carrier)
    (hM : K.Mem M) (hM' : K.Mem M') (hs : K.Strong incl) (hs' : K.Strong incl')
    (hf : K.Strong f) (hcomp : f.comp incl = incl')
    (hc : D.lam0 ≤ Model.card M) (hc' : D.lam0 ≤ Model.card M') :
    pointMatroid K D hD M incl hM hs hc hls0 =
      (pointMatroid K D hD M' incl' hM' hs' hc' hls0).comap f := by
  have hmap := fun S => pointIndep_map_iff K D hD M M' incl incl' f hM hM' hs hf hcomp hc hls0 S
  have hpt : ∀ x, InPointSet D M incl x ↔ InPointSet D M' incl' (f x) := by
    intro x
    rw [← pointIndep_singleton_iff D hD M incl hM, ← pointIndep_singleton_iff D hD M' incl' hM',
      hmap, Set.image_singleton]
  refine Matroid.ext_indep ?_ ?_
  · ext x
    simp only [pointMatroid_E, Matroid.comap_ground_eq, Set.mem_preimage, Set.mem_ofPred_eq]
    exact hpt x
  · intro I _
    rw [Matroid.comap_indep_iff, pointMatroid_indep_iff, pointMatroid_indep_iff]
    constructor
    · rintro ⟨hIP, hIfin⟩
      refine ⟨⟨?_, fun J hJ hJfin => ?_⟩, f.injective.injOn⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact (hpt x).1 (hIP hx)
      · have hJ' : J = f '' (f ⁻¹' J ∩ I) := by
          ext y
          constructor
          · intro hy
            obtain ⟨x, hx, rfl⟩ := hJ hy
            exact ⟨x, ⟨hy, hx⟩, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact hx.1
        have hfin : (f ⁻¹' J ∩ I).Finite :=
          (hJfin.preimage f.injective.injOn).subset Set.inter_subset_left
        rw [hJ']
        exact (hmap _).1 (hIfin _ Set.inter_subset_right hfin)
    · rintro ⟨⟨hIP, hIfin⟩, -⟩
      refine ⟨fun x hx => (hpt x).2 (hIP ⟨x, hx, rfl⟩), fun J hJ hJfin => ?_⟩
      exact (hmap J).2 (hIfin _ (Set.image_mono hJ) (hJfin.image f))

variable {K : AbstractElementaryClass.{u}} [CategoricalUnbounded K] {D : MinimalData K}
  {n : ℕ} {L : Set (Finset (Fin n))}

/-- The point matroid of the vertex `t` of a pointed system with large vertices. -/
noncomputable def GeometricSystem.IsPointed.mat (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hX : X.LargeVertices D)
    (t : Finset (Fin n)) : Matroid (X.vertex t).carrier :=
  pointMatroid K D hD (X.vertex t) (PX.copy t) (X.inK t) (PX.copy_strong t) (hX t) hls0

instance GeometricSystem.IsPointed.mat_finitary (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hX : X.LargeVertices D)
    (t : Finset (Fin n)) : (PX.mat hD hls0 hX t).Finitary :=
  pointMatroid_finitary K D hD _ _ _ _ _ hls0

theorem GeometricSystem.IsPointed.mat_E (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hX : X.LargeVertices D)
    (t : Finset (Fin n)) : (PX.mat hD hls0 hX t).E = X.inP t := by
  rw [PX.inP_eq]; rfl

/-- Finite independence at a vertex is matroid independence of a finite set. -/
theorem GeometricSystem.IsPointed.indep_iff (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hX : X.LargeVertices D)
    (t : Finset (Fin n)) (S : Set (X.vertex t).carrier) :
    X.indep t S ↔ S.Finite ∧ (PX.mat hD hls0 hX t).Indep S := by
  rw [PX.indep_eq]
  change _ ↔ S.Finite ∧ PointIndepSet D _ _ S
  constructor
  · intro h
    refine ⟨pointIndep_finite h, fun x hx => ?_, fun J hJ _ => ?_⟩
    · exact (pointIndep_singleton_iff D hD _ _ (X.inK t) x).1
        (infra_10_5_indep_subset K D hD _ _ (X.inK t) (PX.copy_strong t) (hX t) hls0
          (Set.singleton_subset_iff.2 hx) h)
    · exact infra_10_5_indep_subset K D hD _ _ (X.inK t) (PX.copy_strong t) (hX t) hls0 hJ h
  · rintro ⟨hfin, -, h⟩
    exact h S subset_rfl hfin

/-- Point closure at a vertex is the matroid closure. -/
theorem GeometricSystem.IsPointed.pcl_eq (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hX : X.LargeVertices D)
    (t : Finset (Fin n)) {S : Set (X.vertex t).carrier} (hS : S ⊆ X.inP t) :
    PointClosureOf (X.indep t) S = (PX.mat hD hls0 hX t).closure S := by
  have he : X.indep t = pointIndep D (X.vertex t) (PX.copy t) :=
    funext fun S => propext (PX.indep_eq t S)
  rw [he, pointClosureOf_pointIndep D hD _ _ (X.inK t), GeometricSystem.IsPointed.mat,
    infra_pm_closure K D hD _ _ (X.inK t) (PX.copy_strong t) (hX t) hls0
      (by rw [← PX.inP_eq]; exact hS)]

/-- Along an inclusion of vertices, the matroid of the smaller vertex is the comap. -/
theorem GeometricSystem.IsPointed.mat_le (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hX : X.LargeVertices D)
    {s t : Finset (Fin n)} (h : s ⊆ t) :
    PX.mat hD hls0 hX s = (PX.mat hD hls0 hX t).comap (X.le h) :=
  pointMatroid_comap K D hD hls0 _ _ _ _ _ (X.inK s) (X.inK t) (PX.copy_strong s)
    (PX.copy_strong t) (X.le_strong h) (PX.copy_comm h) (hX s) (hX t)

/-- Along a componentwise embedding, the matroid of the source vertex is the comap. -/
theorem PointedSystemEmb.mat_comap (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {X Y : GeometricSystem K n L} {PX : X.IsPointed D} {PY : Y.IsPointed D}
    (hX : X.LargeVertices D) (hY : Y.LargeVertices D) (f : PointedSystemEmb PX PY)
    (t : Finset (Fin n)) :
    PX.mat hD hls0 hX t = (PY.mat hD hls0 hY t).comap (f.onVertex t) :=
  pointMatroid_comap K D hD hls0 _ _ _ _ _ (X.inK t) (Y.inK t) (PX.copy_strong t)
    (PY.copy_strong t) (f.onVertex_strong t) (f.pointed t) (hX t) (hY t)

/-- Images of closures along a comap lie in the closure of the image. -/
theorem Matroid.image_closure_comap {α β : Type*} (M : Matroid β) (f : α → β) (S : Set α) :
    f '' (M.comap f).closure S ⊆ M.closure (f '' S) := by
  rw [Matroid.comap_closure_eq]
  exact Set.image_preimage_subset _ _

theorem Matroid.indep_comap_image {α β : Type*} {M : Matroid β} {f : α → β}
    (hf : Function.Injective f) {S : Set α} : (M.comap f).Indep S ↔ M.Indep (f '' S) := by
  rw [Matroid.comap_indep_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, hf.injOn⟩⟩


theorem GeometricSystem.IsPointed.relativeSpan_subset_E (hD : D.ProductAxioms)
    (hls0 : ls K ≤ D.lam0) {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (t : Finset (Fin n)) :
    RelativeSpan K X t ⊆ (PX.mat hD hls0 hX t).E := by
  intro x hx
  have h1 := ((PX.indep_iff hD hls0 hX t {x}).1 hx.1).2
  exact h1.subset_ground rfl

/-- **Relative independence is independence in the contraction by the relative span.** -/
theorem GeometricSystem.IsPointed.indepOver_iff (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {X : GeometricSystem K n L} (PX : X.IsPointed D) (hX : X.LargeVertices D)
    (t : Finset (Fin n)) (F : Set (X.vertex t).carrier) :
    X.IndepOver t F ↔ ((PX.mat hD hls0 hX t).contract (RelativeSpan K X t)).Indep F := by
  set M := PX.mat hD hls0 hX t
  have hDE := PX.relativeSpan_subset_E hD hls0 hX t
  have hI := PX.indep_iff hD hls0 hX t
  constructor
  · rintro ⟨hFP, hdisj, hfin⟩
    obtain ⟨I, hIb⟩ := M.exists_isBasis (RelativeSpan K X t) hDE
    rw [hIb.contract_indep_iff]
    refine ⟨Matroid.indep_of_forall_finite_subset_indep _ fun S hS hSfin => ?_, hdisj.symm⟩
    have hJ : X.indep t (S ∩ I) :=
      (hI _).2 ⟨hSfin.subset Set.inter_subset_left, hIb.indep.subset Set.inter_subset_right⟩
    have h := hfin (S ∩ F) Set.inter_subset_right (hSfin.subset Set.inter_subset_left) (S ∩ I)
      (Set.inter_subset_right.trans hIb.subset) (hSfin.subset Set.inter_subset_left) hJ
    refine ((hI _).1 h).2.subset fun x hx => ?_
    rcases hS hx with h' | h'
    · exact Or.inl ⟨hx, h'⟩
    · exact Or.inr ⟨hx, h'⟩
  · intro h
    refine ⟨?_, ?_, fun G hG hGfin J hJ hJfin hJi => ?_⟩
    · rw [← PX.mat_E hD hls0 hX t]
      exact h.of_contract.subset_ground
    · have := h.subset_ground
      rw [Matroid.contract_ground] at this
      exact Set.disjoint_of_subset_left this Set.disjoint_sdiff_left
    · have hJM : M.Indep J := ((hI J).1 hJi).2
      have hG : (M.contract (RelativeSpan K X t)).Indep G := h.subset hG
      have heq : (M.contract J).contract (RelativeSpan K X t \ J) =
        M.contract (RelativeSpan K X t) := by
        rw [Matroid.contract_contract, Set.union_sdiff_cancel hJ]
      rw [← heq] at hG
      have := (hJM.contract_indep_iff).1 hG.of_contract
      exact (hI _).2 ⟨hGfin.union hJfin, this.2⟩

end
end AEC
