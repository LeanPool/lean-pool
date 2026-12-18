/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Lemma114Support

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), the lower span of a vertex
- excerpt: aec.tex 4358 "Fix a witnessing partition (H_s: s ∈ L) ... For active s, D_s(X) =
  cl(⋃_{u∈L, u⊊s} H_u)."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- The pieces of `R` below `t`, read at the vertex `t`. -/
def GeometricSystem.piecesBelow {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (t : Finset (Fin n)) : Set (X.vertex t).carrier :=
  {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ R s hs ∧ X.le hst z = y}

theorem GeometricSystem.le_le_apply {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) {s t w : Finset (Fin n)}
    (h1 : s ⊆ t) (h2 : t ⊆ w) (h3 : s ⊆ w) (x : (X.vertex s).carrier) :
    X.le h2 (X.le h1 x) = X.le h3 x :=
  (DFunLike.congr_fun (X.le_trans h1 h2) x).symm

/-- A piece element of a witnessing partition is independent in the top. -/
theorem GeometricSystem.IsPointed.piece_top_indep {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) {s : Finset (Fin n)} (hs : s ∈ L)
    {z : (X.vertex s).carrier} (hz : z ∈ R s hs) :
    (PX.mat hD hls0 hX Finset.univ).Indep {X.le (Finset.subset_univ s) z} :=
  ((PX.indep_iff hD hls0 hX _ _).1 (hR.2.1 _ (Set.finite_singleton _)
    (by rintro _ rfl; exact ⟨s, hs, z, hz, rfl⟩))).2

theorem GeometricSystem.IsPointed.piece_le_mem_E {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) {s t : Finset (Fin n)} (hs : s ∈ L) (hst : s ⊆ t)
    {z : (X.vertex s).carrier} (hz : z ∈ R s hs) :
    X.le hst z ∈ (PX.mat hD hls0 hX t).E := by
  rw [PX.mat_le hD hls0 hX (Finset.subset_univ t)]
  change X.le _ (X.le hst z) ∈ (PX.mat hD hls0 hX Finset.univ).E
  rw [X.le_le_apply hst (Finset.subset_univ t) (Finset.subset_univ s)]
  exact (PX.piece_top_indep hD hls0 hX hR hs hz).subset_ground rfl

theorem GeometricSystem.IsPointed.piecesBelow_subset_E {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) :
    X.piecesBelow R t ⊆ (PX.mat hD hls0 hX t).E := by
  rintro _ ⟨s, hs, hst, z, hz, rfl⟩
  exact PX.piece_le_mem_E hD hls0 hX hR hs hst hz

/-- Equation (12) in matroid form. -/
theorem GeometricSystem.IsPointed.inP_eq_closure {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) :
    X.inP t = (PX.mat hD hls0 hX t).closure (X.piecesBelow R t) := by
  rw [hR.2.2 t]
  refine PX.pcl_eq hD hls0 hX t ?_
  rw [← PX.mat_E hD hls0 hX t]
  exact PX.piecesBelow_subset_E hD hls0 hX hR t

theorem infra_11_4_lower_span (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L) (PX : X.IsPointed D)
    (hX : X.LargeVertices D) (R : ∀ s, s ∈ L → Set (X.vertex s).carrier)
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) :
    RelativeSpan K X t = PointClosureOf (X.indep t)
      {y | ∃ u, ∃ hu : u ∈ L, ∃ hut : u ⊂ t, ∃ z, z ∈ R u hu ∧ X.le (le_of_lt hut) z = y} := by
  set M := PX.mat hD hls0 hX t
  have hE := PX.mat_E hD hls0 hX t
  set Gen : Set (X.vertex t).carrier :=
    {y | ∃ r, ∃ hrt : r ⊂ t, ∃ z, z ∈ X.inP r ∧ X.le (le_of_lt hrt) z = y} with hGen
  set Low : Set (X.vertex t).carrier :=
    {y | ∃ u, ∃ hu : u ∈ L, ∃ hut : u ⊂ t, ∃ z, z ∈ R u hu ∧ X.le (le_of_lt hut) z = y}
  have hGenE : Gen ⊆ M.E := by
    rintro _ ⟨r, hrt, z, hz, rfl⟩
    rw [← PX.mat_E hD hls0 hX r, PX.mat_le hD hls0 hX (le_of_lt hrt)] at hz
    exact hz
  have hLowGen : Low ⊆ Gen := by
    rintro _ ⟨w, hw, hwt, z, hz, rfl⟩
    refine ⟨w, hwt, z, ?_, rfl⟩
    rw [PX.inP_eq_closure hD hls0 hX hR w]
    refine (PX.mat hD hls0 hX w).subset_closure _ (PX.piecesBelow_subset_E hD hls0 hX hR w)
      ⟨w, hw, subset_rfl, z, hz, ?_⟩
    rw [X.le_refl]; rfl
  have hGenLow : Gen ⊆ M.closure Low := by
    rintro _ ⟨r, hrt, z, hz, rfl⟩
    rw [PX.inP_eq_closure hD hls0 hX hR r, PX.mat_le hD hls0 hX (le_of_lt hrt)] at hz
    refine M.closure_subset_closure ?_
      (Matroid.image_closure_comap M (X.le (le_of_lt hrt)) _ ⟨z, hz, rfl⟩)
    rintro _ ⟨y, ⟨w, hw, hwr, z', hz', rfl⟩, rfl⟩
    exact ⟨w, hw, Finset.ssubset_of_subset_of_ssubset hwr hrt, z', hz',
      (X.le_le_apply hwr (le_of_lt hrt) _ z').symm⟩
  have h1 : RelativeSpan K X t = M.closure Gen :=
    PX.pcl_eq hD hls0 hX t (by rw [← hE]; exact hGenE)
  rw [h1, PX.pcl_eq hD hls0 hX t (by rw [← hE]; exact hLowGen.trans hGenE)]
  exact subset_antisymm (M.closure_subset_closure_of_subset_closure hGenLow)
    (M.closure_subset_closure hLowGen)

end
end AEC
