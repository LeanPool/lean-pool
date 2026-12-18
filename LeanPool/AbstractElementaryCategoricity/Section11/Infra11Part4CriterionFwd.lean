/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part4LowerSpan

/-!
- result: Lemma 11.4 (Replacement and extension of relative bases), arrows preserve relative
  independence
- excerpt: aec.tex 4362 "If pieces extend along an embedding, any finite independence calculation
  in a vertex over its lower span is the same calculation using the corresponding pieces in the
  larger independent set. Relative independence is therefore preserved."
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- Contracting a flat spanned by an independent set is contracting the set, on independent sets. -/
theorem Matroid.contract_closure_indep_iff {α : Type*} (M : Matroid α) {C F : Set α}
    (hC : M.Indep C) : (M.contract (M.closure C)).Indep F ↔ (M.contract C).Indep F := by
  rw [Matroid.contract_closure_eq_contract_delete, Matroid.delete_indep_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, Set.disjoint_left.2 fun r hr hrc => ?_⟩⟩
  obtain ⟨hdisj, hFC⟩ := hC.contract_indep_iff.1 h
  have hsub : C ⊆ (F ∪ C) \ {r} := fun c hc =>
    ⟨Or.inr hc, fun h' => hrc.2 ((Set.mem_singleton_iff.1 h') ▸ hc)⟩
  exact hFC.notMem_closure_sdiff_of_mem (Or.inl hr) (M.closure_subset_closure hsub hrc.1)

/-- The pieces of a witnessing partition strictly below `t`, at the vertex `t`. -/
def GeometricSystem.piecesStrictBelow {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (t : Finset (Fin n)) : Set (X.vertex t).carrier :=
  {y | ∃ u, ∃ hu : u ∈ L, ∃ hut : u ⊂ t, ∃ z, z ∈ R u hu ∧ X.le (le_of_lt hut) z = y}

/-- Two pieces meeting at a vertex have the same label. -/
theorem GeometricSystem.IsWitnessingPartition.label_eq {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X : GeometricSystem K n L}
    {R : ∀ s, s ∈ L → Set (X.vertex s).carrier} (hR : X.IsWitnessingPartition R)
    {s w t : Finset (Fin n)} (hs : s ∈ L) (hw : w ∈ L) (hst : s ⊆ t) (hwt : w ⊆ t)
    {a : (X.vertex s).carrier} {b : (X.vertex w).carrier} (ha : a ∈ R s hs) (hb : b ∈ R w hw)
    (he : X.le hst a = X.le hwt b) : s = w := by
  by_contra hne
  refine Set.disjoint_left.1 (hR.1 s hs w hw hne) ⟨a, ha, rfl⟩ ⟨b, hb, ?_⟩
  rw [← X.le_le_apply hwt (Finset.subset_univ t), ← he, X.le_le_apply hst]

/-- In a pointed system, the pieces strictly below `t` are independent at `t` and span `D_t`. -/
theorem GeometricSystem.IsPointed.strictBelow_indep {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) :
    (PX.mat hD hls0 hX t).Indep (X.piecesBelow R t) := by
  rw [PX.mat_le hD hls0 hX (Finset.subset_univ t), Matroid.indep_comap_image (X.le _).injective]
  refine Matroid.indep_of_forall_finite_subset_indep _ fun S hS hSf =>
    ((PX.indep_iff hD hls0 hX _ S).1 (hR.2.1 S hSf ?_)).2
  rintro _ hy
  obtain ⟨_, ⟨s, hs, hst, z, hz, rfl⟩, rfl⟩ := hS hy
  exact ⟨s, hs, z, hz, (X.le_le_apply _ _ _ z).symm⟩

theorem GeometricSystem.strictBelow_subset {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} (X : GeometricSystem K n L)
    (R : ∀ s, s ∈ L → Set (X.vertex s).carrier) (t : Finset (Fin n)) :
    X.piecesStrictBelow R t ⊆ X.piecesBelow R t := by
  rintro _ ⟨u, hu, hut, z, hz, rfl⟩
  exact ⟨u, hu, le_of_lt hut, z, hz, rfl⟩

theorem GeometricSystem.IsPointed.relativeSpan_eq_closure {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) :
    RelativeSpan K X t = (PX.mat hD hls0 hX t).closure (X.piecesStrictBelow R t) := by
  rw [infra_11_4_lower_span K D hD hls0 X PX hX R hR t]
  exact PX.pcl_eq hD hls0 hX t (by
    rw [← PX.mat_E hD hls0 hX t]
    exact (X.strictBelow_subset R t).trans (PX.piecesBelow_subset_E hD hls0 hX hR t))

/-- Relative independence at `t` is independence after contracting the pieces strictly below. -/
theorem GeometricSystem.IsPointed.indepOver_iff_strict {K : AbstractElementaryClass.{u}}
    [CategoricalUnbounded K] {D : MinimalData K} (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} {X : GeometricSystem K n L} (PX : X.IsPointed D)
    (hX : X.LargeVertices D) {R : ∀ s, s ∈ L → Set (X.vertex s).carrier}
    (hR : X.IsWitnessingPartition R) (t : Finset (Fin n)) (F : Set (X.vertex t).carrier) :
    X.IndepOver t F ↔ ((PX.mat hD hls0 hX t).contract (X.piecesStrictBelow R t)).Indep F := by
  rw [PX.indepOver_iff hD hls0 hX t, PX.relativeSpan_eq_closure hD hls0 hX hR t,
    Matroid.contract_closure_indep_iff _
      ((PX.strictBelow_indep hD hls0 hX hR t).subset (X.strictBelow_subset R t))]

theorem infra_11_4_criterion_fwd (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (X Y : GeometricSystem K n L) (PX : X.IsPointed D)
    (PY : Y.IsPointed D) (hX : X.LargeVertices D) (hY : Y.LargeVertices D)
    (f : PointedSystemEmb PX PY) (hf : f.IsArrow) : f.PreservesRelIndep := by
  -- aec.tex 4362: "If pieces extend along an embedding, any finite independence calculation in a
  -- vertex over its lower span is the same calculation using the corresponding pieces in the
  -- larger independent set."
  classical
  obtain ⟨R, Q, hR, hQ, hRQ⟩ := hf
  intro t F _ hF
  set Mx := PX.mat hD hls0 hX t
  set My := PY.mat hD hls0 hY t
  set g := f.onVertex t
  have hMx : Mx = My.comap g := f.mat_comap hD hls0 hX hY t
  have hcomm : ∀ {s : Finset (Fin n)} (hst : s ⊆ t) (z : (X.vertex s).carrier),
      g (X.le hst z) = Y.le hst (f.onVertex s z) := fun hst z => DFunLike.congr_fun (f.comm hst) z
  set CX := X.piecesStrictBelow R t
  set CY := Y.piecesStrictBelow Q t
  set A := g '' CX
  set Ix := g '' X.piecesBelow R t
  have hCXI : Mx.Indep CX := (PX.strictBelow_indep hD hls0 hX hR t).subset (X.strictBelow_subset
    R t)
  have hPBY : My.Indep (Y.piecesBelow Q t) := PY.strictBelow_indep hD hls0 hY hQ t
  have hAY : A ⊆ CY := by
    rintro _ ⟨_, ⟨u, hu, hut, z, hz, rfl⟩, rfl⟩
    exact ⟨u, hu, hut, f.onVertex u z, hRQ u hu ⟨z, hz, rfl⟩, (hcomm _ z).symm⟩
  have hIxY : Ix ⊆ Y.piecesBelow Q t := by
    rintro _ ⟨_, ⟨u, hu, hut, z, hz, rfl⟩, rfl⟩
    exact ⟨u, hu, hut, f.onVertex u z, hRQ u hu ⟨z, hz, rfl⟩, (hcomm _ z).symm⟩
  have hAIx : A ⊆ Ix := Set.image_mono (X.strictBelow_subset R t)
  have hIxCY : Ix ∩ CY ⊆ A := by
    rintro _ ⟨⟨_, ⟨u, hu, hut, z, hz, rfl⟩, rfl⟩, ⟨w, hw, hwt, z', hz', he⟩⟩
    rw [hcomm] at he
    have huw := hQ.label_eq hw hu (le_of_lt hwt) hut hz' (hRQ u hu ⟨z, hz, rfl⟩) he
    subst huw
    exact ⟨_, ⟨_, hu, hwt, z, hz, rfl⟩, rfl⟩
  have hCYsub : CY ⊆ Y.piecesBelow Q t := Y.strictBelow_subset Q t
  have hAI : My.Indep A := hPBY.subset (hAY.trans hCYsub)
  -- transport the relative independence of `F` to `Y` over the image pieces `A`
  have hFX := (PX.indepOver_iff_strict hD hls0 hX hR t F).1 hF
  obtain ⟨hFCX, hFCXI⟩ := hCXI.contract_indep_iff.1 hFX
  have hFA : (My.contract A).Indep (g '' F) := by
    refine hAI.contract_indep_iff.2 ⟨(Set.disjoint_image_iff g.injective).2 hFCX, ?_⟩
    rw [← Set.image_union]
    rw [hMx] at hFCXI
    exact (Matroid.indep_comap_image g.injective).1 hFCXI
  set Js := Ix \ A
  set W := CY \ A
  set N := My.contract A
  have hJsW : Disjoint Js W := Set.disjoint_left.2 fun y hy hyW =>
    hy.2 (hIxCY ⟨hy.1, hyW.1⟩)
  have hN1 : N.Indep (Js ∪ W) := by
    refine hAI.contract_indep_iff.2 ⟨?_, hPBY.subset ?_⟩
    · exact Set.disjoint_union_left.2 ⟨Set.disjoint_sdiff_left, Set.disjoint_sdiff_left⟩
    · exact Set.union_subset (Set.union_subset (Set.sdiff_subset.trans hIxY)
        (Set.sdiff_subset.trans hCYsub)) (hAY.trans hCYsub)
  have hN3 : g '' F ⊆ N.closure Js := by
    have hFP : F ⊆ Mx.closure (X.piecesBelow R t) := by
      rw [← PX.inP_eq_closure hD hls0 hX hR t]; exact hF.1
    have h1 : g '' F ⊆ My.closure Ix := by
      refine (Set.image_mono hFP).trans ?_
      rw [hMx]; exact Matroid.image_closure_comap _ _ _
    have hJA : Js ∪ A = Ix := Set.sdiff_union_of_subset hAIx
    rw [Matroid.contract_closure_eq, hJA]
    exact Set.subset_sdiff.2 ⟨h1, (Set.disjoint_image_iff g.injective).2 hFCX⟩
  obtain ⟨hN4, hFW⟩ := infra_pm_skew N hFA hN3 hN1 hJsW
  have hCYI : My.Indep CY := hPBY.subset hCYsub
  rw [PY.indepOver_iff_strict hD hls0 hY hQ t]
  obtain ⟨hdA, hFWA⟩ := hAI.contract_indep_iff.1 hN4
  have hAW : W ∪ A = CY := Set.sdiff_union_of_subset hAY
  refine hCYI.contract_indep_iff.2 ⟨?_, ?_⟩
  · rw [← hAW]
    exact Set.disjoint_union_right.2 ⟨hFW, Set.disjoint_of_subset_left Set.subset_union_left hdA⟩
  · rw [← hAW, ← Set.union_assoc]; exact hFWA

end
end AEC
