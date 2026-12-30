/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.TensorAtlasSymbol
public import LeanPool.AtiyahSinger.Geometry.AtlasFrameTransition

public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Tensor symbols on a smooth manifold

Public module ID: M1032.

The same tensor symbol preserves smoothness when the base atlas is smoothly
compatible. This hypothesis is needed to express the twisting bundle's frame
transitions in every chart quantified over by the symbol predicate. Weak chart
assumptions alone do not provide this transition regularity in every chart;
the smooth manifold hypothesis supplies it for the same tensor symbol.

Source: tensor products in smooth bundle frames, Spin Geometry II.5 and III.13.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open Bundle
open scoped Manifold ContDiff TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
  {E F W : M → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
  [TopologicalSpace (TotalSpace Unit W)]

attribute [local instance] ComplexBundle.tensorTopology

/-- The Euclidean tensor coordinates in product-basis order. -/
def tensorSymbolModel (r s : ℕ) :
    (EuclideanSpace ℂ (Fin r) ⊗[ℂ] EuclideanSpace ℂ (Fin s)) ≃L[ℂ]
      EuclideanSpace ℂ (Fin (r * s)) :=
  (((EuclideanSpace.basisFun (Fin r) ℂ).tensorProduct
    (EuclideanSpace.basisFun (Fin s) ℂ)).reindex finProdFinEquiv).repr.toContinuousLinearEquiv

private theorem tensorSymbolModel_tmul (r s : ℕ) (u : EuclideanSpace ℂ (Fin r))
    (v : EuclideanSpace ℂ (Fin s)) (a : Fin (r * s)) :
    tensorSymbolModel r s (u ⊗ₜ[ℂ] v) a =
      u (finProdFinEquiv.symm a).1 * v (finProdFinEquiv.symm a).2 := by
  change (((EuclideanSpace.basisFun (Fin r) ℂ).tensorProduct
    (EuclideanSpace.basisFun (Fin s) ℂ)).reindex finProdFinEquiv).repr (u ⊗ₜ[ℂ] v) a = _
  rw [OrthonormalBasis.repr_reindex, OrthonormalBasis.tensorProduct_repr_tmul_apply']
  simp only [EuclideanSpace.basisFun_repr]
  exact mul_comm _ _

private def tensorSymbolCoord {G : M → Type*} [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
    [TopologicalSpace (TotalSpace Unit G)] (D : SmoothComplexBundleAtlas (n := n) G)
    (i : D.Index) (x : M) (hx : x ∈ (D.chart i).baseSet) :
    G x ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (D.rank i)) :=
  (D.frameLinearEquiv i x hx).trans (EuclideanSpace.equiv _ ℂ).symm.toLinearEquiv

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] in
private theorem tensorSymbolFrame_tmul {G : M → Type*}
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℂ (G x)]
    [TopologicalSpace (TotalSpace Unit G)] (D : SmoothComplexBundleAtlas (n := n) G)
    (C : SmoothComplexBundleAtlas (n := n) W)
    (i : D.Index) (j : C.Index) (x : M)
    (hx : x ∈ ((tensorSmoothAtlas D C).chart (i, j)).baseSet)
    (hD : x ∈ (D.chart i).baseSet) (hC : x ∈ (C.chart j).baseSet)
    (u : G x) (w : W x) :
    tensorSymbolCoord (tensorSmoothAtlas D C) (i, j) x hx (u ⊗ₜ[ℂ] w) =
      tensorSymbolModel (D.rank i) (C.rank j)
        (tensorSymbolCoord D i x hD u ⊗ₜ[ℂ] tensorSymbolCoord C j x hC w) := by
  apply (EuclideanSpace.equiv _ ℂ).injective
  funext a
  change ((tensorSmoothAtlas D C).chart (i, j) ⟨x, u ⊗ₜ[ℂ] w⟩).2 a =
    tensorSymbolModel (D.rank i) (C.rank j)
      (tensorSymbolCoord D i x hD u ⊗ₜ[ℂ] tensorSymbolCoord C j x hC w) a
  have hmodel := tensorSymbolModel_tmul (D.rank i) (C.rank j)
    (tensorSymbolCoord D i x hD u) (tensorSymbolCoord C j x hC w)
    (show Fin (D.rank i * C.rank j) from a)
  refine Eq.trans ?_ hmodel.symm
  change ((tensorSmoothAtlas D C).chart (i, j) ⟨x, u ⊗ₜ[ℂ] w⟩).2 a =
    (D.chart i ⟨x, u⟩).2 (finProdFinEquiv.symm a).1 *
      (C.chart j ⟨x, w⟩).2 (finProdFinEquiv.symm a).2
  have hspec := (ComplexBundle.exists_tensor_trivialization
    (D.chart i) (C.chart j) (D.linear i) (C.linear j)).choose_spec
  let k : Fin (D.rank i * C.rank j) := a
  have h := hspec.2.2 x ⟨hD, hC⟩ u w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hk : finProdFinEquiv ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2) = k :=
    finProdFinEquiv.apply_symm_apply k
  erw [hk] at h
  exact h

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M] in
/-- The tensor atlas uses the original symbol and the actual coefficient-frame transition. -/
theorem tensorAtlasSymbolInChart_eq
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (C : SmoothComplexBundleAtlas (n := n) W)
    (c : AtlasSymbolFunction (n := n) E F)
    (d : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (i : A.Index × C.Index) (j : B.Index × C.Index)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (hz : z.1 ∈ atlasSymbolChartDomain (tensorSmoothAtlas A C) (tensorSmoothAtlas B C) d i j) :
    atlasGlobalSymbolInChart (tensorSmoothAtlas A C) (tensorSmoothAtlas B C)
        (tensorAtlasSymbol c) d i j z.1 z.2 =
      (tensorSymbolModel (B.rank j.1) (C.rank j.2)).toContinuousLinearMap.comp
        ((TensorProduct.mapL (atlasGlobalSymbolInChart A B c d i.1 j.1 z.1 z.2)
          (C.coordChangeL i.2 j.2 (d.symm z.1))).comp
            (tensorSymbolModel (A.rank i.1) (C.rank i.2)).symm.toContinuousLinearMap) := by
  let AT := tensorSmoothAtlas A C
  let BT := tensorSmoothAtlas B C
  have hAT : d.symm z.1 ∈ (AT.chart i).baseSet := hz.1.2
  have hBT : d.symm z.1 ∈ (BT.chart j).baseSet := hz.2
  have hA' : d.symm z.1 ∈ (A.chart i.1).baseSet ∩ (C.chart i.2).baseSet :=
    (ComplexBundle.exists_tensor_trivialization (A.chart i.1) (C.chart i.2)
      (A.linear i.1) (C.linear i.2)).choose_spec.1 ▸ hAT
  have hB' : d.symm z.1 ∈ (B.chart j.1).baseSet ∩ (C.chart j.2).baseSet :=
    (ComplexBundle.exists_tensor_trivialization (B.chart j.1) (C.chart j.2)
      (B.linear j.1) (C.linear j.2)).choose_spec.1 ▸ hBT
  obtain ⟨hA, hCi⟩ := hA'
  obtain ⟨hB, hCj⟩ := hB'
  -- Both coordinate maps agree on pure tensors in the original fibers.
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨t, rfl⟩ := (tensorSymbolCoord AT i (d.symm z.1) hAT).surjective v
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
    let L := atlasGlobalSymbolInChart AT BT (tensorAtlasSymbol c) d i j z.1 z.2
    let R := (tensorSymbolModel (B.rank j.1) (C.rank j.2)).toContinuousLinearMap.comp
      ((TensorProduct.mapL (atlasGlobalSymbolInChart A B c d i.1 j.1 z.1 z.2)
        (C.coordChangeL i.2 j.2 (d.symm z.1))).comp
          (tensorSymbolModel (A.rank i.1) (C.rank i.2)).symm.toContinuousLinearMap)
    let e := tensorSymbolCoord AT i (d.symm z.1) hAT
    change L (e (t + t')) = R (e (t + t'))
    change L (e t) = R (e t) at ht
    change L (e t') = R (e t') at ht'
    exact (congrArg L (e.map_add t t')).trans
      ((L.map_add _ _).trans ((congrArg₂ HAdd.hAdd ht ht').trans
        ((R.map_add _ _).symm.trans (congrArg R (e.map_add t t').symm))))
  | tmul u w =>
    have hinput := tensorSymbolFrame_tmul A C i.1 i.2 (d.symm z.1) hAT hA hCi u w
    erw [hinput]
    change _ = tensorSymbolModel (B.rank j.1) (C.rank j.2)
      (TensorProduct.mapL (atlasGlobalSymbolInChart A B c d i.1 j.1 z.1 z.2)
        (C.coordChangeL i.2 j.2 (d.symm z.1))
        ((tensorSymbolModel (A.rank i.1) (C.rank i.2)).symm
          (tensorSymbolModel (A.rank i.1) (C.rank i.2)
            (tensorSymbolCoord A i.1 (d.symm z.1) hA u ⊗ₜ[ℂ]
              tensorSymbolCoord C i.2 (d.symm z.1) hCi w))))
    rw [ContinuousLinearEquiv.symm_apply_apply, TensorProduct.mapL_tmul]
    have hcinput : atlasGlobalSymbolInChart A B c d i.1 j.1 z.1 z.2
        (tensorSymbolCoord A i.1 (d.symm z.1) hA u) =
          tensorSymbolCoord B j.1 (d.symm z.1) hB (c (d.symm z.1)
            (covectorFromChart d (d.symm z.1) z.2) u) := by
      dsimp only [atlasGlobalSymbolInChart]
      rw [dite_eq_left ⟨hA, hB⟩]
      change tensorSymbolCoord B j.1 (d.symm z.1) hB
        (c (d.symm z.1) (covectorFromChart d (d.symm z.1) z.2)
          ((tensorSymbolCoord A i.1 (d.symm z.1) hA).symm
            (tensorSymbolCoord A i.1 (d.symm z.1) hA u))) = _
      rw [LinearEquiv.symm_apply_apply]
    have htwist : C.coordChangeL i.2 j.2 (d.symm z.1)
        (tensorSymbolCoord C i.2 (d.symm z.1) hCi w) =
          tensorSymbolCoord C j.2 (d.symm z.1) hCj w :=
      (C.coordChangeL_apply i.2 j.2 (d.symm z.1) ⟨hCi, hCj⟩ w).symm
    rw [hcinput, htwist]
    erw [← tensorSymbolFrame_tmul B C j.1 j.2 (d.symm z.1) hBT hB hCj]
    rw [← hinput]
    dsimp only [Function.uncurry, atlasGlobalSymbolInChart]
    rw [dite_eq_left ⟨hAT, hBT⟩]
    change tensorSymbolCoord BT j (d.symm z.1) hBT
      (tensorAtlasSymbol c (d.symm z.1) (covectorFromChart d (d.symm z.1) z.2)
        ((tensorSymbolCoord AT i (d.symm z.1) hAT).symm
          (tensorSymbolCoord AT i (d.symm z.1) hAT (u ⊗ₜ[ℂ] w)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl

/-- Tensoring with the given bundle identity preserves smoothness of any punctured symbol. -/
theorem isSmoothOffZeroAtlasSymbol_tensorAtlasSymbol
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (C : SmoothComplexBundleAtlas (n := n) W)
    (c : AtlasSymbolFunction (n := n) E F)
    (hs : IsSmoothOffZeroAtlasSymbol A B c) :
    IsSmoothOffZeroAtlasSymbol (tensorSmoothAtlas A C) (tensorSmoothAtlas B C)
      (tensorAtlasSymbol (W := W) c) := by
  classical
  let V (r : ℕ) := EuclideanSpace ℂ (Fin r)
  let AT := tensorSmoothAtlas A C
  let BT := tensorSmoothAtlas B C
  have hbaseA (i : AT.Index) :
      (AT.chart i).baseSet = (A.chart i.1).baseSet ∩ (C.chart i.2).baseSet :=
    (ComplexBundle.exists_tensor_trivialization (A.chart i.1) (C.chart i.2)
      (A.linear i.1) (C.linear i.2)).choose_spec.1
  have hbaseB (j : BT.Index) :
      (BT.chart j).baseSet = (B.chart j.1).baseSet ∩ (C.chart j.2).baseSet :=
    (ComplexBundle.exists_tensor_trivialization (B.chart j.1) (C.chart j.2)
      (B.linear j.1) (C.linear j.2)).choose_spec.1
  intro d hd i j
  change A.Index × C.Index at i
  change B.Index × C.Index at j
  let U := atlasSymbolChartDomain AT BT d i j
  have hUA (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ U) :
      d.symm z ∈ (A.chart i.1).baseSet ∩ (C.chart i.2).baseSet := hbaseA i ▸ hz.1.2
  have hUB (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ U) :
      d.symm z ∈ (B.chart j.1).baseSet ∩ (C.chart j.2).baseSet := hbaseB j ▸ hz.2
  -- Smooth compatibility of the base charts is used precisely in the transition factor.
  have htrans : ContDiffOn ℝ ∞ (fun z ↦ C.coordChangeL i.2 j.2 (d.symm z)) U := by
    apply C.contDiffOn_coordChangeL_comp i.2 j.2 U d.symm
    · exact (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) hd)).mono
        (fun _ hz ↦ hz.1.1)
    · intro z hz
      exact ⟨(hUA z hz).2, (hUB z hz).2⟩
  have hsymbol : ContDiffOn ℝ ∞
      (Function.uncurry (atlasGlobalSymbolInChart A B c d i.1 j.1))
      (U ×ˢ {ξ | ξ ≠ 0}) := (hs d hd i.1 j.1).mono (by
    intro z hz
    exact ⟨⟨⟨hz.1.1.1, (hUA z.1 hz.1).1⟩, (hUB z.1 hz.1).1⟩, hz.2⟩)
  let μ := LinearMap.mk₂ ℂ
    (fun (L : V (A.rank i.1) →L[ℂ] V (B.rank j.1))
      (K : V (C.rank i.2) →L[ℂ] V (C.rank j.2)) ↦ TensorProduct.mapL L K)
    (fun _ _ _ ↦ TensorProduct.mapL_add_left _ _ _)
    (fun _ _ _ ↦ TensorProduct.mapL_smul_left _ _ _)
    (fun _ _ _ ↦ TensorProduct.mapL_add_right _ _ _)
    (fun _ _ _ ↦ TensorProduct.mapL_smul_right _ _ _)
  let μc := (μ.mkContinuous₂ 1 (by
    intro L K
    change ‖TensorProduct.mapL L K‖ ≤ 1 * ‖L‖ * ‖K‖
    simpa only [one_mul] using TensorProduct.norm_mapL_le L K)).bilinearRestrictScalars ℝ ℝ
  have hK : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) ↦ C.coordChangeL i.2 j.2 (d.symm z.1))
      (U ×ˢ {ξ | ξ ≠ 0}) := htrans.comp contDiffOn_fst (fun _ hz ↦ hz.1)
  have hproduct := μc.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hsymbol hK
  change ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n) ↦ TensorProduct.mapL
      (atlasGlobalSymbolInChart A B c d i.1 j.1 z.1 z.2)
      (C.coordChangeL i.2 j.2 (d.symm z.1))) (U ×ˢ {ξ | ξ ≠ 0}) at hproduct
  have hfull : ContDiffOn ℝ ∞ (fun z ↦
      (tensorSymbolModel (B.rank j.1) (C.rank j.2)).toContinuousLinearMap.comp
        ((TensorProduct.mapL (atlasGlobalSymbolInChart A B c d i.1 j.1 z.1 z.2)
          (C.coordChangeL i.2 j.2 (d.symm z.1))).comp
            (tensorSymbolModel (A.rank i.1) (C.rank i.2)).symm.toContinuousLinearMap))
      (U ×ˢ {ξ | ξ ≠ 0}) := by
    let T₁ := V (A.rank i.1) ⊗[ℂ] V (C.rank i.2)
    let T₂ := V (B.rank j.1) ⊗[ℂ] V (C.rank j.2)
    let pre := (ContinuousLinearMap.compL ℂ (V (A.rank i.1 * C.rank i.2)) T₁ T₂).flip
      (tensorSymbolModel (A.rank i.1) (C.rank i.2)).symm.toContinuousLinearMap
    have hpre := (pre.restrictScalars ℝ).contDiff.comp_contDiffOn hproduct
    let post := ContinuousLinearMap.compL ℂ (V (A.rank i.1 * C.rank i.2)) T₂
      (V (B.rank j.1 * C.rank j.2))
      (tensorSymbolModel (B.rank j.1) (C.rank j.2)).toContinuousLinearMap
    exact (post.restrictScalars ℝ).contDiff.comp_contDiffOn hpre
  apply hfull.congr
  intro z hz
  exact tensorAtlasSymbolInChart_eq A B C c d i j z hz.1

-- Human-verified.
-- - The positive i convention and ellipticity of the original principal symbol. The review covers
--   the theorem statement and its documented mathematical correspondence.
/-- The original tensor symbol has its three standard properties on a smooth base atlas. -/
theorem tensorAtlasSymbol_properties_of_isManifold
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (C : SmoothComplexBundleAtlas (n := n) W)
    (c : AtlasSymbolFunction (n := n) E F)
    (hc : ∀ x : M, IsLinearMap ℝ (c x))
    (hs : IsSmoothOffZeroAtlasSymbol A B c) :
    (∀ x : M, IsLinearMap ℝ (tensorAtlasSymbol (W := W) c x)) ∧
      IsSmoothOffZeroAtlasSymbol (tensorSmoothAtlas A C) (tensorSmoothAtlas B C)
        (tensorAtlasSymbol c) ∧
      (IsEllipticAtlasSymbol c → IsEllipticAtlasSymbol (tensorAtlasSymbol (W := W) c)) := by
  classical
  -- Tensoring with the fixed identity preserves real linearity on the original fibers.
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · intro ξ η
      simp only [tensorAtlasSymbol, (hc x).map_add, TensorProduct.map_add_left]
    · intro t ξ
      apply TensorProduct.ext'
      intro u w
      simp only [tensorAtlasSymbol, (hc x).map_smul, TensorProduct.map_tmul,
        LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.smul_tmul']
  · exact isSmoothOffZeroAtlasSymbol_tensorAtlasSymbol A B C c hs
  · -- Tensor the actual inverse; the twisting fiber is allowed to have rank zero.
    intro hi x ξ hξ
    exact (TensorProduct.congr (LinearEquiv.ofBijective (c x ξ) (hi x ξ hξ))
      (LinearEquiv.refl ℂ (W x))).bijective

end AtiyahSinger
