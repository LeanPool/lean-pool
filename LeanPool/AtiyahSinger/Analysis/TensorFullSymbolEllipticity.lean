/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Analysis.AtlasFullSymbolEllipticity
public import LeanPool.AtiyahSinger.Analysis.TensorAtlasSymbol
public import LeanPool.AtiyahSinger.Geometry.AtlasFrameTransition

import LeanPool.AtiyahSinger.Analysis.TensorAtlasSymbolSmooth
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Full-symbol ellipticity with the actual coefficient bundle

Public module ID: M1034.

Tensoring with the identity of a smooth finite-rank bundle preserves the
compact-local high-frequency inverse estimate. The two coefficient frames may
be different and have locally varying rank. Their actual reverse transition
is bounded on each compact overlap. No homogeneous representative or positive
coefficient rank is assumed. Source: the coefficient construction in SG III.13.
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


/-- The same tensor symbol retains quantitative full ellipticity, including rank-zero fibers. -/
theorem IsEllipticFullAtlasSymbol.tensorAtlasSymbol
    (A : SmoothComplexBundleAtlas (n := n) E)
    (B : SmoothComplexBundleAtlas (n := n) F)
    (C : SmoothComplexBundleAtlas (n := n) W) {m : ℝ}
    {a : AtlasSymbolFunction (n := n) E F}
    (ha : IsEllipticFullAtlasSymbol A B m a) :
    IsEllipticFullAtlasSymbol (tensorSmoothAtlas A C) (tensorSmoothAtlas B C) m
      (AtiyahSinger.tensorAtlasSymbol a) := by
  classical
  let AT := tensorSmoothAtlas A C
  let BT := tensorSmoothAtlas B C
  intro c hc i j K hKU hK
  change A.Index × C.Index at i
  change B.Index × C.Index at j
  have hbaseA : (AT.chart i).baseSet =
      (A.chart i.1).baseSet ∩ (C.chart i.2).baseSet :=
    (ComplexBundle.exists_tensor_trivialization (A.chart i.1) (C.chart i.2)
      (A.linear i.1) (C.linear i.2)).choose_spec.1
  have hbaseB : (BT.chart j).baseSet =
      (B.chart j.1).baseSet ∩ (C.chart j.2).baseSet :=
    (ComplexBundle.exists_tensor_trivialization (B.chart j.1) (C.chart j.2)
      (B.linear j.1) (C.linear j.2)).choose_spec.1
  have hKA (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ K) :
      c.symm z ∈ (A.chart i.1).baseSet ∩ (C.chart i.2).baseSet :=
    hbaseA ▸ (hKU hz).1.2
  have hKB (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ K) :
      c.symm z ∈ (B.chart j.1).baseSet ∩ (C.chart j.2).baseSet :=
    hbaseB ▸ (hKU hz).2
  -- Keep the original frequency radius; only the inverse constant changes under tensor frames.
  obtain ⟨R, D, hR, hD, hbound⟩ := ha c hc i.1 j.1 K
    (fun z hz ↦ ⟨⟨(hKU hz).1.1, (hKA z hz).1⟩, (hKB z hz).1⟩) hK
  have hback : ContinuousOn (fun z ↦ C.coordChangeL j.2 i.2 (c.symm z)) K :=
    (C.contDiffOn_coordChangeL_comp j.2 i.2 K c.symm
      ((contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) hc)).mono
          (fun _ hz ↦ (hKU hz).1.1))
      (fun z hz ↦ ⟨(hKB z hz).2, (hKA z hz).2⟩)).continuousOn
  obtain ⟨D₀, hD₀⟩ := hK.exists_bound_of_continuousOn hback
  let e := tensorSymbolModel (A.rank i.1) (C.rank i.2)
  let f := tensorSymbolModel (B.rank j.1) (C.rank j.2)
  let L := ‖e.toContinuousLinearMap‖ *
    (D * max D₀ 0) * ‖f.symm.toContinuousLinearMap‖
  refine ⟨R, L, hR, by dsimp [L]; positivity, ?_⟩
  intro z hz ξ hξ
  obtain ⟨hinv, hnorm⟩ := hbound z hz ξ hξ
  let p := atlasGlobalSymbolInChart A B a c i.1 j.1 z ξ
  let t := C.coordChangeL i.2 j.2 (c.symm z)
  let t' := C.coordChangeL j.2 i.2 (c.symm z)
  let q := atlasGlobalSymbolInChart AT BT (AtiyahSinger.tensorAtlasSymbol a) c i j z ξ
  let q' := e.toContinuousLinearMap.comp
    ((TensorProduct.mapL p.inverse t').comp f.symm.toContinuousLinearMap)
  let c₀ := (C.frameLinearEquiv i.2 (c.symm z) (hKA z hz).2).trans
    (EuclideanSpace.equiv _ ℂ).symm.toLinearEquiv
  let c₁ := (C.frameLinearEquiv j.2 (c.symm z) (hKB z hz).2).trans
    (EuclideanSpace.equiv _ ℂ).symm.toLinearEquiv
  have hta (w : W (c.symm z)) : t (c₀ w) = c₁ w :=
    (C.coordChangeL_apply i.2 j.2 (c.symm z) ⟨(hKA z hz).2, (hKB z hz).2⟩ w).symm
  have htb (w : W (c.symm z)) : t' (c₁ w) = c₀ w :=
    (C.coordChangeL_apply j.2 i.2 (c.symm z) ⟨(hKB z hz).2, (hKA z hz).2⟩ w).symm
  have hleft : t.comp t' = ContinuousLinearMap.id ℂ _ := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := c₁.surjective v
    change t (t' (c₁ w)) = c₁ w
    rw [htb, hta]
  have hright : t'.comp t = ContinuousLinearMap.id ℂ _ := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := c₀.surjective v
    change t' (t (c₀ w)) = c₀ w
    rw [hta, htb]
  have hq : q = f.toContinuousLinearMap.comp
      ((TensorProduct.mapL p t).comp e.symm.toContinuousLinearMap) :=
    tensorAtlasSymbolInChart_eq A B C a c i j (z, ξ) (hKU hz)
  -- Tensor the original symbol and the actual coefficient transition equivalences.
  let pEquiv := ContinuousLinearEquiv.ofContinuousLinearMap p p.inverse
    hinv.self_comp_inverse hinv.inverse_comp_self
  let tEquiv := ContinuousLinearEquiv.ofContinuousLinearMap t t' hleft hright
  let qEquiv := (e.symm.trans (TensorProduct.congrL pEquiv tEquiv)).trans f
  have hforward : q = qEquiv.toContinuousLinearMap := hq
  have hreverse : qEquiv.symm.toContinuousLinearMap = q' := rfl
  have hqinverse : q.inverse = q' :=
    (congrArg ContinuousLinearMap.inverse hforward).trans
      ((ContinuousLinearMap.inverse_equiv qEquiv).trans hreverse)
  refine ⟨⟨qEquiv, hforward.symm⟩, ?_⟩
  change ‖q.inverse‖ ≤ L * (1 + ‖ξ‖) ^ (-m)
  rw [hqinverse]
  have htbound : ‖t'‖ ≤ max D₀ 0 := (hD₀ z hz).trans (le_max_left _ _)
  have hnonneg : 0 ≤ (1 + ‖ξ‖) ^ (-m) := Real.rpow_nonneg (by positivity) _
  calc
    ‖q'‖ ≤ ‖e.toContinuousLinearMap‖ *
        (‖TensorProduct.mapL p.inverse t'‖ * ‖f.symm.toContinuousLinearMap‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖e.toContinuousLinearMap‖ *
        ((‖p.inverse‖ * ‖t'‖) * ‖f.symm.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le _ _) (norm_nonneg _))
        (norm_nonneg _)
    _ ≤ ‖e.toContinuousLinearMap‖ *
        (((D * (1 + ‖ξ‖) ^ (-m)) * max D₀ 0) * ‖f.symm.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul hnorm htbound (norm_nonneg _) (by positivity))
          (norm_nonneg _)) (norm_nonneg _)
    _ = L * (1 + ‖ξ‖) ^ (-m) := by dsimp [L]; ring

end AtiyahSinger
