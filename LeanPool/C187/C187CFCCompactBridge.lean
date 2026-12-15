/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CompactResolventHeat
public import LeanPool.C187.C187HeatWeakResolvent
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Tactic.Ring

/-! Identification of the complex cutoff calculus with the native real compact heat. -/

@[expose] public section

open Filter Function MeasureTheory Module.End Set
open scoped InnerProductSpace NNReal Topology lp

namespace C187.PassB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real-valued calculus of a self-adjoint operator acts on a real eigenvalue by scalar
evaluation. Approximation on the whole norm interval also covers the zero eigenvalue. -/
private theorem cfc_apply_real_eigenvector (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (f : ℝ → ℝ) (hf : Continuous f) {r : ℝ} {x : H} (hx : A x = r • x) :
    cfc f A x = f r • x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  let D := Icc (-‖A‖) ‖A‖
  have hs : spectrum ℝ A ⊆ D := by
    intro z hz
    have hz' : ‖z‖ ≤ ‖A‖ := IsometricContinuousFunctionalCalculus.norm_spectrum_le A hz hA
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hz')
  have hr : r ∈ D := by
    have hprod : ‖r‖ * ‖x‖ ≤ ‖A‖ * ‖x‖ := by
      simpa only [hx, norm_smul] using A.le_opNorm x
    have hr' := le_of_mul_le_mul_right hprod (norm_pos_iff.mpr hx0)
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hr')
  let z : D := ⟨r, hr⟩
  let P : C(D, ℝ) →⋆ₐ[ℝ] (H →L[ℂ] H) := cfcHomSuperset hA hs
  have hId : P ((ContinuousMap.id ℝ).restrict D) = A := cfcHomSuperset_id hA hs
  have hclosed : IsClosed {g : C(D, ℝ) | P g x = g z • x} := by
    have hleft : Continuous (fun g : C(D, ℝ) => P g x) :=
      (ContinuousLinearMap.apply ℂ H x).continuous.comp (cfcHomSuperset_continuous hA hs)
    have heval : Continuous (fun g : C(D, ℝ) => g z) := continuous_eval_const z
    have hconstant : Continuous (fun _ : C(D, ℝ) => x) := continuous_const
    have hright : Continuous (fun g : C(D, ℝ) => g z • x) := heval.smul hconstant
    exact isClosed_eq hleft hright
  have hall (g : C(D, ℝ)) : P g x = g z • x := by
    induction g using ContinuousMap.induction_on_of_compact with
    | const a =>
      change P (algebraMap ℝ C(D, ℝ) a) x = a • x
      rw [AlgHomClass.commutes, ContinuousLinearMap.algebraMap_apply]
    | id =>
      rw [hId]
      exact hx
    | star_id =>
      rw [star_trivial, hId]
      exact hx
    | add g h hg hh =>
      rw [map_add, add_apply, hg, hh, ContinuousMap.add_apply, add_smul]
    | mul g h hg hh =>
      rw [map_mul, mul_apply_eq_comp, hh, ContinuousLinearMap.map_smul_of_tower,
        hg, smul_smul, ContinuousMap.mul_apply, mul_comm]
    | frequently g hg =>
      exact hg.mem_of_closed hclosed
  let g : C(D, ℝ) := ⟨fun z => f z, hf.comp continuous_subtype_val⟩
  rw [cfc_apply f A (ha := hA) (hf := hf.continuousOn)]
  exact hall g

private theorem continuous_cutoffHeatSymbol_at_pos {t : ℝ} (ht : 0 < t) :
    Continuous (cutoffHeatSymbol t) := by
  apply continuousOn_univ.mp
  exact continuousOn_cutoffHeatSymbol.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun r _ => ⟨ht, mem_univ r⟩)

private theorem cutoffHeatSymbol_shift (s : ℝ) (t : ℝ≥0) (r : ℝ) :
    Real.exp (s * (t : ℝ)) * cutoffHeatSymbol t r = resolventHeatWeight s t r := by
  by_cases hr : 0 < r
  · rw [cutoffHeatSymbol, resolventHeatWeight, ite_eq_left hr, ite_eq_left hr, ← Real.exp_add]
    congr 1
    rw [div_eq_mul_inv]
    ring
  · simp [cutoffHeatSymbol, resolventHeatWeight, hr]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

local notation "R₂" => Lp ℝ 2 μ
local notation "C₂" => Lp ℂ 2 μ

/-- The exact complexification agrees with the native real compact heat at positive time,
including on the ambient kernel. -/
theorem shifted_cutoffCFCHeat_l2OfReal_eq_compactResolventHeat
    (R : R₂ →L[ℝ] R₂) (hc : IsCompactOperator R) (hsym : R.IsSymmetric)
    (s : ℝ) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (f : R₂) :
    Real.exp (s * (t : ℝ)) • cutoffCFCHeat (l2Complexify R) t (l2OfReal f) =
      l2OfReal (compactResolventHeat R hc hsym s t f) := by
  let A := l2Complexify R
  have hA : IsSelfAdjoint A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (l2Complexify_isSymmetric hsym)
  let L : R₂ →L[ℝ] C₂ :=
    Real.exp (s * (t : ℝ)) • ((cutoffCFCHeat A t).restrictScalars ℝ).comp l2OfReal
  let M : R₂ →L[ℝ] C₂ := l2OfReal.comp (compactResolventHeat R hc hsym s t)
  have hv (r : ℝ) (v : R₂) (hv : v ∈ resolventEigenspace R r) : L v = M v := by
    have hRv : R v = r • v := mem_eigenspace_iff.mp hv
    have hAv : A (l2OfReal v) = r • l2OfReal v := by
      change l2Complexify R (l2OfReal v) = r • l2OfReal v
      rw [l2Complexify_ofReal, hRv, map_smul]
    change Real.exp (s * (t : ℝ)) • cutoffCFCHeat A t (l2OfReal v) =
      l2OfReal (compactResolventHeat R hc hsym s t v)
    rw [cutoffCFCHeat, cfc_apply_real_eigenvector A hA _ (continuous_cutoffHeatSymbol_at_pos
        ht) hAv]
    have hcoeff : Real.exp (s * (t : ℝ)) * cutoffHeatSymbol (t : ℝ) r = resolventHeatWeight s t r :=
      cutoffHeatSymbol_shift s t r
    exact (smul_smul (Real.exp (s * (t : ℝ))) (cutoffHeatSymbol (t : ℝ) r) _).trans
      (by rw [hcoeff, compactResolventHeat_apply_eigenvector R hc hsym s t hRv, map_smul])
  let P := ⨆ r : ℝ, resolventEigenspace R r
  have hspan : P ≤ LinearMap.ker (L - M).toLinearMap := by
    apply iSup_le
    intro r v hr
    change L v - M v = 0
    exact sub_eq_zero.mpr (hv r v hr)
  have hclose : P.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.mpr
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hsym)
  have hs : closure (P : Set R₂) ⊆ {x | L x = M x} := by
    apply closure_minimal _ (isClosed_eq L.continuous M.continuous)
    intro x hx
    exact sub_eq_zero.mp (show L x - M x = 0 from hspan hx)
  have hall : f ∈ closure (P : Set R₂) := by
    change f ∈ (P.topologicalClosure : Set R₂)
    rw [hclose]
    trivial
  exact hs hall

/-- The scalar pairing used by cutoff Laplace uniqueness has exactly the native heat value. -/
theorem realCutoffHeatPair_eq_compactResolventHeat
    (R : R₂ →L[ℝ] R₂) (hc : IsCompactOperator R) (hsym : R.IsSymmetric)
    (s : ℝ) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (f k : R₂) :
    realCutoffHeatPair R s f k t = ⟪compactResolventHeat R hc hsym s t f, k⟫_ℝ := by
  rw [realCutoffHeatPair_eq_re_inner]
  have hz := shifted_cutoffCFCHeat_l2OfReal_eq_compactResolventHeat R hc hsym s t ht f
  change (⟪l2OfReal k,
    Real.exp (s * (t : ℝ)) • cutoffCFCHeat (l2Complexify R) t (l2OfReal f)⟫_ℂ).re = _
  rw [hz, re_inner_l2_eq_parts, l2Re_ofReal, l2Re_ofReal, l2Im_ofReal, inner_zero_left, add_zero]
  exact real_inner_comm _ _

end C187.PassB
