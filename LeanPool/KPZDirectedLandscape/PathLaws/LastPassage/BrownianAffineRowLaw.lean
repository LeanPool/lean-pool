/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.TwoSided
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLawsAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
import Mathlib.Tactic.Ring
import Mathlib.Probability.Independence.InfinitePi

/-! # Brownian affine row law -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Topology

namespace PathLaws.DL

/-- Reanchor and scale a continuous row as in D:directed-landscape and
E:last-pass. -/
noncomputable def brownianAffinePath (a c : ℝ) (hc : 0 < c) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  by
    have _hpositive := hc
    exact (Real.sqrt c)⁻¹ • (reanchorPath a w).comp
      ⟨fun t => c * t, continuous_const.mul continuous_id⟩

/-- The affine row map is continuous, by `continuous_reanchorPath_provider` and
`ContinuousMap.continuous_precomp` (D:directed-landscape). -/
theorem continuous_brownianAffinePath (a c : ℝ) (hc : 0 < c) :
    Continuous (brownianAffinePath a c hc) := by
  exact ((ContinuousMap.continuous_precomp (Z := ℝ)
    ⟨fun t => c * t, continuous_const.mul continuous_id⟩).comp
    (continuous_reanchorPath_provider a)).const_smul ((Real.sqrt c)⁻¹)

/-- The affine map sends each two-sided Brownian row to a two-sided Brownian row,
by reanchoring, the variance-one zero-drift adapter, and the general Brownian
rescaling provider (D:directed-landscape). -/
theorem brownianAffinePath_isTwoSidedBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → C(ℝ, ℝ))
    (hB : IsTwoSidedBrownianReal B μ) (a c : ℝ) (hc : 0 < c) :
    IsTwoSidedBrownianReal (fun ω => brownianAffinePath a c hc (B ω)) μ := by
  -- Reanchor the row, preserving its standard Brownian law.
  let R := fun ω => reanchorPath a (B ω)
  have hR : IsTwoSidedBrownianReal R μ := (hB.reanchor_provider a).1
  -- Convert to drifted Brownian parameters, then rescale time and amplitude.
  have hRd := (isTwoSidedBrownianReal_iff_drift_one_zero_provider μ R).mp hR
  have hscale := is_two_sided_brownian_with_drift_rescale_provider
    μ R 1 0 hRd c (Real.sqrt c)⁻¹ (ne_of_gt hc) (inv_ne_zero (Real.sqrt_pos.2 hc).ne')
  -- Positivity makes the new variance one and leaves the drift zero.
  have hvariance : (Real.sqrt c)⁻¹ ^ 2 * |c| * 1 = 1 := by
    rw [abs_of_pos hc, mul_one]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hc)]
    nlinarith [Real.sq_sqrt hc.le]
  rw [hvariance, mul_zero] at hscale
  -- Evaluation identifies the provider's scaling map with the declared affine map.
  have hpath : (fun ω => rescaleBrownianPath c (Real.sqrt c)⁻¹ (R ω)) =
      (fun ω => brownianAffinePath a c hc (B ω)) := by
    funext ω
    ext t
    rfl
  rw [hpath] at hscale
  have hscale' : is_two_sided_brownian_with_drift
      (fun ω => brownianAffinePath a c hc (B ω)) μ 1 0 := hscale
  exact (isTwoSidedBrownianReal_iff_drift_one_zero_provider μ _).mpr hscale'

/-- Affine transformation and integer relabeling preserve independent Brownian
rows, by `iIndepFun.precomp` and `iIndepFun.comp` (E:last-pass). -/
theorem brownianAffineRows_independent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ)) (hind : iIndepFun B μ)
    (a c : ℝ) (hc : 0 < c) (ell : ℤ) :
    iIndepFun (fun j ω => brownianAffinePath a c hc (B (j + ell) ω)) μ := by
  -- An injective relabeling and a continuous coordinate map preserve independence.
  exact (hind.precomp (fun _ _ h => add_right_cancel h)).comp
    (fun _ => brownianAffinePath a c hc) (fun _ => (continuous_brownianAffinePath a c
      hc).measurable)

/-- The transformed integer-indexed row family has the original joint law, by
`IsTwoSidedBrownianReal.identDistrib_provider` and independent product
factorization (D:directed-landscape and E:last-pass). -/
theorem brownianAffineRows_joint_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ) (hind : iIndepFun B μ)
    (a c : ℝ) (hc : 0 < c) (ell : ℤ) :
    μ.map (fun ω j => brownianAffinePath a c hc (B (j + ell) ω)) =
      μ.map (fun ω j => B j ω) := by
  -- Factor both joint laws into their row laws.
  have hi := brownianAffineRows_independent μ B hind a c hc ell
  have hm : ∀ j, AEMeasurable (B j) μ :=
    fun j => (hB j).aemeasurable_and_zero_provider.1
  have hma : ∀ j, AEMeasurable (fun ω => brownianAffinePath a c hc (B (j + ell) ω)) μ :=
    fun j => (continuous_brownianAffinePath a c hc).measurable.comp_aemeasurable (hm (j + ell))
  rw [hi.map_fun_eq_infinitePi_map₀ (AEMeasurable.of_eval hma),
    hind.map_fun_eq_infinitePi_map₀ (AEMeasurable.of_eval hm)]
  congr 1
  funext j
  -- Brownian uniqueness identifies each transformed row with the original row.
  exact (brownianAffinePath_isTwoSidedBrownianReal μ _ (hB (j + ell)) a c hc).identDistrib_provider
    (hB j) |>.map_eq

end PathLaws.DL
