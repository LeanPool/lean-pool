/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Glue.Law
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.QueueMaps
import LeanPool.KPZDirectedLandscape.Brownian.Bridge.Halves
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLawsAux
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTail

/-! # Two-sided Brownian laws: bridge between the host and the DOV package

The host law `brownianLaw v m` (diffusion coefficient `v`, slope `m`) is the law of every path
satisfying the package predicate `is_two_sided_brownian_with_drift · · v m`. We record this
bridge, the almost sure pinning and asymptotic slope of Brownian paths, and Brownian scaling
`√v • bmLaw 1 (m / √v) = bmLaw v m`. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace KPZIdentification.StationaryHorizon

open KPZDirectedLandscape.Brownian (brownianLaw)

/-- The two-sided Brownian law with diffusion coefficient `v` and slope `m`, as a measure on
continuous paths (the host's `brownianLaw v m`). -/
noncomputable abbrev bmLaw (v : ℝ≥0) (m : ℝ) : Measure C(ℝ, ℝ) :=
  (brownianLaw v m : Measure C(ℝ, ℝ))

variable {v : ℝ≥0} {m : ℝ}

theorem isBM_id_bmLaw (hv : 0 < v) :
    PathLaws.is_two_sided_brownian_with_drift id (bmLaw v m) v m := by
  obtain ⟨hp, hn, hi⟩ :=
    (KPZDirectedLandscape.Brownian.is_two_sided_brownian_iff_standardized_halves
    v hv m (brownianLaw v m)).1 (KPZDirectedLandscape.Brownian.is_two_sided_brownian_brownianLaw v
      m)
  refine ⟨by exact_mod_cast hv, ?_, ?_, ?_⟩
  · convert hp using 1
    funext t f
    simp [KPZDirectedLandscape.Brownian.standardizedHalf, PathLaws.linearDriftPath]
  · convert hn using 1
    funext t f
    simp [KPZDirectedLandscape.Brownian.standardizedHalf, PathLaws.linearDriftPath]
  · convert hi using 1
    · funext f t
      simp [KPZDirectedLandscape.Brownian.standardizedHalf, PathLaws.linearDriftPath]
    · funext f t
      simp [KPZDirectedLandscape.Brownian.standardizedHalf, PathLaws.linearDriftPath]

/-- Bridge: a path is two-sided Brownian in the package's sense iff its law is `bmLaw v m`. -/
theorem isBM_iff_map_eq (hv : 0 < v) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → C(ℝ, ℝ)} :
    PathLaws.is_two_sided_brownian_with_drift X P v m ↔ AEMeasurable X P ∧ P.map X = bmLaw v m := by
  constructor
  · intro hX
    have hid := PathLaws.identDistrib_two_sided_brownian_with_drift_provider P (bmLaw v m) X id
      v m hX (isBM_id_bmLaw hv)
    exact ⟨hid.aemeasurable_fst, by rw [hid.map_eq, Measure.map_id]⟩
  · rintro ⟨hX, hmap⟩
    refine PathLaws.brownian_drift_of_identDistrib (isBM_id_bmLaw hv) ?_
    exact ⟨aemeasurable_id, hX, by rw [Measure.map_id, hmap]⟩

theorem ae_bmLaw_zero (hv : 0 < v) : ∀ᵐ f ∂(bmLaw v m), f 0 = 0 :=
  (PathLaws.is_two_sided_brownian_with_drift_aemeasurable_zero_provider _ id v m
    (isBM_id_bmLaw hv)).2

/-- Brownian paths have their drift as asymptotic slope. -/
theorem ae_bmLaw_hasSlope (hv : 0 < v) : ∀ᵐ f ∂(bmLaw v m), HasSlope f m := by
  have hB := (isBM_id_bmLaw (m := m) hv).2
  let Y : C(ℝ, ℝ) → C(ℝ, ℝ) := fun f => (Real.sqrt v)⁻¹ • (f - PathLaws.linearDriftPath m)
  have hg := PathLaws.brownian_two_sided_ae_linear_growth_provider (bmLaw v m)
    (fun _ : Unit => Y) (fun _ => hB.1) (fun _ => hB.2.1)
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 (by exact_mod_cast hv)
  filter_upwards [hg] with f hf
  -- The standardized path is sublinear.
  have hY : Tendsto (fun t => Y f t / t) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨R, hR⟩ := (hf (ε / 2) (by positivity)).1
    refine ⟨max (R : ℝ) 1, fun t ht => ?_⟩
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have ht0 : 0 < t := by linarith
    have hb := hR () t (by rw [abs_of_pos ht0]; exact le_trans (le_max_left _ _) ht)
    rw [abs_of_pos ht0] at hb
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht0, div_lt_iff₀ ht0]
    nlinarith
  have heq : ∀ᶠ t in atTop, f t / t = m + Real.sqrt v * (Y f t / t) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Y, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
      PathLaws.linearDriftPath, ContinuousMap.coe_mk]
    field_simp
    ring
  have hlim : Tendsto (fun t => m + Real.sqrt v * (Y f t / t)) atTop (𝓝 m) := by
    simpa using (hY.const_mul (Real.sqrt v)).const_add m
  exact hlim.congr' (heq.mono fun _ h => h.symm)

/-- Brownian scaling: `√v • X` for `X ∼ bmLaw 1 (m / √v)` has law `bmLaw v m`. -/
theorem map_smul_bmLaw (hv : 0 < v) :
    (bmLaw 1 (m / Real.sqrt v)).map (fun f => Real.sqrt v • f) = bmLaw v m := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have h := PathLaws.is_two_sided_brownian_with_drift_rescale_provider (bmLaw 1 (m / Real.sqrt v))
    id 1 (m / Real.sqrt v) (isBM_id_bmLaw one_pos) 1 (Real.sqrt v) one_ne_zero hs.ne'
  have hfun : (fun f : C(ℝ, ℝ) => PathLaws.rescaleBrownianPath 1 (Real.sqrt v) (id f)) =
      fun f => Real.sqrt v • f := by
    funext f; ext t; simp [PathLaws.rescaleBrownianPath]
  have hm : Real.sqrt v * 1 * (m / Real.sqrt v) = m := by field_simp
  rw [hfun, Real.sq_sqrt v.coe_nonneg, abs_one, mul_one, mul_one, hm] at h
  exact ((isBM_iff_map_eq (P := bmLaw 1 (m / Real.sqrt v)) hv).1 h).2

end KPZIdentification.StationaryHorizon
