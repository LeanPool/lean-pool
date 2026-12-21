/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RF
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RL
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RUniformError
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.StationaryOCYBurke.RZeroTemperatureLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLaws
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Moment limit -/

@[expose] public section

/-!
# Finite moments in the zero-temperature limit

R: `FE_blpp`, `unif_Lp0`. A polynomial Brownian envelope supplies
the integrable dominator for the compact-uniform pathwise limit.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace PathLaws.StationaryOCY.R

private theorem uniform_error_rpow_le {α : ℝ} {n : ℕ}
    (M : Model α n) (β : PositiveReal) (J : Set ℝ)
    (C A : ℝ) (hC : 0 ≤ C) (hA : 1 ≤ A)
    (hbound : ∀ u ∈ J, |F M β u| + |L M u| ≤ C * (1 + A ^ 4))
    (p : ℝ) (hp : 0 ≤ p) :
    uniformError M β 0 J ^ p ≤ ENNReal.ofReal ((2 * C) ^ p * A ^ (4 * p)) := by
  -- The supremum error is bounded by the sum of the two absolute profiles.
  have hsup : uniformError M β 0 J ≤ ENNReal.ofReal (2 * C * A ^ 4) := by
    change (⨆ u : J, ENNReal.ofReal |F M β u.val - L M u.val|) ≤ _
    refine iSup_le fun u => ENNReal.ofReal_le_ofReal ?_
    calc
      |F M β u.val - L M u.val| ≤ |F M β u.val| + |L M u.val| := abs_sub _ _
      _ ≤ C * (1 + A ^ 4) := hbound u.val u.property
      _ ≤ 2 * C * A ^ 4 := by
        have hA4 : (1 : ℝ) ≤ A ^ 4 := one_le_pow₀ hA
        calc
          _ ≤ C * (A ^ 4 + A ^ 4) :=
            mul_le_mul_of_nonneg_left (add_le_add hA4 le_rfl) hC
          _ = 2 * C * A ^ 4 := by ring
  -- Raising the dominator uses only the envelope's moment of order 4p.
  calc
    _ ≤ ENNReal.ofReal (2 * C * A ^ 4) ^ p := ENNReal.rpow_le_rpow hsup hp
    _ = ENNReal.ofReal ((2 * C) ^ p * A ^ (4 * p)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
        Real.mul_rpow (by positivity) (pow_nonneg (zero_le_one.trans hA) _),
        ← Real.rpow_natCast_mul (zero_le_one.trans hA) 4 p]
      norm_num

/-- The compact-uniform free-energy error has every positive finite moment,
and those moments tend to zero; R, `FE_blpp`, `unif_Lp0`.
The parallel inputs are the two bounds contracts from KH-PROVE-BF-R-BOUND
and the almost-sure limit from KH-PROVE-BF-R-PATH. -/
theorem free_energy_zero_temperature_of_deps
    (hbound : ∀ (n : ℕ+) (α : ℝ) (J : Set ℝ) (_hJ : IsCompact J)
      (b : ℝ) (_hb : 0 < b),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (M : R.Model α n.val) (A : ℝ), 1 ≤ A →
          (∀ i t, |M.val i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ))) →
          ∀ β : PositiveReal, b ≤ β.val →
            ∀ u ∈ J, |R.F M β u| + |R.L M u| ≤ C * (1 + A ^ 4))
    (hmeas : ∀ (n : ℕ+) (α : ℝ)
      (P : Measure (R.Model α n.val)) [IsProbabilityMeasure P]
      (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (J : Set ℝ) (_hJ : IsCompact J),
      (∀ β u, AEMeasurable (fun M => R.F M β u) P) ∧
      (∀ u, AEMeasurable (fun M => R.L M u) P) ∧
      ∀ (β : PositiveReal) (p : ℝ), 0 < p →
        AEMeasurable (fun M => R.uniformError M β 0 J ^ p) P)
    (hae : ∀ (n : ℕ+) (α : ℝ)
      (P : Measure (Model α n.val)) [IsProbabilityMeasure P]
      (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (_hind : iIndepFun (fun i => fun M : Model α n.val => M.val i) P)
      (J : Set ℝ) (_hJ : IsCompact J) (_hJi : OrdConnected J),
      ∀ᵐ M ∂P, Filter.Tendsto (fun β : PositiveReal => uniformError M β 0 J)
        zeroTemperatureLimit (𝓝 0))
    (n : ℕ+) (α : ℝ)
    (P : Measure (Model α n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model α n.val => M.val i) P)
    (J : Set ℝ) (hJ : IsCompact J) (hJi : OrdConnected J) (p : ℝ) (hp : 0 < p) :
    (∀ β : PositiveReal,
      AEMeasurable (fun M => uniformError M β 0 J ^ p) P ∧
        (∫⁻ M, uniformError M β 0 J ^ p ∂P) < ∞) ∧
      Filter.Tendsto (fun β : PositiveReal => ∫⁻ M, uniformError M β 0 J ^ p ∂P)
        zeroTemperatureLimit (𝓝 0) := by
  -- R's Brownian polynomial envelope has all finite moments on one event.
  let θ : BrownianGrowthExponent := ⟨3 / 4, by norm_num, by norm_num⟩
  let E := fun M : Model α n.val => (polynomialBrownianEnvelope θ M.val).toReal
  obtain ⟨hfin, hmom⟩ :=
    polynomial_brownian_envelope_moments_provider θ P (fun i M => M.val i) hB
  have hiE : Integrable (fun M => E M ^ (4 * p)) P := hmom (4 * p) (by positivity)
  have hmeas_error (β : PositiveReal) :
      AEMeasurable (fun M => uniformError M β 0 J ^ p) P :=
    (hmeas n α P hB J hJ).2.2 β p hp
  -- Each lower temperature cutoff gives a dominator with a finite integral.
  have hdom (b : ℝ) (hb : 0 < b) :
      ∃ D : Model α n.val → ℝ≥0∞, (∫⁻ M, D M ∂P) < ∞ ∧
        ∀ β : PositiveReal, b ≤ β.val →
          (fun M => uniformError M β 0 J ^ p) ≤ᵐ[P] D := by
    obtain ⟨C, hC, hprofile⟩ := hbound n α J hJ b hb
    let D := fun M => ENNReal.ofReal ((2 * C) ^ p * E M ^ (4 * p))
    have hi : Integrable (fun M => (2 * C) ^ p * E M ^ (4 * p)) P := hiE.const_mul _
    have hDfin : (∫⁻ M, D M ∂P) < ∞ := by
      exact lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) hi.hasFiniteIntegral
    refine ⟨D, hDfin, fun β hβ => ?_⟩
    filter_upwards [hfin] with M hM
    obtain ⟨hE, hbE⟩ := polynomialBrownianEnvelope_bound_provider θ M.val hM
    exact uniform_error_rpow_le M β J C (E M) hC hE
      (hprofile M (E M) hE hbE β hβ) p hp.le
  -- Fixing the cutoff at β proves finiteness at every positive temperature.
  have hfinite (β : PositiveReal) : (∫⁻ M, uniformError M β 0 J ^ p ∂P) < ∞ := by
    obtain ⟨D, hDfin, hD⟩ := hdom β.val β.property
    exact (lintegral_mono_ae (hD β le_rfl)).trans_lt hDfin
  -- The pathwise limit survives raising the nonnegative error to p.
  have hlimit : ∀ᵐ M ∂P, Tendsto
      (fun β : PositiveReal => uniformError M β 0 J ^ p) zeroTemperatureLimit (𝓝 0) := by
    filter_upwards [hae n α P hB hind J hJ hJi] with M hM
    simpa only [ENNReal.zero_rpow_of_pos hp] using hM.ennrpow_const p
  -- The cutoff b = 1 supplies R's temperature-uniform integrable domination.
  obtain ⟨D, hDfin, hD⟩ := hdom 1 zero_lt_one
  have hlarge : ∀ᶠ β : PositiveReal in zeroTemperatureLimit, 1 ≤ β.val := by
    exact (tendsto_comap : Tendsto (Subtype.val : PositiveReal → ℝ)
      zeroTemperatureLimit atTop).eventually (eventually_ge_atTop 1)
  have : zeroTemperatureLimit.IsCountablyGenerated := by
    unfold zeroTemperatureLimit
    infer_instance
  have ht := tendsto_lintegral_filter_of_dominated_convergence' D
    (Eventually.of_forall hmeas_error) (hlarge.mono fun β hβ => hD β hβ)
    hDfin.ne hlimit
  exact ⟨fun β => ⟨hmeas_error β, hfinite β⟩, by simpa only [lintegral_zero] using ht⟩

end PathLaws.StationaryOCY.R

end
