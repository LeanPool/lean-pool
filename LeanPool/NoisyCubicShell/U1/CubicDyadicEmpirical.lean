/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.RadiusEmpiricalMeasure
public import LeanPool.NoisyCubicShell.U1.CubicDyadicHaar
public import LeanPool.NoisyCubicShell.U1.CubicRadiusResidueAverage

/-! # Cubic Dyadic Empirical -/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology PadicInt ENNReal
noncomputable section

namespace U1.N5

/-- Evaluating an empirical law on a real test function is the ordinary finite average. -/
theorem integral_radiusEmpiricalMeasure {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (x : ℕ → Ω) (φ : Ω → ℝ) (N : ℕ) :
    ∫ z, φ z ∂(radiusEmpiricalMeasure x N : Measure Ω) = radiusAverage (φ ∘ x) N :=
  by
  change
    ∫ z, φ z ∂(((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • (∑ i ∈ range (N + 1), Measure.dirac (x (i + 1)))) = _
  rw [integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [integral_dirac, radiusAverage, Function.comp_apply, Nat.cast_add, Nat.cast_one,
    smul_eq_mul, div_eq_inv_mul]

private theorem radiusAverage_sub (g h : ℕ → ℝ) (N : ℕ) :
    radiusAverage g N - radiusAverage h N = radiusAverage (fun r => g r - h r) N := by
  simp only [radiusAverage, ← sub_div, sum_sub_distrib]

private theorem abs_radiusAverage_sub_le {g h : ℕ → ℝ} {ε : ℝ} (hh : ∀ r, |g r - h r| ≤ ε)
    (N : ℕ) : |radiusAverage g N - radiusAverage h N| ≤ ε :=
  by
  rw [radiusAverage_sub, radiusAverage, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N + 1)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _r ∈ range (N + 1), ε := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => hh _)
    _ = ε * (N + 1 : ℝ) := by simp [nsmul_eq_mul, mul_comm]

/-- A continuous observable of two-adic radii has limiting average equal to its normalized
Haar integral. Finite residue approximations converge uniformly on the compact source. -/
theorem radiusAverage_dyadic_tendsto (g : ℤ_[2] → ℝ) (hg : Continuous g) :
    Tendsto (radiusAverage fun r : ℕ => g (r : ℤ_[2])) atTop
      (𝓝 (∫ a, g a ∂(dyadicHaarProbability : Measure ℤ_[2]))) :=
  by
  let μ : Measure ℤ_[2] := dyadicHaarProbability
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s, hs⟩ := dyadic_residue_approx hg (show 0 < ε / 4 by positivity)
  let v : ZMod (2 ^ s) → ℝ := fun d => g (d.val : ℤ_[2])
  let w : ℤ_[2] → ℝ := fun a => v (PadicInt.toZModPow s a)
  have hw : Continuous w := continuous_dyadicResidue s v
  have hv : Tendsto (radiusAverage fun r : ℕ => w (r : ℤ_[2])) atTop (𝓝 (∫ a, w a ∂μ)) :=
    by
    change
      Tendsto (radiusAverage fun r : ℕ => v (PadicInt.toZModPow s (r : ℤ_[2]))) atTop
        (𝓝 (∫ a : ℤ_[2], v (PadicInt.toZModPow s a) ∂μ))
    simp only [map_natCast, show μ = (dyadicHaarProbability : Measure ℤ_[2]) from rfl,
      dyadicHaar_integral_residue]
    exact radiusAverage_zmod_tendsto (2 ^ s) v
  have hi : dist (∫ a, w a ∂μ) (∫ a, g a ∂μ) ≤ ε / 4 :=
    by
    have hgi : Integrable g μ := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hwi : Integrable w μ := hw.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [dist_comm, Real.dist_eq, ← integral_sub hgi hwi, ← Real.norm_eq_abs]
    simpa [measureReal_def] using
      (norm_integral_le_of_norm_le_const (μ := μ) (f := fun a => g a - w a)
        (Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hs a))
  filter_upwards [Metric.tendsto_nhds.mp hv (ε / 4) (by positivity)] with N hN
  have ha :
    dist (radiusAverage (fun r : ℕ => g (r : ℤ_[2])) N)
        (radiusAverage (fun r : ℕ => w (r : ℤ_[2])) N) ≤
      ε / 4 :=
    by
    rw [Real.dist_eq]
    exact abs_radiusAverage_sub_le (fun r : ℕ => hs (r : ℤ_[2])) N
  apply (dist_triangle4 _ _ _ _).trans_lt
  linarith [ha, hN, hi]

/-- Positive ordinary radii sampled through any continuous two-adic profile converge weakly
to the normalized Haar pushforward of that profile. -/
theorem radiusEmpiricalMeasure_dyadic_tendsto {f : ℤ_[2] → ℝ} (hf : Continuous f) :
    Tendsto (radiusEmpiricalMeasure (fun r => f (r : ℤ_[2]))) atTop
      (𝓝 (dyadicHaarProbability.map f)) :=
  by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  simp only [integral_radiusEmpiricalMeasure, ProbabilityMeasure.toMeasure_map]
  rw [integral_map hf.measurable.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  exact radiusAverage_dyadic_tendsto (φ ∘ f) (φ.continuous.comp hf)

private theorem radiusAverage_tendsto_zero {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (radiusAverage g) atTop (𝓝 0) :=
  by
  have hshift := tendsto_add_atTop_nat 1
  have h := (hg.comp hshift).cesaro.comp hshift
  change
    Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), g (i + 1)) atTop
      (𝓝 0) at h
  exact
    h.congr'
      (Eventually.of_forall fun N => by
        simp only [radiusAverage, Nat.cast_add, Nat.cast_one, div_eq_inv_mul])

/--
An ordinary sequence in the risk interval whose error against a continuous two-adic profile
tends to zero has empirical laws converging weakly to the actual normalized Haar pushforward.
-/
theorem radiusEmpiricalMeasure_tendsto_dyadic {x : ℕ → ℝ} {f : ℤ_[2] → ℝ} (hf : Continuous f)
    (hx : ∀ r, x r ∈ Set.Icc (0 : ℝ) 1) (hfr : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1)
    (h : Tendsto (fun r : ℕ => x r - f (r : ℤ_[2])) atTop (𝓝 0)) :
    Tendsto (radiusEmpiricalMeasure x) atTop (𝓝 (dyadicHaarProbability.map f)) :=
  by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  simp only [integral_radiusEmpiricalMeasure, ProbabilityMeasure.toMeasure_map]
  rw [integral_map hf.measurable.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  have hbase := radiusAverage_dyadic_tendsto (φ ∘ f) (φ.continuous.comp hf)
  have htest : Tendsto (fun r : ℕ => φ (x r) - φ (f (r : ℤ_[2]))) atTop (𝓝 0) :=
    by
    have hu :=
      Metric.uniformContinuousOn_iff.mp
        (isCompact_Icc.uniformContinuousOn_of_continuous φ.continuous.continuousOn :
          UniformContinuousOn φ (Set.Icc (0 : ℝ) 1))
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hδφ⟩ := hu ε hε
    filter_upwards [Metric.tendsto_nhds.mp h δ hδ] with r hr
    simp only [Real.dist_eq, sub_zero] at hr ⊢
    exact hδφ _ (hx r) _ (hfr _) hr
  have herr := radiusAverage_tendsto_zero htest
  have hab :
    (fun N => radiusAverage (φ ∘ x) N - radiusAverage (fun r => φ (f (r : ℤ_[2]))) N) =
      radiusAverage (fun r : ℕ => φ (x r) - φ (f (r : ℤ_[2]))) :=
    by
    funext N
    exact radiusAverage_sub _ _ _
  rw [← hab] at herr
  have hsum := herr.add hbase
  simp only [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun N => ?_)
  exact sub_add_cancel _ _

end U1.N5
