/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.Crossover.LogChainRule
public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import LeanPool.SolaUnique.Library.Positive.WeakHarnack.LogEnergy
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.MeanPoincare

/-!
# Bounded mean oscillation of the logarithm

The logarithmic energy bound and Poincaré's inequality bound the mean
oscillation of `log (v + δ)` on balls.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace PLaplace.Positive

open Set Filter Topology Metric
open scoped Convolution ENNReal

private theorem Z3_radius_identity {n : ℕ} {p A D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ) :
    ρ ^ (p - 1) * (A * ((D / ρ) ^ p * (2 * (9 / 8 * ρ)) ^ n)) =
      A * D ^ p * (9 / 4) ^ n * ρ ^ n / ρ := by
  have hρp : ρ ^ p ≠ 0 := (Real.rpow_pos_of_pos hρ p).ne'
  rw [Real.div_rpow hD.le hρ.le, Real.rpow_sub_one hρ.ne', show 2 * (9 / 8 * ρ) = 9 / 4 * ρ by
    ring, mul_pow]
  field_simp

section Z3MeanOscillationOfLogEnergy

variable (n : ℕ)
    (p : ℝ)
    (κ : ℝ)
    (hp1 : 1 < p)
    (hp0 : 0 < p)
    (hn1 : 1 ≤ n)
    (hn0 : 0 < (n : ℝ))
    (A : ℝ)
    (hA : 0 < A)
    (hZ1 : ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
      (ν : ℝ), 0 < ν → StructureOn Q p ν (κ * ν) b → ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) →
      Fin n → ℝ), IsSupersolution Q p b v G → (∀ᵐ (y : Fin n → ℝ) ∂volume.restrict ↑Q, 0 ≤ v y) →
      ∀ (δ : ℝ), 0 < δ → ∀ (η : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport
      η ⊆ ↑Q → (∀ (x : Fin n → ℝ), 0 ≤ η x) → ∫ (x : Fin n → ℝ) in ↑Q, η x ^ p * (len (G x) / (v x
      + δ)) ^ p ≤ A * ∫ (x : Fin n → ℝ) in ↑Q, (len fun i => (fderiv ℝ η x) (Pi.single i 1)) ^ p)
    (CE : ℝ)
    (hCE : 0 < CE)
    (hE3 : letI : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
      ∀ (x₀ : Fin n → ℝ) (R : ℝ), 0 < R →
      ∀ w : SobolevSpace (euclidBall x₀ R) 1,
        eLpNorm (fun x => w.value x -
            (volume.real (euclidBall x₀ R : Set (Fin n → ℝ)))⁻¹ *
              ∫ y in (euclidBall x₀ R : Set (Fin n → ℝ)), w.value y)
            (ENNReal.ofReal 1) (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal (CE * R) * eLpNorm (⇑w.grad) (ENNReal.ofReal 1)
            (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))))
    (D : ℝ)
    (hD : 0 < D)
    (hcut : ∀ (z : Fin n → ℝ) (ρ : ℝ), 0 < ρ → ∃ η, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ (y :
      Fin n → ℝ), 0 ≤ η y) ∧ (∀ (y : Fin n → ℝ), η y ≤ 1) ∧ (∀ (y : Fin n → ℝ), len (y - z) < ρ →
      η y = 1) ∧ tsupport η ⊆ {y | len (y - z) ≤ 9 / 8 * ρ} ∧ ∀ (y : Fin n → ℝ), (len fun i =>
      (fderiv ℝ η y) (Pi.single i 1)) ≤ D / ρ)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ)
    (ν : ℝ)
    (hν : 0 < ν)
    (hS : StructureOn Ω p ν (κ * ν) b)
    (v : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → Fin n → ℝ)
    (hsup : IsSupersolution Ω p b v G)
    (hv0 : ∀ᵐ (y : Fin n → ℝ) ∂volume.restrict ↑Ω, 0 ≤ v y)
    (δ : ℝ)
    (hδ : 0 < δ)
    (z : Fin n → ℝ)
    (ρ : ℝ)
    (hρ : 0 < ρ)
    (hWm : MeasurableSet (euclidBall z ρ : Set (Fin n → ℝ)))
    (hVΩ : (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ)) ⊆ Ω)
    (hWV : (euclidBall z ρ : Set (Fin n → ℝ)) ⊆ euclidBall z (5 / 4 * ρ))
    [IsFiniteMeasure (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ)))]
    (hv0V : ∀ᵐ (y : Fin n → ℝ) ∂volume.restrict (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ)), 0 ≤
      v y)
    (hv0W : ∀ᵐ (y : Fin n → ℝ) ∂volume.restrict (euclidBall z ρ : Set (Fin n → ℝ)), 0 ≤ v y)
    (hWw : HasWeakGradient (euclidBall z ρ) (fun y => Real.log (v y + δ)) fun y => (v y + δ)⁻¹ • G
      y)
    (hvW1 : Integrable v (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))))
    (hGW1 : Integrable G (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))))
    (hw_int : Integrable (fun y => Real.log (v y + δ)) (volume.restrict (euclidBall z ρ : Set (Fin
      n → ℝ))))
    (hh_nonneg : ∀ (y : Fin n → ℝ), 0 ≤ v y → 0 ≤ len (G y) / (v y + δ))

include n p κ hp1 hp0 hn1 hn0 A hA hZ1 CE hCE hE3 D hD hcut Ω b ν hν hS v G hsup hv0 δ hδ z ρ hρ
  hWm hVΩ hWV hv0V hv0W hWw hvW1 hGW1 hw_int hh_nonneg

private theorem Z3_mean_oscillation_of_log_energy
    (hh_int : Integrable (fun y => len (G y) / (v y + δ)) (volume.restrict (euclidBall z ρ : Set
      (Fin n → ℝ))))
    (hhpV : Integrable (fun y => (len (G y) / (v y + δ)) ^ p) (volume.restrict (euclidBall z (5 /
      4 * ρ) : Set (Fin n → ℝ)))) :
    IntegrableOn (fun y => Real.log (v y + δ)) ((euclidBall z ρ : Set (Fin n → ℝ))) volume ∧ ⨍ (y
      : Fin n → ℝ) in
      (euclidBall z ρ : Set (Fin n → ℝ)), |Real.log (v y + δ) - ⨍ (w : Fin n → ℝ) in (euclidBall z
        ρ : Set (Fin n → ℝ)), Real.log (v
      w + δ)| ≤ CE * (2 ^ n + A * D ^ p * (9 / 4) ^ n) * (↑n / 2) ^ n := by
  let : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨η, hη, hηc, hη0, hη1, hηW, hηs, hηd⟩ := hcut z ρ hρ
  have hηV : tsupport η ⊆ (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ)) := hηs.trans
    fun y hy => by
      have h : len (y - z) ≤ 9 / 8 * ρ := hy
      change len (y - z) < 5 / 4 * ρ
      linarith
  have hηΩ : tsupport η ⊆ Ω := hηV.trans hVΩ
  have hZ := hZ1 Ω b ν hν hS v G hsup hv0 δ hδ η hη hηc hηΩ hη0
  have hηhV : Integrable (fun y => η y ^ p * (len (G y) / (v y + δ)) ^ p)
      (volume.restrict (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ))) :=
    hhpV.mono' ((hη.continuous.rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable.mul
      hhpV.aestronglyMeasurable)
      (by
        filter_upwards [hv0V] with y hy0
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hη0 y) p)
          (Real.rpow_nonneg (hh_nonneg y hy0) p))]
        calc η y ^ p * (len (G y) / (v y + δ)) ^ p ≤ 1 * (len (G y) / (v y + δ)) ^ p :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_one (hη0 y) (hη1 y) hp0.le)
                (Real.rpow_nonneg (hh_nonneg y hy0) p)
          _ = (len (G y) / (v y + δ)) ^ p := one_mul _)
  have hDcont : Continuous fun y => len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p :=
    (PLaplace.continuous_len.comp (continuous_pi fun i =>
      (hη.continuous_fderiv (by simp)).clm_apply continuous_const)).rpow_const
      fun _ => Or.inr hp0.le
  have hKc : tsupport η ⊆ closedBall z (9 / 8 * ρ) := hηs.trans fun y hy => by
    rw [mem_closedBall, dist_eq_norm]
    exact (PLaplace.norm_le_len _).trans hy
  have hDzero : ∀ y, y ∉ tsupport η → len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p = 0 :=
    fun y hy => by
      have h0 : fderiv ℝ η y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hy (tsupport_fderiv_subset ℝ h)
      simp [h0, len, dot, Real.zero_rpow hp0.ne']
  have hDsupp : HasCompactSupport fun y => len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p := by
    refine (hηc.fderiv ℝ).mono fun x hx h0 => hx ?_
    simp [h0, len, dot, Real.zero_rpow hp0.ne']
  have hDint := hDcont.integrable_of_hasCompactSupport (μ := volume) hDsupp
  have hcst : Integrable ((closedBall z (9 / 8 * ρ)).indicator fun _ => (D / ρ) ^ p) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hDbound : ∫ y in (Ω : Set (Fin n → ℝ)), len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p ≤
      (D / ρ) ^ p * (2 * (9 / 8 * ρ)) ^ n := by
    calc ∫ y in (Ω : Set (Fin n → ℝ)), len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p
        ≤ ∫ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ^ p :=
          setIntegral_le_integral hDint
            (ae_of_all _ fun y => Real.rpow_nonneg (PLaplace.len_nonneg _) p)
      _ ≤ ∫ y, (closedBall z (9 / 8 * ρ)).indicator (fun _ => (D / ρ) ^ p) y :=
          integral_mono hDint hcst fun y => by
            by_cases hy : y ∈ closedBall z (9 / 8 * ρ)
            · rw [Set.indicator_of_mem hy]
              exact Real.rpow_le_rpow (PLaplace.len_nonneg _) (hηd y) hp0.le
            · rw [Set.indicator_of_notMem hy, hDzero y fun h => hy (hKc h)]
      _ = (D / ρ) ^ p * (2 * (9 / 8 * ρ)) ^ n := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def,
            Real.volume_pi_closedBall z (by positivity), Fintype.card_fin,
            ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hIp : ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), (len (G y) / (v y + δ)) ^ p ≤
      A * ((D / ρ) ^ p * (2 * (9 / 8 * ρ)) ^ n) := by
    have e1 : ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), (len (G y) / (v y + δ)) ^ p =
        ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), η y ^ p * (len (G y) / (v y + δ)) ^ p :=
      setIntegral_congr_fun hWm fun y hy => by
        rw [hηW y hy, Real.one_rpow, one_mul]
    have e2 : ∫ y in (Ω : Set (Fin n → ℝ)), η y ^ p * (len (G y) / (v y + δ)) ^ p =
        ∫ y in (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ)),
          η y ^ p * (len (G y) / (v y + δ)) ^ p :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hVΩ fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hy.2 (hηV h)), Real.zero_rpow hp0.ne',
          zero_mul]
    have i1 : ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), η y ^ p * (len (G y) / (v y + δ)) ^ p ≤
        ∫ y in (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ)),
          η y ^ p * (len (G y) / (v y + δ)) ^ p :=
      setIntegral_mono_set hηhV
        (by
          filter_upwards [hv0V] with y hy0
          exact mul_nonneg (Real.rpow_nonneg (hη0 y) p) (Real.rpow_nonneg (hh_nonneg y hy0) p))
        (ae_of_all _ hWV)
    rw [e1]
    calc _ ≤ _ := i1
      _ = _ := e2.symm
      _ ≤ _ := hZ
      _ ≤ _ := mul_le_mul_of_nonneg_left hDbound hA.le
  have hIh : ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), len (G y) / (v y + δ) ≤
      ρ⁻¹ * volume.real (euclidBall z ρ : Set (Fin n → ℝ)) +
        ρ ^ (p - 1) * ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), (len (G y) / (v y + δ)) ^ p := by
    have hhpW : Integrable (fun y => (len (G y) / (v y + δ)) ^ p)
        (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) :=
      hhpV.mono_measure (Measure.restrict_mono hWV le_rfl)
    have hdom : Integrable (fun y => ρ⁻¹ + ρ ^ (p - 1) * (len (G y) / (v y + δ)) ^ p)
        (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) :=
      (integrable_const _).add (hhpW.const_mul _)
    have h := integral_mono_ae hh_int hdom
      (by
        filter_upwards [hv0W] with y hy0
        exact Z3_le_inv_add_rpow hp1.le hρ (hh_nonneg y hy0))
    rw [integral_add (integrable_const _) (hhpW.const_mul _), integral_const_mul,
      setIntegral_const, smul_eq_mul] at h
    linarith
  -- the Sobolev element and the mean Poincaré inequality
  have hGw_norm : ∀ y, 0 ≤ v y →
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((v y + δ)⁻¹ • G y)‖ = len (G y) / (v y + δ) :=
    fun y hy0 => by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith)),
        ← Z3_len_eq_norm, inv_mul_eq_div]
  have hGw_int : Integrable (fun y => (EuclideanSpace.equiv (Fin n) ℝ).symm ((v y + δ)⁻¹ • G y))
      (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) := by
    refine hh_int.mono' ((EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_aestronglyMeasurable
      (((hvW1.aemeasurable.add_const δ).inv).aestronglyMeasurable.smul
        hGW1.aestronglyMeasurable)) ?_
    filter_upwards [hv0W] with y hy0
    rw [hGw_norm y hy0]
  obtain ⟨wS, hwSv, hwSg⟩ := Z3_exists_sobolev (Ω := euclidBall z ρ) (s := 1)
    (u := fun y => Real.log (v y + δ))
    (g := fun y => (EuclideanSpace.equiv (Fin n) ℝ).symm ((v y + δ)⁻¹ • G y))
    (by rw [ENNReal.ofReal_one]; exact memLp_one_iff_integrable.2 hw_int)
    (by rw [ENNReal.ofReal_one]; exact memLp_one_iff_integrable.2 hGw_int)
    (Z3_hasWeakGradient_congr hWw (ae_of_all _ fun y => rfl)
      (ae_of_all _ fun y => by
        funext i
        simp))
  have hE := hE3 z ρ hρ wS
  have hint_eq : ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), wS.value y =
      ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), Real.log (v y + δ) := integral_congr_ae hwSv
  have hwc : Integrable (fun y => Real.log (v y + δ) -
      (volume.real (euclidBall z ρ : Set (Fin n → ℝ)))⁻¹ *
        ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), Real.log (v y + δ))
      (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) := hw_int.sub (integrable_const _)
  have hL1 : eLpNorm (fun x => wS.value x - (volume.real (euclidBall z ρ : Set (Fin n → ℝ)))⁻¹ *
        ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), Real.log (v y + δ)) (ENNReal.ofReal 1)
        (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) =
      eLpNorm (fun x => Real.log (v x + δ) - (volume.real (euclidBall z ρ : Set (Fin n → ℝ)))⁻¹ *
        ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), Real.log (v y + δ)) (ENNReal.ofReal 1)
        (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) :=
    eLpNorm_congr_ae (by
      filter_upwards [hwSv] with y hy
      rw [hy])
  rw [hint_eq, hL1, eLpNorm_congr_ae hwSg, ENNReal.ofReal_one,
    eLpNorm_one_eq_lintegral_eNorm hwc.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm hGw_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hwc,
    ← ofReal_integral_norm_eq_lintegral_eNorm hGw_int,
    ← ENNReal.ofReal_mul (by positivity)] at hE
  have hE' := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (integral_nonneg fun y => norm_nonneg _))).1 hE
  have hnormeq : ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)),
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((v y + δ)⁻¹ • G y)‖ =
      ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), len (G y) / (v y + δ) :=
    integral_congr_ae (by
      filter_upwards [hv0W] with y hy0
      exact hGw_norm y hy0)
  rw [hnormeq] at hE'
  -- the arithmetic
  have hVW_le := PLaplace.real_volume_euclidBall_le z hρ
  have hVW_ge := PLaplace.real_volume_euclidBall_ge hn1 z hρ
  have hV0 : 0 < (2 * (ρ / n)) ^ n := by positivity
  have hkey := Z3_radius_identity (n := n) (p := p) (A := A) hD hρ
  have hI1 : ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)),
      ‖Real.log (v y + δ) - (volume.real (euclidBall z ρ : Set (Fin n → ℝ)))⁻¹ *
        ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), Real.log (v y + δ)‖ ≤
      CE * (2 ^ n + A * D ^ p * (9 / 4) ^ n) * ρ ^ n := by
    have h1 : ρ ^ (p - 1) * ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)),
        (len (G y) / (v y + δ)) ^ p ≤
        ρ ^ (p - 1) * (A * ((D / ρ) ^ p * (2 * (9 / 8 * ρ)) ^ n)) :=
      mul_le_mul_of_nonneg_left hIp (by positivity)
    have h2 : ρ⁻¹ * volume.real (euclidBall z ρ : Set (Fin n → ℝ)) ≤ ρ⁻¹ * (2 * ρ) ^ n :=
      mul_le_mul_of_nonneg_left hVW_le (by positivity)
    calc _ ≤ CE * ρ * ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), len (G y) / (v y + δ) := hE'
      _ ≤ CE * ρ * (ρ⁻¹ * (2 * ρ) ^ n + A * D ^ p * (9 / 4) ^ n * ρ ^ n / ρ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = CE * (2 ^ n + A * D ^ p * (9 / 4) ^ n) * ρ ^ n := by
          rw [mul_pow]
          field_simp
  refine ⟨hw_int, ?_⟩
  simp only [setAverage_eq, smul_eq_mul]
  calc (volume.real (euclidBall z ρ : Set (Fin n → ℝ)))⁻¹ *
        ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)),
          |Real.log (v y + δ) - (volume.real (euclidBall z ρ : Set (Fin n → ℝ)))⁻¹ *
            ∫ y in (euclidBall z ρ : Set (Fin n → ℝ)), Real.log (v y + δ)|
      ≤ ((2 * (ρ / n)) ^ n)⁻¹ * (CE * (2 ^ n + A * D ^ p * (9 / 4) ^ n) * ρ ^ n) :=
        mul_le_mul (inv_anti₀ hV0 hVW_ge) hI1 (integral_nonneg fun y => abs_nonneg _)
          (by positivity)
    _ = CE * (2 ^ n + A * D ^ p * (9 / 4) ^ n) * ((n : ℝ) / 2) ^ n := by
        have hρne := hρ.ne'
        have hnne := hn0.ne'
        have h : (2 * (ρ / n)) * ((n : ℝ) / 2) = ρ := by field_simp
        calc ((2 * (ρ / n)) ^ n)⁻¹ * (CE * (2 ^ n + A * D ^ p * (9 / 4) ^ n) * ρ ^ n)
            = ((2 * (ρ / n)) ^ n)⁻¹ * (CE * (2 ^ n + A * D ^ p * (9 / 4) ^ n) *
                ((2 * (ρ / n)) * ((n : ℝ) / 2)) ^ n) := by rw [h]
          _ = CE * (2 ^ n + A * D ^ p * (9 / 4) ^ n) * ((n : ℝ) / 2) ^ n *
                (((2 * (ρ / n)) ^ n)⁻¹ * (2 * (ρ / n)) ^ n) := by
              rw [mul_pow (2 * (ρ / n)) ((n : ℝ) / 2) n]
              ring
          _ = _ := by rw [inv_mul_cancel₀ hV0.ne', mul_one]

end Z3MeanOscillationOfLogEnergy

/-- The logarithm `w = log (v + δ)` of a nonnegative supersolution has bounded mean oscillation
on every Euclidean ball `B(z, ρ)` whose closed `5/4`-enlargement lies in `Ω`: the logarithmic
Caccioppoli estimate with a cutoff between `B(z, ρ)` and `B(z, 9ρ/8)` bounds
`∫_{B(z,ρ)} |∇w|^p ≲ ρ^(n-p)`, the chain rule `Z3_chain` makes `w` a Sobolev function on
`B(z, ρ)`, and the mean Poincaré inequality with exponent `1` and the bound
`t ≤ ρ⁻¹ + ρ^(p-1) t^p` give `⨍_{B(z,ρ)} |w - w_{B(z,ρ)}| ≤ M(n, p, κ)`. -/
theorem Z3_bmo (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ)) (hκ : 1 ≤ κ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (Ω : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Ω p ν (κ * ν) b →
      ∀ (v : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)), IsSupersolution Ω p b v G →
      (∀ᵐ y ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ v y) →
      ∀ δ : ℝ, 0 < δ → ∀ (z : Fin n → ℝ) (ρ : ℝ), 0 < ρ →
        {y | len (y - z) ≤ 5 / 4 * ρ} ⊆ (Ω : Set (Fin n → ℝ)) →
        IntegrableOn (fun y => Real.log (v y + δ)) (euclidBall z ρ : Set (Fin n → ℝ)) ∧
        ⨍ y in (euclidBall z ρ : Set (Fin n → ℝ)),
          |Real.log (v y + δ) - ⨍ w in (euclidBall z ρ : Set (Fin n → ℝ)), Real.log (v w + δ)|
            ≤ M := by
  obtain ⟨hp2, hpn⟩ := hp
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hn1 : 1 ≤ n := by
    have h : (1 : ℝ) < n := by linarith
    exact_mod_cast h.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨A, hA, hZ1⟩ := log_energy_le n p κ ⟨hp2, hpn⟩ hκ
  have : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩
  obtain ⟨CE, hCE, hE3⟩ := poincare_ball_mean hn1 (1 : ℝ)
  obtain ⟨D, hD, hcut⟩ := Z3_cutoff (n := n)
  refine ⟨CE * (2 ^ n + A * D ^ p * (9 / 4) ^ n) * ((n : ℝ) / 2) ^ n, by positivity, ?_⟩
  intro Ω b ν hν hS v G hsup hv0 δ hδ z ρ hρ hzΩ
  -- the balls `W = B(z, ρ) ⊆ V = B(z, 5ρ/4)`
  have hWm : MeasurableSet (euclidBall z ρ : Set (Fin n → ℝ)) :=
    (euclidBall z ρ).isOpen.measurableSet
  have hVm : MeasurableSet (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ)) :=
    (euclidBall z _).isOpen.measurableSet
  have hVcl : closure (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ)) ⊆ Ω :=
    (Z3_closure_euclidBall_subset z _).trans hzΩ
  have hVc := Z3_isCompact_closure_euclidBall z (5 / 4 * ρ)
  have hVΩ : (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ)) ⊆ Ω := subset_closure.trans hVcl
  have hWV : (euclidBall z ρ : Set (Fin n → ℝ)) ⊆ euclidBall z (5 / 4 * ρ) := fun y hy => by
    have h : len (y - z) < ρ := hy
    change len (y - z) < 5 / 4 * ρ
    linarith
  have hWΩ := hWV.trans hVΩ
  obtain ⟨hp1', ⟨hvL, hGL, hWG⟩, -⟩ := id hsup
  have hvV := hvL _ hVc hVcl
  have hGV := hGL _ hVc hVcl
  have : IsFiniteMeasure (volume.restrict (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 (PLaplace.volume_euclidBall_lt_top z (by positivity)).ne
  have : IsFiniteMeasure (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 (PLaplace.volume_euclidBall_lt_top z hρ).ne
  have hpge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp1.le
  have hvV1 : Integrable v (volume.restrict (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ))) :=
    memLp_one_iff_integrable.1 (hvV.mono_exponent hpge)
  have hGV1 : Integrable G (volume.restrict (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ))) :=
    memLp_one_iff_integrable.1 (hGV.mono_exponent hpge)
  have hv0V : ∀ᵐ y ∂(volume.restrict (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ))), 0 ≤ v y :=
    ae_restrict_of_ae_restrict_of_subset hVΩ hv0
  have hv0W : ∀ᵐ y ∂(volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))), 0 ≤ v y :=
    ae_restrict_of_ae_restrict_of_subset hWΩ hv0
  -- the chain rule on `W`
  have hchain := Z3_chain (V := euclidBall z (5 / 4 * ρ)) (W := euclidBall z ρ)
    (f := (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ)).indicator fun y => max (v y) 0)
    (g := (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ)).indicator G)
    (fun y => Set.indicator_nonneg (fun y _ => le_max_right (v y) 0) y)
    ((integrable_indicator_iff hVm).2 hvV1.pos_part)
    ((integrable_indicator_iff hVm).2 hGV1)
    (fun y hy => Set.indicator_of_notMem hy _)
    (fun y hy => Set.indicator_of_notMem hy _)
    (Z3_hasWeakGradient_congr (PLaplace.hasWeakGradient_mono hWG hVΩ)
      (by
        filter_upwards [ae_restrict_mem hVm, hv0V] with y hy hy0
        simp only [Set.indicator_of_mem hy, max_eq_left hy0])
      (by
        filter_upwards [ae_restrict_mem hVm] with y hy
        simp only [Set.indicator_of_mem hy]))
    (d := ρ / (4 * n)) (by positivity) (fun y hy y' hy' => by
      rw [mem_closedBall, dist_eq_norm] at hy'
      have h0 : len (y - z) < ρ := hy
      have h1 : len (y' - y) ≤ n * (ρ / (4 * n)) :=
        (PLaplace.len_le _).trans (mul_le_mul_of_nonneg_left hy' hn0.le)
      have h2 : (n : ℝ) * (ρ / (4 * n)) = ρ / 4 := by
        field_simp
      have h3 := PLaplace.len_sub_le y' y z
      change len (y' - z) < 5 / 4 * ρ
      linarith) hδ
  have hWw : HasWeakGradient (euclidBall z ρ) (fun y => Real.log (v y + δ))
      (fun y => (v y + δ)⁻¹ • G y) :=
    Z3_hasWeakGradient_congr hchain
      (by
        filter_upwards [ae_restrict_mem hWm, hv0W] with y hy hy0
        simp only [Set.indicator_of_mem (hWV hy), max_eq_left hy0])
      (by
        filter_upwards [ae_restrict_mem hWm, hv0W] with y hy hy0
        simp only [Set.indicator_of_mem (hWV hy), max_eq_left hy0])
  -- integrability on `W`
  have hvW1 : Integrable v (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) :=
    hvV1.mono_measure (Measure.restrict_mono hWV le_rfl)
  have hGW1 : Integrable G (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) :=
    hGV1.mono_measure (Measure.restrict_mono hWV le_rfl)
  have hw_int : Integrable (fun y => Real.log (v y + δ))
      (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) := by
    have hdom : Integrable (fun y => |Real.log δ| + δ⁻¹ * v y)
        (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) :=
      (integrable_const _).add (hvW1.const_mul _)
    refine hdom.mono' (Real.measurable_log.comp_aemeasurable
      (hvW1.aemeasurable.add_const δ)).aestronglyMeasurable ?_
    filter_upwards [hv0W] with y hy0
    rw [Real.norm_eq_abs]
    exact Z3_abs_log_le hy0 hδ
  have hlenG : ∀ y, 0 ≤ v y → len (G y) / (v y + δ) ≤ n / δ * ‖G y‖ := fun y hy0 => by
    calc len (G y) / (v y + δ) ≤ len (G y) / δ :=
          div_le_div_of_nonneg_left (PLaplace.len_nonneg _) hδ (by linarith)
      _ ≤ n * ‖G y‖ / δ := div_le_div_of_nonneg_right (PLaplace.len_le _) hδ.le
      _ = n / δ * ‖G y‖ := by ring
  have hh_nonneg : ∀ y, 0 ≤ v y → 0 ≤ len (G y) / (v y + δ) := fun y hy0 =>
    div_nonneg (PLaplace.len_nonneg _) (by linarith)
  have hhm : ∀ μ : Measure (Fin n → ℝ), AEMeasurable v μ → AEStronglyMeasurable G μ →
      AEStronglyMeasurable (fun y => len (G y) / (v y + δ)) μ := fun μ hv hG =>
    ((PLaplace.continuous_len.comp_aestronglyMeasurable hG).aemeasurable.div
      (hv.add_const δ)).aestronglyMeasurable
  have hh_int : Integrable (fun y => len (G y) / (v y + δ))
      (volume.restrict (euclidBall z ρ : Set (Fin n → ℝ))) :=
    (hGW1.norm.const_mul ((n : ℝ) / δ)).mono'
      (hhm _ hvW1.aemeasurable hGW1.aestronglyMeasurable)
      (by
        filter_upwards [hv0W] with y hy0
        rw [Real.norm_of_nonneg (hh_nonneg y hy0)]
        exact hlenG y hy0)
  have hGp : Integrable (fun y => ‖G y‖ ^ p)
      (volume.restrict (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ))) := by
    have h := hGV.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hhpV : Integrable (fun y => (len (G y) / (v y + δ)) ^ p)
      (volume.restrict (euclidBall z (5 / 4 * ρ) : Set (Fin n → ℝ))) :=
    (hGp.const_mul (((n : ℝ) / δ) ^ p)).mono'
      ((hhm _ hvV1.aemeasurable hGV1.aestronglyMeasurable).aemeasurable.pow_const
        p).aestronglyMeasurable
      (by
        filter_upwards [hv0V] with y hy0
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hh_nonneg y hy0) p),
          ← Real.mul_rpow (by positivity) (norm_nonneg _)]
        exact Real.rpow_le_rpow (hh_nonneg y hy0) (hlenG y hy0) hp0.le)
  -- the logarithmic Caccioppoli estimate with the cutoff
  exact @Z3_mean_oscillation_of_log_energy n p κ hp1 hp0 hn1 hn0 A hA hZ1 CE hCE
    hE3 D hD hcut Ω b ν hν hS v G hsup hv0 δ hδ z ρ hρ hWm hVΩ hWV inferInstance hv0V hv0W hWw
    hvW1 hGW1 hw_int hh_nonneg hh_int hhpV

end PLaplace.Positive

end
