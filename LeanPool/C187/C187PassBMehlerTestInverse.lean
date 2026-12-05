/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PassBMehlerRoughWeak
public import LeanPool.C187.C187PassBResponseInverse
public import LeanPool.C187.C187KatoMehlerControl
public import LeanPool.C187.C187KatoLocalMass
public import Mathlib.Analysis.Distribution.Distribution

import Mathlib.Tactic

/-! The exact Pass B time inversion on canonical compact Lebesgue tests. -/

@[expose] public section

namespace C187.PassB.ResponseTimeWeight

open Filter MeasureTheory Set
open Mehler
open scoped ContDiff Distributions ENNReal Topology

noncomputable section

/-- The canonical smooth compact test space on the whole displacement plane. -/
abbrev SpatialTest := 𝓓((⊤ : TopologicalSpace.Opens KatoPlane), ℝ)

/-- Differentiate a compact smooth test in the first displacement coordinate. -/
def spatialDx : SpatialTest →L[ℝ] SpatialTest :=
  TestFunction.lineDerivCLM ℝ (1, 0)

/-- Differentiate a compact smooth test in the second displacement coordinate. -/
def spatialDy : SpatialTest →L[ℝ] SpatialTest :=
  TestFunction.lineDerivCLM ℝ (0, 1)

/-- Multiply a compact smooth test by the first displacement coordinate. -/
def timesX : SpatialTest →L[ℝ] SpatialTest :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ)
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : KatoPlane → ℝ))

/-- Multiply a compact smooth test by the second displacement coordinate. -/
def timesY : SpatialTest →L[ℝ] SpatialTest :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ)
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : KatoPlane → ℝ))

private theorem spatialDx_coe (φ : SpatialTest) : ⇑(spatialDx φ) = testDx φ := by
  funext p
  have hφ : Differentiable ℝ (φ : KatoPlane → ℝ) := φ.contDiff.differentiable (by simp)
  have hp : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  unfold spatialDx
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp), (hφ p).lineDeriv_eq_fderiv]
  exact (((hφ p).hasFDerivAt).comp_hasDerivAt p.1 hp).deriv.symm

private theorem spatialDy_coe (φ : SpatialTest) : ⇑(spatialDy φ) = testDy φ := by
  funext p
  have hφ : Differentiable ℝ (φ : KatoPlane → ℝ) := φ.contDiff.differentiable (by simp)
  have hp : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  unfold spatialDy
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp), (hφ p).lineDeriv_eq_fderiv]
  exact (((hφ p).hasFDerivAt).comp_hasDerivAt p.2 hp).deriv.symm

/-- The actual Lebesgue adjoint of Eq. (22), assembled on compact smooth tests
from the canonical directional derivatives and coordinate multiplication. -/
def spatialTestAdjoint (ωx ωy : ℝ) : SpatialTest →ₗ[ℝ] SpatialTest :=
  spatialDx.toLinearMap.comp spatialDx.toLinearMap +
    spatialDy.toLinearMap.comp spatialDy.toLinearMap
    + ωx • (timesX.toLinearMap.comp spatialDx.toLinearMap)
    + ωy • (timesY.toLinearMap.comp spatialDy.toLinearMap)
    + (ωx + ωy) • LinearMap.id

theorem spatialTestAdjoint_coe (ωx ωy : ℝ) (φ : SpatialTest) :
    ⇑(spatialTestAdjoint ωx ωy φ) = compactTestAdjoint ωx ωy φ := by
  funext p
  change (spatialDx (spatialDx φ) p + spatialDy (spatialDy φ) p
    + ωx * timesX (spatialDx φ) p + ωy * timesY (spatialDy φ) p + (ωx + ωy) * φ p) = _
  unfold timesX timesY compactTestAdjoint
  simp only [TestFunction.bilinLeftCLM_apply, ContinuousLinearMap.mul_apply',
    spatialDx_coe, spatialDy_coe]
  ring

/-- The literal kernel at positive time with the original measurable datum
as the zero-time value. Only the positive side and the value at zero enter
the time inversion. -/
def spatialOrbit (ωx ωy : ℝ) (w : KatoPlane → ℝ) (t : ℝ) : KatoPlane → ℝ :=
  if 0 < t then fun p => applyKernel ωx ωy w t p.1 p.2 else w

private theorem measurable_spatialOrbit (ωx ωy t : ℝ) {w : KatoPlane → ℝ} (hw : Measurable w) :
    Measurable (spatialOrbit ωx ωy w t) := by
  unfold spatialOrbit
  split_ifs with ht
  · have hm : Measurable (fun p : KatoPlane × KatoPlane =>
        kernel ωx ωy t p.1.1 p.1.2 p.2.1 p.2.2 * w p.2) := by
      unfold kernel axis density
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · exact hw

private theorem locallyIntegrable_spatialOrbit {ωx ωy : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (t : ℝ) :
    LocallyIntegrable (spatialOrbit ωx ωy w t) volume := by
  by_cases ht : 0 < t
  · obtain ⟨B, hB, hbound⟩ := uniform_mehler_pairAverage_at_positive_times hw hKato hx hy ht
    refine (locallyIntegrable_const B.toReal).mono
      (measurable_spatialOrbit ωx ωy t hw).aestronglyMeasurable (ae_of_all _ ?_)
    intro a
    rw [spatialOrbit, ite_eq_left ht, Real.norm_of_nonneg ENNReal.toReal_nonneg, applyKernel]
    apply (norm_integral_le_lintegral_norm _).trans
    apply ENNReal.toReal_mono hB.ne
    calc
      _ = ∫⁻ b, ENNReal.ofReal (kernel ωx ωy t a.1 a.2 b.1 b.2) * ENNReal.ofReal |w b| := by
        apply lintegral_congr
        intro b
        have hk : 0 ≤ kernel ωx ωy t a.1 a.2 b.1 b.2 := by
          unfold kernel axis density
          positivity
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk, ENNReal.ofReal_mul hk]
      _ ≤ B := hbound t le_rfl a
  · rw [spatialOrbit, ite_eq_right ht]
    exact (locallyIntegrable_and_uniformUnitMass_of_planarKato hw hKato).1

/-- The literal orbit paired with all compact smooth Lebesgue tests. -/
def spatialOrbitPairing (ωx ωy : ℝ) (w : KatoPlane → ℝ) :
    SpatialTest →ₗ[ℝ] (ℝ → ℝ) :=
  LinearMap.pi fun t =>
    (Distribution.ofFun ⊤ (spatialOrbit ωx ωy w t) volume ⊤).toLinearMap

theorem spatialOrbitPairing_eval {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (φ : SpatialTest) (t : ℝ) :
    spatialOrbitPairing ωx ωy w φ t = ∫ p, spatialOrbit ωx ωy w t p * φ p := by
  have hOn : LocallyIntegrableOn (spatialOrbit ωx ωy w t)
      (⊤ : TopologicalSpace.Opens KatoPlane) volume :=
    (locallyIntegrable_spatialOrbit hx hy hw hKato t).locallyIntegrableOn _
  change Distribution.ofFun ⊤ (spatialOrbit ωx ωy w t) volume ⊤ φ = _
  rw [Distribution.ofFun_apply hOn]
  simp only [smul_eq_mul, mul_comm]

private theorem spatialOrbitPairing_pos {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (φ : SpatialTest) :
    spatialOrbitPairing ωx ωy w φ t = ∫ p, applyKernel ωx ωy w t p.1 p.2 * φ p := by
  rw [spatialOrbitPairing_eval hx hy hw hKato φ t, spatialOrbit, ite_eq_left ht]

private theorem spatialOrbitPairing_zero {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (φ : SpatialTest) :
    spatialOrbitPairing ωx ωy w φ 0 = ∫ p, w p * φ p := by
  rw [spatialOrbitPairing_eval hx hy hw hKato φ 0, spatialOrbit, ite_eq_right (lt_irrefl 0)]

private theorem spatialOrbitPairing_deriv {ωx ωy t : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (ht : 0 < t) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (φ : SpatialTest) :
    HasDerivAt (spatialOrbitPairing ωx ωy w φ)
      (spatialOrbitPairing ωx ωy w (spatialTestAdjoint ωx ωy φ) t) t := by
  rw [spatialOrbitPairing_pos hx hy ht hw hKato, spatialTestAdjoint_coe]
  apply (hasDerivAt_compactTest_of_kato hx hy ht hw hKato φ.contDiff
    φ.hasCompactSupport).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  exact spatialOrbitPairing_pos hx hy hτ hw hKato φ

private theorem spatialOrbitPairing_tendsto_zeroTime {ωx ωy : ℝ} (hx : 0 < ωx)
    (hy : 0 < ωy) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (φ : SpatialTest) :
    Tendsto (spatialOrbitPairing ωx ωy w φ) (𝓝[>] (0 : ℝ))
      (𝓝 (spatialOrbitPairing ωx ωy w φ 0)) := by
  rw [spatialOrbitPairing_zero hx hy hw hKato]
  refine Tendsto.congr' ?_
    (tendsto_applyKernel_compact_test_of_kato hx hy hw hKato φ.continuous φ.hasCompactSupport)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  exact (spatialOrbitPairing_pos hx hy ht hw hKato φ).symm

private theorem spatialOrbitPairing_uniform_bound {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) (φ : SpatialTest) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t > 0, ‖spatialOrbitPairing ωx ωy w φ t‖ ≤ B := by
  let ρ := invariantWeight ωx ωy
  let c : KatoPlane → ℝ := fun p => ρ p * w p
  let ψ : KatoPlane → ℝ := fun p => φ p / ρ p
  have hr (p : KatoPlane) : 0 < ρ p := Real.exp_pos _
  have hψ : Continuous ψ := φ.continuous.div (by unfold ρ invariantWeight; fun_prop)
    (fun p => (hr p).ne')
  have hψc : HasCompactSupport ψ := by
    have he : ψ = (φ : KatoPlane → ℝ) * fun p => (ρ p)⁻¹ := by
      funext p
      exact div_eq_mul_inv _ _
    rw [he]
    exact φ.hasCompactSupport.mul_right
  have hprod (p : KatoPlane) : ρ p * ψ p = φ p := by
    dsimp [ψ]
    rw [mul_comm, div_mul_cancel₀ _ (hr p).ne']
  have hi : Integrable c := integrable_invariantWeight_mul_of_kato hx hy hw hKato
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψc
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  refine ⟨∫ p, M * ‖c p‖, integral_nonneg (fun p => mul_nonneg hM0 (norm_nonneg (c p))),
    fun t ht => ?_⟩
  have hq : spatialOrbitPairing ωx ωy w φ t =
      ∫ p, applyKernel ωx ωy ψ t p.1 p.2 * c p := by
    calc
      _ = ∫ p, applyKernel ωx ωy w t p.1 p.2 * φ p :=
        spatialOrbitPairing_pos hx hy ht hw hKato φ
      _ = ∫ p, applyKernel ωx ωy w t p.1 p.2 * (ρ p * ψ p) := by
        simp only [hprod]
      _ = _ := applyKernel_pairing_swap hx hy ht hw hψ.measurable hM hi
  rw [hq]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul M) (ae_of_all _ ?_)
  intro p
  change ‖applyKernel ωx ωy ψ t p.1 p.2 * c p‖ ≤ M * ‖c p‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_applyKernel_le hx hy ht hψ.measurable hM p) (norm_nonneg _)

private theorem relativeHeat_lintegral_eq_one (a : KatoPlane) {s : ℝ} (hs : 0 < s) :
    (∫⁻ z : KatoPlane, relativeHeat s (a - z)) = 1 := by
  calc
    _ = (volume.withDensity (fun z => relativeHeat s (a - z))) univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    _ = (planeGaussian a (s.toNNReal + s.toNNReal)) univ := by
      rw [planeGaussian_relativeHeat a hs]
    _ = 1 := by
      have : IsProbabilityMeasure (planeGaussian a (s.toNNReal + s.toNNReal)) := by
        unfold planeGaussian
        infer_instance
      exact measure_univ

/-- Uniform boundedness gives the printed absolute planar Kato condition.
In particular this covers each bounded mixed derivative of a smooth mollification. -/
theorem tendsto_planarKato_of_bounded {w : KatoPlane → ℝ} {M : ℝ}
    (hM : ∀ a, ‖w a‖ ≤ M) :
    Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let B := ENNReal.ofReal M
  have H (s : ℝ) (hs : 0 < s) (a : KatoPlane) : pairHeatAverage w s a ≤ B := by
    have hm : Measurable (fun z : KatoPlane => relativeHeat s (a - z)) := by
      unfold relativeHeat
      fun_prop
    calc
      _ ≤ ∫⁻ z : KatoPlane, relativeHeat s (a - z) * B := by
        apply lintegral_mono
        intro z
        change relativeHeat s (a - z) * ENNReal.ofReal |w z| ≤ relativeHeat s (a - z) * B
        apply mul_le_mul_right
        exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hM z)
      _ = B := by rw [lintegral_mul_const B hm, relativeHeat_lintegral_eq_one a hs, one_mul]
  have hb (T : ℝ) : planarKato w T ≤ B * ENNReal.ofReal T := by
    apply iSup_le
    intro a
    calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) T, B :=
        setLIntegral_mono' measurableSet_Ioc (fun s hs => H s hs.1 a)
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  have hlim : Tendsto (fun T : ℝ => B * ENNReal.ofReal T) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := (ENNReal.continuous_const_mul (a := B) ENNReal.ofReal_ne_top).comp
      ENNReal.continuous_ofReal
    have H := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    change Tendsto (fun T : ℝ => B * ENNReal.ofReal T) (𝓝[>] (0 : ℝ))
      (𝓝 (B * ENNReal.ofReal 0)) at H
    simpa only [ENNReal.ofReal_zero, mul_zero] using H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall hb)

/-- Exact weak time inversion for the literal Mehler orbit on the whole
plane. The finite adjoint product acts on canonical compact smooth tests,
and the initial pairing contains the original measurable global-Kato datum. -/
theorem weightedResponse_inverse_spatialOrbit {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ) (k : ℕ) {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (φ : SpatialTest) :
    weightedResponse ωx δ k
      (spatialOrbitPairing ωx ωy w (dualFactors ωx δ (spatialTestAdjoint ωx ωy) (k + 1) φ)) =
      (k.factorial : ℝ) * ∫ p, w p * φ p := by
  rw [← spatialOrbitPairing_zero hx hy hw hKato φ]
  exact weightedResponse_inverse_of_bounded_pairing hx hδ k (spatialTestAdjoint ωx ωy)
    (spatialOrbitPairing ωx ωy w) φ
    (fun ψ t ht => spatialOrbitPairing_deriv hx hy ht hw hKato ψ)
    (spatialOrbitPairing_tendsto_zeroTime hx hy hw hKato)
    (spatialOrbitPairing_uniform_bound hx hy hw hKato)

end
end C187.PassB.ResponseTimeWeight
