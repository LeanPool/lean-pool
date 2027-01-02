/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Straightening a harmonic germ
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Filter Topology unitInterval Real

/-- Inverse coordinate written as z * H z, with H 0 = 1. -/
lemma straighten {F : ℂ → ℂ} {k : ℕ} (hk : k > 0) (hf : AnalyticAt ℂ F 0)
    (hf0 : F 0 = 1) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 1 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (z * H z) ^ k * F (z * H z) = z ^ k := by
  let R (z : ℂ) := Complex.exp (Complex.log (F z) / (k : ℂ))
  have hra : AnalyticAt ℂ R 0 :=
    ((hf.clog (by simp [hf0])).div_const).cexp
  have hr0 : R 0 = 1 := by simp [R, hf0]
  have hrp : ∀ᶠ z in 𝓝 (0 : ℂ), R z ^ k = F z := by
    filter_upwards [hf.continuousAt.eventually_ne (show F 0 ≠ 0 by simp [hf0])] with z hz
    unfold R
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0),
      Complex.exp_log hz]
  let g (z : ℂ) := z * R z
  have ga : AnalyticAt ℂ g 0 := analyticAt_id.fun_mul hra
  have g0 : g 0 = 0 := by simp [g]
  have gd : deriv g 0 ≠ 0 := by
    have d := (hasDerivAt_id' (0 : ℂ)).mul hra.differentiableAt.hasDerivAt
    rw [show deriv g 0 = _ from d.deriv]
    simp [hr0]
  let h := ga.hasStrictDerivAt.localInverse g (deriv g 0) 0 gd
  have ha : AnalyticAt ℂ h 0 := by
    have a : AnalyticAt ℂ h (g 0) := ga.analyticAt_localInverse gd
    rwa [g0] at a
  have h0 : h 0 = 0 := by
    have a : h (g 0) = 0 := (ga.hasStrictDerivAt.eventually_left_inverse gd).self_of_nhds
    rwa [g0] at a
  have inv : ∀ᶠ z in 𝓝 (0 : ℂ), g (h z) = z := by
    have a : ∀ᶠ z in 𝓝 (g 0), g (h z) = z := ga.hasStrictDerivAt.eventually_right_inverse gd
    rwa [g0] at a
  have rah : AnalyticAt ℂ (fun z => R (h z)) 0 := (show AnalyticAt ℂ R (h 0) by rwa [h0]).comp ha
  have r0 : R (h 0) = 1 := by rw [h0, hr0]
  refine ⟨fun z => (R (h z))⁻¹, rah.fun_inv (by simp [r0]), by simp [r0], ?_⟩
  have ht : Tendsto h (𝓝 0) (𝓝 0) := by simpa [h0] using ha.continuousAt.tendsto
  filter_upwards [inv, ht.eventually hrp, rah.continuousAt.eventually_ne
    (show R (h 0) ≠ 0 by simp [r0])] with z hz e ne
  change h z * R (h z) = z at hz
  have c : z * (R (h z))⁻¹ = h z := by
    conv_lhs => lhs;rw [←hz]
    rw [mul_inv_cancel_right₀ ne]
  rw [c, ←e, ←mul_pow, hz]
end ForgetDB.Harmonics.Signed.Gichev.Spectrum
