/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Pole

/-! # The determinant formula in a real separated basis

Both input expansions include their zonal coefficient. -/

@[expose] public section
noncomputable section
open Real Polynomial Finset
namespace ForgetDB.Harmonics.Angular

variable {n : ℕ}

theorem zonal_norm (n : ℕ) :
    (∫ z in (-1 : ℝ)..1, (base n 0).eval z ^ 2) = 2 := by
  simpa [radial, I, target] using base_norm n 0

theorem Expansion.product_average (F G : Expansion n) (z : ℝ) :
    average (fun t => F.value z t * G.value z t) =
    (base n 0).eval z ^ 2 * (F.zonal * G.zonal) +
      average (fun t => harmonic F.modes z t * harmonic G.modes z t) := by
  have he : (fun t => F.value z t * G.value z t) =
      fun t => (base n 0).eval z ^ 2 * (F.zonal * G.zonal) +
        F.zonal * (base n 0).eval z * harmonic G.modes z t +
        G.zonal * (base n 0).eval z * harmonic F.modes z t +
        harmonic F.modes z t * harmonic G.modes z t := by
    funext t
    unfold value
    ring
  rw [he]
  unfold harmonic
  rw [average_add (by fun_prop) (by fun_prop), average_add (by fun_prop) (by fun_prop),
    average_add (by fun_prop) (by fun_prop), average_const, average_mul, average_mul,
    average_wave, average_wave]
  ring

/-- All 2n+1 basis elements together, including the zonal mode. -/
theorem Expansion.inner_value (F G : Expansion n) :
    inner F.value G.value = F.zonal * G.zonal + ∑ i, dot (F.modes i) (G.modes i) := by
  have hc : Continuous (fun z =>
      average (fun t => harmonic F.modes z t * harmonic G.modes z t)) := by
    unfold harmonic
    simp only [wave_product]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_amplitude 1 i).mul (continuous_amplitude 1 i)).mul continuous_const
  rw [← inner_harmonic]
  unfold inner sphere
  simp only [product_average]
  have hz : Continuous (fun z => (base n 0).eval z ^ 2 * (F.zonal * G.zonal)) :=
    (((base n 0).differentiable.continuous).pow 2).mul continuous_const
  rw [intervalIntegral.integral_add (hz.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, zonal_norm]
  ring

/-- The factor, inverse, determinant integral, tangent Jacobian and
normalized coefficient at a common pole in an orthonormal frame. -/
structure Formula (f g : ℝ → ℝ → ℝ) [NeZero n] (A B : Fin n → Coeff) : Prop where
  row₁ : ∀ z t, f z t = rowX A z t * (radius z * cos t) + rowY A z t * (radius z * sin t)
  row₂ : ∀ z t, g z t = rowX B z t * (radius z * cos t) + rowY B z t * (radius z * sin t)
  primitive : ∀ z t, HasDerivAt (inverse A z) (f z t) t
  mean_zero : ∀ z, average (inverse A z) = 0
  determinant_sum : moment A B = N n * T A B
  determinant_inner : moment A B = N n * inner (inverse A) g
  jacobian : J f g = N n * (lambda n / 2) * det (A 0) (B 0)
  simple : J f g ≠ 0 → lambda n / 2 * (moment A B / J f g) = T A B / det (A 0) (B 0)

/-- The angular formula also holds when the Jacobian vanishes. -/
theorem angular [NeZero n] (F G : Expansion n)
    (hf : F.value 1 0 = 0) (hg : G.value 1 0 = 0) :
    Formula F.value G.value F.modes G.modes := by
  rw [Expansion.at_zero hf, Expansion.at_zero hg]
  exact ⟨factor _, factor _, inverse_derivative _, inverse_zero_mean _, moment_formula _ _,
    by rw [inverse_pairing, moment_formula], jacobian_formula _ _, normalized_formula _ _⟩

end ForgetDB.Harmonics.Angular
