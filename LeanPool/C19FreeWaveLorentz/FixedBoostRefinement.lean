/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance. The source commit is pinned in the project card.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.FreeWavePhase
public import LeanPool.C19FreeWaveLorentz.FreeBoostBand

/-! # Fixed-boost and fixed-calibration obstructions for the native free massive branch -/

@[expose] public section

namespace LeanLorentz

noncomputable section

open Filter Topology LeanEinstein.V37Substrate

/-- Fixed nonzero measured gap and limiting speed force a nonzero cell-size limit
when the measured quantities use a common conversion from lattice coordinates. -/
theorem mass_and_speed_force_calibrated_cell_limit {α : Type*} {l : Filter α}
    (cell tick nativeGap : α → ℝ) (mass speed : ℝ)
    (htick : ∀ n, tick n ≠ 0) (hgap : ∀ n, nativeGap n ≠ 0)
    (hmass : 0 < mass)
    (hnative : Tendsto nativeGap l (𝓝 chi0))
    (hfrequency : Tendsto (fun n => nativeGap n / tick n) l (𝓝 mass))
    (hcone : Tendsto (fun n => LeanDirac.c19ContinuumSpeed * cell n / tick n)
      l (𝓝 speed)) :
    Tendsto cell l (𝓝 (speed * chi0 / (mass * LeanDirac.c19ContinuumSpeed))) := by
  have hc : 0 < LeanDirac.c19ContinuumSpeed := by
    unfold LeanDirac.c19ContinuumSpeed
    positivity
  have hconverted := (hcone.mul hnative).div
    (hfrequency.mul (tendsto_const_nhds (x := LeanDirac.c19ContinuumSpeed)))
    (mul_ne_zero hmass.ne' hc.ne')
  apply hconverted.congr
  intro n
  change (LeanDirac.c19ContinuumSpeed * cell n / tick n) * nativeGap n /
    (nativeGap n / tick n * LeanDirac.c19ContinuumSpeed) = cell n
  field_simp [htick n, hgap n, hc.ne']

/-- Generalizes the exact unit-conversion lock to converging calibrations. -/
theorem fixed_calibrated_cell_cannot_shrink {α : Type*} {l : Filter α} [NeBot l]
    (cell tick nativeGap : α → ℝ) (mass speed : ℝ)
    (htick : ∀ n, tick n ≠ 0) (hgap : ∀ n, nativeGap n ≠ 0)
    (hmass : 0 < mass) (hspeed : 0 < speed)
    (hnative : Tendsto nativeGap l (𝓝 chi0))
    (hfrequency : Tendsto (fun n => nativeGap n / tick n) l (𝓝 mass))
    (hcone : Tendsto (fun n => LeanDirac.c19ContinuumSpeed * cell n / tick n)
      l (𝓝 speed)) :
    ¬ Tendsto cell l (𝓝 0) := by
  intro hsmall
  have hp : 0 < speed * chi0 / (mass * LeanDirac.c19ContinuumSpeed) :=
    div_pos (mul_pos hspeed (by norm_num [chi0]))
      (by unfold LeanDirac.c19ContinuumSpeed; positivity)
  exact hp.ne' (tendsto_nhds_unique
    (mass_and_speed_force_calibrated_cell_limit cell tick nativeGap mass speed htick hgap
      hmass hnative hfrequency hcone) hsmall)

/-- The centered time discretization converges to the semidiscrete squared rate
at each fixed resolved wave vector. -/
theorem centered_squared_rate_native_error (native dt θ : ℝ) (hdt : 0 < dt)
    (hθ : θ ∈ Set.Icc 0 1) (hlaw : 2 * (1 - Real.cos θ) = dt ^ 2 * native) :
    native ≤ (θ / dt) ^ 2 ∧
      (θ / dt) ^ 2 ≤ native + (12 / 121 : ℝ) * dt ^ 2 * native ^ 2 := by
  have hdtSq : 0 < dt ^ 2 := by positivity
  have hlow : dt ^ 2 * native ≤ θ ^ 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
  have hquart : θ ^ 2 - θ ^ 4 / 12 ≤ dt ^ 2 * native := by
    rw [← hlaw]
    exact (centered_bond_quartic_bounds θ (by simpa only [abs_of_nonneg hθ.1] using hθ.2)).1
  have hfour : θ ^ 4 ≤ θ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (show θ ^ 2 ≤ 1 by nlinarith [hθ.1, hθ.2])
      (sq_nonneg θ)
    nlinarith only [h]
  have ht2 : θ ^ 2 ≤ (12 / 11 : ℝ) * dt ^ 2 * native := by linarith
  have ht4 : θ ^ 4 ≤ (12 / 11 : ℝ) ^ 2 * (dt ^ 2) ^ 2 * native ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg θ) ht2 2
    nlinarith only [h]
  rw [div_pow]
  constructor
  · exact (le_div_iff₀ hdtSq).2 (by simpa only [mul_comm native] using hlow)
  · apply (div_le_iff₀ hdtSq).2
    nlinarith only [hquart, ht4]

/-- Shrinking the time step at fixed native force gives the nonnegative principal
native frequency. The limit is zero when the native force is zero. -/
theorem centered_native_frequency_tendsto {α : Type*} {l : Filter α}
    (native : ℝ) (dt angle : α → ℝ) (hdt : ∀ n, 0 < dt n)
    (hangle : ∀ n, angle n ∈ Set.Icc 0 1)
    (hlaw : ∀ n, 2 * (1 - Real.cos (angle n)) = dt n ^ 2 * native)
    (hlimit : Tendsto dt l (𝓝 0)) :
    Tendsto (fun n => angle n / dt n) l (𝓝 (Real.sqrt native)) := by
  have hbound n := centered_squared_rate_native_error native (dt n) (angle n)
    (hdt n) (hangle n) (hlaw n)
  have hupper : Tendsto (fun n => native + (12 / 121 : ℝ) * dt n ^ 2 * native ^ 2)
      l (𝓝 native) := by
    simpa using (tendsto_const_nhds (x := native)).add
      (((hlimit.pow 2).const_mul (12 / 121 : ℝ)).mul_const (native ^ 2))
  have hsquared : Tendsto (fun n => (angle n / dt n) ^ 2) l (𝓝 native) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => (hbound n).1) (fun n => (hbound n).2)
  apply ((Real.continuous_sqrt.tendsto native).comp hsquared).congr
  intro n
  exact Real.sqrt_sq (div_nonneg (hangle n).1 (hdt n).le)

/-- At a fixed admitted nonzero rapidity, the boosted massive rest mode has a positive
squared-frequency deficit for all sufficiently small time steps. -/
theorem fixed_boost_rest_dispersion_floor (η dt θ : ℝ)
    (hη : η ≠ 0) (hband : |axialRestBoostMomentum η| ≤ 1 / 2) (hdt : 0 < dt)
    (hθ : θ ∈ Set.Icc 0 1)
    (hlaw : 2 * (1 - Real.cos θ) =
      dt ^ 2 * branchNativeSq .matter (axialMomentum (axialRestBoostMomentum η)))
    (hstep : (12 / 121 : ℝ) * dt ^ 2 *
      branchNativeSq .matter (axialMomentum (axialRestBoostMomentum η)) ^ 2 ≤
        (119 / 240 : ℝ) * axialRestBoostMomentum η ^ 4) :
    0 < (119 / 240 : ℝ) * axialRestBoostMomentum η ^ 4 ∧
      (119 / 240 : ℝ) * axialRestBoostMomentum η ^ 4 ≤
        branchContinuumSq .matter (axialMomentum (axialRestBoostMomentum η)) - (θ / dt) ^ 2 := by
  let k := axialRestBoostMomentum η
  have hk : k ≠ 0 := by
    unfold k axialRestBoostMomentum
    have hc : LeanDirac.c19ContinuumSpeed ≠ 0 := by
      unfold LeanDirac.c19ContinuumSpeed
      positivity
    exact div_ne_zero (mul_ne_zero (by norm_num [chi0]) (Real.sinh_ne_zero.mpr hη)) hc
  have hpos : 0 < k ^ 4 := by
    rw [show k ^ 4 = (k ^ 2) ^ 2 by ring]
    positivity
  have hband' : |k| ≤ 1 / 2 := hband
  have hpoly := (centered_bond_quartic_bounds k (hband'.trans (by norm_num))).2
  have hpower : k ^ 6 ≤ k ^ 4 / 4 := by
    have hk2 : k ^ 2 ≤ 1 / 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hband' 2
      rw [sq_abs] at h
      norm_num at h ⊢
      exact h
    nlinarith only [mul_le_mul_of_nonneg_right hk2 (pow_nonneg (sq_nonneg k) 2)]
  have hspace : (119 / 120 : ℝ) * k ^ 4 ≤
      branchContinuumSq .matter (axialMomentum k) - branchNativeSq .matter (axialMomentum k) := by
    have hkSq : momentumNormSq (axialMomentum k) = k ^ 2 := by
      norm_num [momentumNormSq, axialMomentum, Matrix.head_cons, Matrix.tail_cons]
    rw [branchContinuumSq, branchNativeSq, axial_transport_symbol, hkSq]
    linarith only [hpoly, hpower]
  have htime := (centered_squared_rate_native_error _ dt θ hdt hθ hlaw).2
  exact ⟨by positivity, by linarith only [hspace, htime, hstep]⟩

end

end LeanLorentz
