/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMaxwellDerivation. -/
module

public import LeanPool.C19Maxwell.NativeEnergy
public import LeanPool.C19Maxwell.Polarization
public import LeanPool.C19Maxwell.Sampling

/-! Nonzero examples and an end-to-end theorem for the same preparation.
Only a single plane wave is used. No arbitrary superposition is assumed. -/

@[expose] public section

namespace LeanEinstein.Wave
noncomputable section
open Filter Topology

theorem radial_frequency {d : V} (hd : inner3 d d = 1) {r : ℝ} (hr : 0 < r) :
    freq (scale r d) = Real.sqrt 12 * r := by
  have h := freq_sq (scale r d)
  rw [inner_scale, hd] at h
  have a : 0 ≤ freq (scale r d) := Real.sqrt_nonneg _
  have b : 0 ≤ Real.sqrt 12 * r := by positivity
  have e : freq (scale r d)^2 = (Real.sqrt 12 * r)^2 := by
    rw [h, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]; ring
  nlinarith

/-- The energy flux and momentum are nonnegative multiples of the propagation direction.
At positive energy density they point along it, and at zero energy density they vanish.
The projection of each stress-flux column onto that direction is the energy density times
the corresponding direction component. -/
theorem directed_transport {d : V} (hd : inner3 d d = 1) {r : ℝ} (hr : 0 < r)
    (m : Mode (scale r d)) (θ : ℝ) :
    poynting m θ = scale (Real.sqrt 12 * energy m θ) d ∧
    momentum m θ = scale (energy m θ / Real.sqrt 12) d ∧
    (∀ i, inner3 d (stressFlux m i θ) = energy m θ * d i) := by
  have h := radial_frequency hd hr
  have sq : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have p : momentum m θ = scale (energy m θ / Real.sqrt 12) d := by
    funext i
    rw [momentum_formula, energy_formula, h]
    simp only [scale]
    field_simp
  refine ⟨?_, p, ?_⟩
  · rw [flux_momentum, p]
    funext i
    simp only [scale]
    field_simp
    rw [sq]; ring
  · intro i
    have a := normal_traction m θ i
    rw [symmetry, scale_right, symmetry (stressFlux m i θ)] at a
    apply mul_left_cancel₀ hr.ne'
    rw [a]
    simp only [scale]; ring

/-- Statement of the measurable consequences, in a fixed real face frame. -/
structure Radiation {k : V} (m : Mode k) : Prop where
  freely : ∀ e, Stage1.FreelyEvolves tick (history m e)
  measuredE : ∀ θ j, Tendsto (fun e => timeReading m θ e j) (𝓝[≠] 0) (𝓝 (electric m θ j))
  measuredB : ∀ θ j, Tendsto (fun e => spin (faceReading m θ e) j) (𝓝[≠] 0) (𝓝 (magnetic m θ j))
  sampled : ∀ (x : V) (t : ℝ), 0 ≤ t → Nonempty (Samples x t) ∧
    ∀ (s : Samples x t) (j : Fin 3),
      Tendsto (fun l => timeSignal m (s.e l) (s.layer l) (s.site l) j)
        atTop (𝓝 (electric m (phase k x t) j)) ∧
      Tendsto (fun l => spin (spatialSignal m (s.e l) (s.layer l) (s.site l)) j)
        atTop (𝓝 (magnetic m (phase k x t) j))
  maxwell : ∀ θ, MaxwellAt k (electric m) (magnetic m) θ
  energyLaw : ∀ θ, Conserved k (energy m) (poynting m) θ
  momentumLaw : ∀ θ i, Conserved k (fun r => momentum m r i) (stressFlux m i) θ
  nullRelation : ∀ θ, energy m θ ^ 2 = 12 * inner3 (momentum m θ) (momentum m θ)
  split : ∀ θ n i, Tendsto (fun e => (siteKinetic m e n i + sitePotential m e n i) / e^2)
    (𝓝[≠] 0) (𝓝 (energy m θ + energy m (θ - Real.pi/2)))

theorem radiation {k : V} (m : Mode k) : Radiation m :=
  ⟨native_wave m, electric_limit m, magnetic_limit m,
    fun x t ht => ⟨samples_exist x t ht,
      fun s j => ⟨sampled_electric s m j, sampled_magnetic s m j⟩⟩,
    vacuum m, poynting_law m,
    momentum_law m, energy_momentum m, energy_limit m⟩

theorem polarized_radiation {d : V} (f : Frame d) {r : ℝ} (hr : 0 < r)
    (a b : ℝ) (ha : 0 < a) (bound : a ^ 2 + b ^ 2 ≤ 361) :
    let m := polarized f r a b bound
    Radiation m ∧ electric m (Real.pi/2) ≠ 0 ∧
    (∀ θ, b^2 * inner3 f.x (electric m θ)^2 + a^2 * inner3 f.y (electric m θ)^2 =
      (freq (scale r d) * a * b)^2) ∧
    (∀ θ, poynting m θ = scale (Real.sqrt 12 * energy m θ) d) := by
  intro m
  refine ⟨radiation m, ?_, ellipse f r a b bound,
    fun θ => (directed_transport f.unitD hr m θ).1⟩
  intro hz
  have h : inner3 f.x (electric m (Real.pi/2)) =
      -freq (scale r d) * a * Real.sin (Real.pi/2) := (axes f r a b bound _).1
  rw [hz, Real.sin_pi_div_two, radial_frequency f.unitD hr] at h
  simp [inner3, hr.ne', ha.ne'] at h

/-- The direction is arbitrary. Even after imposing nonzero optical amplitude,
the hypotheses are inhabited for every nonzero three-dimensional wave vector.
At nonnegative macroscopic times the readings converge along each positive refinement
whose rescaled sites and layers approach the observation point. -/
theorem every_wavevector (k : V) (hk : k ≠ 0)
    (a b : ℝ) (ha : 0 < a) (bound : a ^ 2 + b ^ 2 ≤ 361) :
    ∃ m : Mode k, Radiation m ∧ electric m (Real.pi/2) ≠ 0 ∧
      inner3 m.u m.u = a^2 ∧ inner3 m.v m.v = b^2 ∧ inner3 m.u m.v = 0 := by
  obtain ⟨d, r, hr, hd, rfl⟩ := unit_direction k hk
  obtain ⟨f⟩ := frame_exists d hd
  obtain ⟨h, nz, _⟩ := polarized_radiation f hr a b ha bound
  refine ⟨polarized f r a b bound, h, nz, ?_, ?_, ?_⟩ <;>
    simp [polarized, inner_scale, f.unitX, f.unitY, f.xy, sq]

end
end LeanEinstein.Wave
