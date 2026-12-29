/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Talbot.GaussSupport

/-! # Fractional Talbot translations on the three-dimensional torus -/

@[expose] public section

open LeanDirac C19SpeedLimit C19Wigner Complex ComplexConjugate Filter C19Core.CoarseGraining
open scoped Topology

namespace C19Talbot
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Spatial Fourier phase with the signed integer wave vector. -/
def spatialAngle (m : IntegerMode) (x : LatticeMomentum) : ℝ :=
  ∑ d, (m d : ℝ) * x d

/-- The arbitrary finite-band initial wave on the three-torus. -/
def spatialInitial (m : ι → IntegerMode) (a : ι → ℂ) (x : LatticeMomentum) : ℂ :=
  ∑ i, a i * unitPhase (spatialAngle (m i) x)

/-- Evolve the complete finite-band wave using the quadratic three-axis rate. -/
def spatialQuadratic (m : ι → IntegerMode) (a : ι → ℂ) (angle : ℝ)
    (x : LatticeMomentum) : ℂ :=
  ∑ i, a i * unitPhase (spatialAngle (m i) x) *
    unitPhase (angle * momentumSq (realMode (m i)))

theorem unitPhase_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    unitPhase (∑ i ∈ s, f i) = ∏ i ∈ s, unitPhase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitPhase]
  | insert x s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, unitPhase_add, ih]

theorem spatialAngle_add (m : IntegerMode) (x y : LatticeMomentum) :
    spatialAngle m (x + y) = spatialAngle m x + spatialAngle m y := by
  simp [spatialAngle, mul_add, Finset.sum_add_distrib]

/-- Any single-axis multiplier expressed by translates gives the product
translation law on general three-dimensional input. Amplitudes and the
set of occupied wave vectors need no product structure. -/
theorem spatial_product_revival (m : ι → IntegerMode) (a : ι → ℂ) (angle : ℝ)
    (w : κ → ℂ) (shift : κ → ℝ)
    (h : ∀ n : ℤ, unitPhase (angle * (n : ℝ)^2) =
      ∑ r, w r * unitPhase ((n : ℝ) * shift r)) (x : LatticeMomentum) :
    spatialQuadratic m a angle x =
      ∑ r : Fin 3 → κ, (∏ d, w (r d)) * spatialInitial m a (x + fun d => shift (r d)) := by
  unfold spatialQuadratic spatialInitial
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hphase : unitPhase (angle * momentumSq (realMode (m i))) =
      ∑ r : Fin 3 → κ, ∏ d, w (r d) * unitPhase (((m i d : ℤ) : ℝ) * shift (r d)) := by
    unfold momentumSq
    rw [Finset.mul_sum, unitPhase_sum]
    simp only [realMode, h]
    exact Fintype.prod_sum (fun d r => w r * unitPhase ((m i d : ℝ) * shift r))
  rw [hphase, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.prod_mul_distrib, ← unitPhase_sum, spatialAngle_add, unitPhase_add]
  unfold spatialAngle
  ring

/-- Each of the three axes contributes an independent Gauss weight to
the exact rational-time translation of the same input profile. -/
theorem spatial_rational_revival (m : ι → IntegerMode) (a : ι → ℂ)
    (p : ℤ) (q : ℕ) [NeZero q] (x : LatticeMomentum) :
    spatialQuadratic m a ((p : ℝ) / q * (2 * Real.pi)) x =
      ∑ r : Fin 3 → ZMod q, (∏ d, gaussWeight p q (r d)) *
        spatialInitial m a (x + fun d => translateBy q (r d)) := by
  apply spatial_product_revival
  intro n
  simp_rw [real_rational_chirp, translated_harmonic]
  exact (gauss_reconstruct p q (n : ZMod q)).symm

/-- The exact nonzero translations in three dimensions are the Cartesian
product of the permitted single-axis translations. -/
theorem spatial_even_weight_ne_zero_iff {p : ℤ} {k : ℕ} [NeZero (2 * k)]
    (hp : IsCoprime p ((2 * k : ℕ) : ℤ)) (r : Fin 3 → ZMod (2 * k)) :
    (∏ d, gaussWeight p (2 * k) (r d)) ≠ 0 ↔ ∀ d, (r d).val % 2 = k % 2 := by
  classical
  simp [Finset.prod_ne_zero_iff, even_weight_ne_zero_iff hp]

/-- A full three-dimensional reduced even revival has exactly k cubed
nonzero translation coefficients when the denominator is 2k. -/
theorem spatial_even_weight_count {p : ℤ} {k : ℕ} [NeZero (2 * k)]
    (hp : IsCoprime p ((2 * k : ℕ) : ℤ)) :
    Nat.card {r : Fin 3 → ZMod (2 * k) // (∏ d, gaussWeight p (2 * k) (r d)) ≠ 0} = k^3 := by
  let E : (Fin 3 → Fin k) ≃
      {r : Fin 3 → ZMod (2 * k) // (∏ d, gaussWeight p (2 * k) (r d)) ≠ 0} :=
    { toFun := fun n =>
        ⟨fun d => (evenSurvivors k (n d)).1,
          (spatial_even_weight_ne_zero_iff hp _).2 fun d => (evenSurvivors k (n d)).2⟩
      invFun := fun r d => (evenSurvivors k).symm
        ⟨r.1 d, (spatial_even_weight_ne_zero_iff hp _).1 r.2 d⟩
      left_inv := by intro n; funext d; exact (evenSurvivors k).symm_apply_apply (n d)
      right_inv := by
        intro r
        apply Subtype.ext
        funext d
        exact congrArg Subtype.val ((evenSurvivors k).apply_symm_apply
          ⟨r.1 d, (spatial_even_weight_ne_zero_iff hp _).1 r.2 d⟩) }
  rw [← Nat.card_congr E]
  simp

/-- At a reduced odd denominator the squared magnitude of each of the
three-dimensional weights is the reciprocal denominator cubed. -/
theorem spatial_odd_weight_normSq {p : ℤ} {q : ℕ} [NeZero q]
    (hp : IsCoprime p (q : ℤ)) (hq : Odd q) (r : Fin 3 → ZMod q) :
    normSq (∏ d, gaussWeight p q (r d)) = ((q : ℝ)⁻¹)^3 := by
  rw [map_prod]
  simp [gaussWeight_odd_normSq hp hq]

/-- A quarter-revival shift either stays put or spans half the circle. -/
def quarterAxisShift (b : Bool) : ℝ := if b then Real.pi else 0

/-- Corresponding amplitude for one axis in the quarter-revival formula. -/
def quarterAxisWeight (b : Bool) : ℂ := if b then quarterShift else quarterStay

/-- The exact wave at a quarter revival is the sum of the eight half-period
translations, including for finite bands containing coupled directions. -/
theorem spatial_quarter_revival (m : ι → IntegerMode) (a : ι → ℂ)
    (x : LatticeMomentum) :
    spatialQuadratic m a (Real.pi / 2) x =
      ∑ r : Fin 3 → Bool, (∏ d, quarterAxisWeight (r d)) *
        spatialInitial m a (x + fun d => quarterAxisShift (r d)) := by
  apply spatial_product_revival
  intro n
  rw [quarter_multiplier, Fintype.sum_bool]
  simp [quarterAxisShift, quarterAxisWeight, unitPhase,
    mul_comm (n : ℝ) Real.pi, add_comm quarterStay]

/-- Every quarter-revival translation has a nonzero coefficient. This
counts terms; coincidences of profiles for special inputs are allowed. -/
theorem spatial_quarter_eight :
    Nat.card (Fin 3 → Bool) = 8 ∧ ∀ r : Fin 3 → Bool, (∏ d, quarterAxisWeight (r d)) ≠ 0 := by
  refine ⟨by simp, ?_⟩
  intro r
  apply Finset.prod_ne_zero_iff.mpr
  intro d _
  cases r d <;> intro h <;> have hr := congrArg Complex.re h <;>
    norm_num [quarterAxisWeight, quarterStay, quarterShift] at hr

/-- Three-dimensional coordinates at the actual sampled lattice sites. -/
def spatialSample (L : ℕ) (x : IntegerMode) : LatticeMomentum :=
  fun d => gridSpacing L * (x d : ℝ)

/-- Native finite-grid packet with the shared rest carrier removed only
in the readout. -/
def spatialEnvelope (L : ℕ) [NeZero L] (h : ℝ) (m : ι → IntegerMode) (a : ι → ℂ)
    (n : ℕ) (j : Fin 2) (x : IntegerMode) : ℂ :=
  packet L h (gridPacket L m a) n j (gridLabel L x) * conj (root L h 0 ^ n)

/-- The native readout remains a first variation of the unchanged
two-field action, including the regulator equation. -/
theorem spatialEnvelope_action_step (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (m : ι → IntegerMode) (a : ι → ℂ) (n : ℕ) (x : IntegerMode) :
    let a' := gridPacket L m a
    let y := gridLabel L x
    let next := fun ε : ℝ => LeanGauge.advance h (c19Bond (periodicC19Geometry L))
      (stateOfLayer (packetLine (packet L h a' n) ε))
      (stateOfLayer (packetLine (packet L h a' (n + 1)) ε))
    (∀ j : Fin 2, HasDerivAt
      (fun ε => (next ε).psi y j.succ * conj (root L h 0 ^ (n+2)))
      (spatialEnvelope L h m a (n+2) j x) 0) ∧
    (∀ j : Fin 3, HasDerivAt (fun ε => (next ε).chi y j) 0 0) := by
  obtain ⟨hm, hc⟩ := packet_native_step L h (gridPacket L m a) n
    (stable_packet_modes L hs) (gridLabel L x)
  exact ⟨fun j => (hm j).mul_const _, hc⟩

theorem spatial_grid_character (L : ℕ) [NeZero L] (m x : IntegerMode) :
    torusChar L (gridLabel L m) (gridLabel L x) =
      unitPhase (spatialAngle m (spatialSample L x)) := by
  rw [grid_character]
  congr 1
  unfold spatialAngle spatialSample
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact mode synthesis of the rest-subtracted native readout at a
committed tick in three dimensions. -/
theorem spatialEnvelope_sum (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (m : ι → IntegerMode) (a : ι → ℂ) (n : ℕ) (j : Fin 2) (x : IntegerMode) :
    spatialEnvelope L h m a n j x =
      ∑ i, a i * unitPhase (spatialAngle (m i) (spatialSample L x)) *
        unitPhase (slowTick h (gridSpacing L) n *
          scaledRate h (gridSpacing L) (realMode (m i))) := by
  unfold spatialEnvelope packet synthesis
  simp_rw [modeAt_gridPacket]
  rw [sum_insertBand, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [spatial_grid_character]
  have hp (u v b c : ℂ) : u * (v * b) * c = b * u * (v * c) := by ring
  rw [hp, native_endpoint_power L hs, grid_modalRate, grid_modalRate_zero]
  congr 2
  unfold scaledRate slowTick
  field_simp [(gridSpacing_pos L).ne']

/-- Comparing the entire wave costs the weighted sum of phase discrepancies.
The estimate is independent of the sampled position. -/
theorem weighted_phase_difference (a : ι → ℂ) (spatial θ φ B : ι → ℝ)
    (h : ∀ i, |θ i - φ i| ≤ B i) :
    ‖(∑ i, a i * unitPhase (spatial i) * unitPhase (θ i)) -
      (∑ i, a i * unitPhase (spatial i) * unitPhase (φ i))‖ ≤ ∑ i, ‖a i‖ * B i := by
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, unitPhase_norm, mul_one]
  exact mul_le_mul_of_nonneg_left ((unitPhase_sub_le ..).trans (h i)) (norm_nonneg _)

/-- Uniform native-wave error, retaining the explicit error for observing
at the floor of the requested slow time. -/
theorem spatialEnvelope_bound (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (m : ι → IntegerMode) (a : ι → ℂ) (j : Fin 2) (x : IntegerMode) {τ T : ℝ}
    (ht : 0 ≤ τ) (hT : τ ≤ T) :
    ‖spatialEnvelope L h m a (atTick h (gridSpacing L) τ) j x -
      spatialQuadratic m a (τ * kineticCoefficient h) (spatialSample L x)‖ ≤
      ∑ i, ‖a i‖ * (T * |scaledRate h (gridSpacing L) (realMode (m i)) -
        limitRate h (realMode (m i))| + h * gridSpacing L^2 * |limitRate h (realMode (m i))|) := by
  rw [spatialEnvelope_sum L hs]
  unfold spatialQuadratic
  simp_rw [mul_assoc τ]
  apply weighted_phase_difference
  intro i
  let s := slowTick h (gridSpacing L) (atTick h (gridSpacing L) τ)
  let u := scaledRate h (gridSpacing L) (realMode (m i))
  let v := limitRate h (realMode (m i))
  change |s*u - τ*v| ≤ _
  obtain ⟨hle, herr⟩ := slowTick_floor_error hs.1 (gridSpacing_pos L).ne' ht
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs.1.le (sq_nonneg _))
  have hd : |s - τ| ≤ h * gridSpacing L^2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    exact herr.le
  rw [show s*u - τ*v = s*(u-v)+(s-τ)*v by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs0]
  exact add_le_add (mul_le_mul_of_nonneg_right (hle.trans hT) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

end
end C19Talbot
