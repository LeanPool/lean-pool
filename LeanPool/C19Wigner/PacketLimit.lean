/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.TickStreaming
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Uniform finite-spectrum streaming on native ticks -/

@[expose] public section

open LeanDirac C19SpeedLimit Complex Filter
open scoped Topology

namespace C19Wigner

noncomputable section

/-- Unit phase in the sign convention of the native root. -/
def unitPhase (t : ℝ) : ℂ := Complex.exp (I * (t : ℂ))

theorem unitPhase_norm (t : ℝ) : ‖unitPhase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal t

theorem unitPhase_sub_le (a b : ℝ) : ‖unitPhase a - unitPhase b‖ ≤ |a - b| := by
  have h : unitPhase a - unitPhase b = unitPhase b * (unitPhase (a-b) - 1) := by
    unfold unitPhase
    rw [mul_sub, ← Complex.exp_add]
    push_cast
    rw [show I * (b : ℂ) + I * ((a : ℂ) - b) = I * (a : ℂ) by ring, mul_one]
  rw [h, norm_mul, unitPhase_norm, one_mul]
  simpa [unitPhase, Complex.norm_real, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b))

/-- The elapsed slow time accumulated by an integer number of native ticks. -/
def slowTick (h ε : ℝ) (n : ℕ) : ℝ := (n : ℝ) * (h * ε ^ 2)

/-- Round the observation time down to the nearest complete tick. -/
def atTick (h ε τ : ℝ) : ℕ := ⌊τ / (h * ε ^ 2)⌋₊

theorem slowTick_floor_error {h ε τ : ℝ} (hh : 0 < h) (he : ε ≠ 0) (ht : 0 ≤ τ) :
    slowTick h ε (atTick h ε τ) ≤ τ ∧
      τ - slowTick h ε (atTick h ε τ) < h * ε ^ 2 := by
  let d := h * ε ^ 2
  have hd : 0 < d := mul_pos hh (sq_pos_of_ne_zero he)
  have hf := Nat.floor_le (div_nonneg ht hd.le)
  have hg := Nat.lt_floor_add_one (τ / d)
  change (↑⌊τ / d⌋₊ : ℝ) * d ≤ τ ∧ τ - (↑⌊τ / d⌋₊ : ℝ) * d < d
  exact ⟨(le_div_iff₀ hd).1 hf, by
    have hg' := (div_lt_iff₀ hd).1 hg
    rw [add_mul, one_mul] at hg'
    linarith⟩

/-- A rest-subtracted phase rate at slow scale `ε`. -/
def scaledRate (h ε : ℝ) (p : LatticeMomentum) : ℝ :=
  (frequency h (nativeRate (fun i => ε * p i)) - frequency h 361) / ε ^ 2

/-- The quadratic long-wave phase rate for the fixed native timestep. -/
def limitRate (h : ℝ) (p : LatticeMomentum) : ℝ := kineticCoefficient h * momentumSq p

theorem scaledRate_tendsto {h : ℝ} (hs : StableBand h) (p : LatticeMomentum) :
    Tendsto (fun ε => scaledRate h ε p) (𝓝[≠] (0 : ℝ)) (𝓝 (limitRate h p)) :=
  native_frequency_long_wave hs p

variable {ι : Type*} [Fintype ι]

/-- Any fixed synthesis of all coherences in a finite band. A grid
character, an indicator for a Wigner channel, or their product can be
used as the readout factor. -/
def phasePacket (a : ι → ℂ) (readout : ι → ι → ℂ)
    (rate : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i, ∑ j, (readout i j * (a i * star (a j))) * unitPhase (t * (rate i - rate j))

/-- The coefficient-weighted sum of the discrepancies between native and limiting phase rates. -/
def bandError (a : ι → ℂ) (rate limit : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (‖a i‖ * ‖a j‖) * (|rate i - limit i| + |rate j - limit j|)

/-- The weighted sum of limiting beat frequencies for bounding tick rounding error. -/
def bandTimeWeight (a : ι → ℂ) (limit : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (‖a i‖ * ‖a j‖) * |limit i - limit j|

/-- The bound is uniform in the readout and in the observation time interval.
The two numerical quantities are the dispersion error and the tick rounding
error. All terms refer to the same finite set of mode coefficients. -/
theorem phasePacket_error (a : ι → ℂ) (readout : ι → ι → ℂ)
    (hw : ∀ i j, ‖readout i j‖ ≤ 1) (rate limit : ι → ℝ) {s t T d : ℝ}
    (hs : 0 ≤ s) (hT : s ≤ T) (hd : |s - t| ≤ d) :
    ‖phasePacket a readout rate s - phasePacket a readout limit t‖ ≤
      T * bandError a rate limit + d * bandTimeWeight a limit := by
  unfold phasePacket bandError bandTimeWeight
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_star]
  have hphase :
      |s * (rate i - rate j) - t * (limit i - limit j)| ≤
        T * (|rate i - limit i| + |rate j - limit j|) + d * |limit i - limit j| := by
    rw [show s * (rate i - rate j) - t * (limit i - limit j) =
      s * ((rate i - limit i) + -(rate j - limit j)) + (s - t) * (limit i - limit j) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    apply (mul_le_mul_of_nonneg_right hT (abs_nonneg _)).trans
    have hb := abs_add_le (rate i - limit i) (-(rate j - limit j))
    rw [abs_neg] at hb
    exact mul_le_mul_of_nonneg_left hb (hs.trans hT)
  calc
    _ ≤ 1 * (‖a i‖ * ‖a j‖) * ‖unitPhase (s * (rate i - rate j)) -
          unitPhase (t * (limit i - limit j))‖ := by gcongr; exact hw i j
    _ ≤ (‖a i‖ * ‖a j‖) *
          (T * (|rate i - limit i| + |rate j - limit j|) + d * |limit i - limit j|) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left ((unitPhase_sub_le ..).trans hphase) (by positivity)
    _ = _ := by ring

theorem bandError_tendsto {h : ℝ} (hs : StableBand h) (a : ι → ℂ)
    (p : ι → LatticeMomentum) :
    Tendsto (fun ε => bandError a (fun i => scaledRate h ε (p i)) (fun i => limitRate h (p i)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hh (i : ι) : Tendsto (fun ε => |scaledRate h ε (p i) - limitRate h (p i)|)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using ((scaledRate_tendsto hs (p i)).sub
      (tendsto_const_nhds (x := limitRate h (p i)))).abs
  simpa [bandError] using tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun j _ =>
      (tendsto_const_nhds (x := ‖a i‖ * ‖a j‖)).mul ((hh i).add (hh j))))

theorem uniform_tick_packet_bound {h ε τ T : ℝ} (hh : 0 < h) (he : ε ≠ 0)
    (ht : 0 ≤ τ) (hT : τ ≤ T) (a : ι → ℂ) (readout : ι → ι → ℂ)
    (hw : ∀ i j, ‖readout i j‖ ≤ 1) (p : ι → LatticeMomentum) :
    ‖phasePacket a readout (fun i => scaledRate h ε (p i)) (slowTick h ε (atTick h ε τ)) -
       phasePacket a readout (fun i => limitRate h (p i)) τ‖ ≤
      T * bandError a (fun i => scaledRate h ε (p i)) (fun i => limitRate h (p i)) +
        (h * ε ^ 2) * bandTimeWeight a (fun i => limitRate h (p i)) := by
  obtain ⟨hl, hr⟩ := slowTick_floor_error hh he ht
  apply phasePacket_error a readout hw _ _ (by unfold slowTick; positivity) (hl.trans hT)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hl)]
  exact hr.le

end
end C19Wigner
