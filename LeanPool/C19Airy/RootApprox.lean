/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.Chart
public import LeanPool.C19Ehrenfest.Continuum

/-! # The native root and its quadratic phase -/

@[expose] public section

namespace C19Airy

noncomputable section

open Ehrenfest MeasureTheory Stage1Native.SharedAction UnitAddTorus Set

/-- The uniform error budget for the native group velocity on a radian band. -/
def velocityBudget (dt r : ℝ) : ℝ :=
  12 * (r + 3 * r ^ 3) * (r ^ 2 + 15 * dt ^ 2) + (36 / 19) * r ^ 3

theorem velocity_radian_error (dt r : ℝ) (ht : 0 < dt) (hd : dt ≤ 1 / 25)
    (hr : 0 ≤ r) (u : Fin 3 → ℝ) (hu : ∀ b, |radians u b| ≤ r) (a : Fin 3) :
    |velocity dt a (toTorus u) - (12 / 19) * radians u a| ≤ velocityBudget dt r := by
  have h := abs_sub_le (velocity dt a (toTorus u))
    ((12 / 19) * momentumSymbol a (toTorus u)) ((12 / 19) * radians u a)
  have h₁ := velocity_error dt r ht hd hr u hu a
  have h₂ := momentum_calibration u a r hr hu
  rw [show (12 / 19 : ℝ) * momentumSymbol a (toTorus u) - (12 / 19) * radians u a =
    (12 / 19) * (momentumSymbol a (toTorus u) - radians u a) by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 19)] at h
  unfold velocityBudget
  linarith

/-- The change in the quadratic reference phase along one coordinate displacement. -/
def axisPhase (dt : ℝ) (a : Fin 3) (u : Fin 3 → ℝ) (δ : ℝ) : ℝ :=
  dt * (6 / 19) * (2 * Real.pi) ^ 2 * ((u a + δ) ^ 2 - (u a) ^ 2)

private theorem lift_along (u : Fin 3 → ℝ) (a : Fin 3) (δ : ℝ) :
    toTorus (u + Pi.single a δ) = axisShift a δ (toTorus u) := by
  funext b
  change (((u b + (Pi.single a δ : Fin 3 → ℝ) b : ℝ) : UnitAddCircle)) =
    (u b : UnitAddCircle) + (((Pi.single a δ : Fin 3 → ℝ) b : ℝ) : UnitAddCircle)
  exact QuotientAddGroup.mk_add _ _ _

private theorem root_unit (dt : ℝ) (h : StableStep dt) (x : Torus) :
    ‖timeRoot dt (energySq x)‖ = 1 := by
  have hh := (timeRoot_laws dt (energySq x) (rate_nonneg dt h x)).1
  rw [Complex.normSq_eq_norm_sq] at hh
  nlinarith [norm_nonneg (timeRoot dt (energySq x))]

/-- Compare the exact native root to the calibrated parabolic phase along a
signed move in any one coordinate, with a uniform error over the move. -/
theorem axis_root_parabolic_error (dt r : ℝ) (ht : 0 < dt) (hd : dt ≤ 1 / 25)
    (hr : 0 ≤ r) (a : Fin 3) (u : Fin 3 → ℝ) (δ : ℝ)
    (band : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b, |radians (u + Pi.single a (t * δ)) b| ≤ r) :
    ‖timeRoot dt (energySq (toTorus (u + Pi.single a δ))) * phase (axisPhase dt a u δ) -
        timeRoot dt (energySq (toTorus u))‖ ≤
      (2 * Real.pi * dt * |δ|) * velocityBudget dt r := by
  let x := toTorus u
  let Q := fun t => timeRoot dt (energySq (axisShift a (t * δ) x))
  let P := fun t => phase (axisPhase dt a u (t * δ))
  let f := fun t => Q t * P t
  let C := (2 * Real.pi * dt * |δ|) * velocityBudget dt r
  let v := fun t => velocity dt a (axisShift a (t * δ) x) -
    (12 / 19) * radians (u + Pi.single a (t * δ)) a
  let f' := fun t => -(Complex.I * ((2 * Real.pi * dt * δ * v t : ℝ) : ℂ)) * f t
  have hstable := step_stable_small dt ht hd
  have hder (t : ℝ) : HasDerivAt f (f' t) t := by
    have hQ : HasDerivAt Q
        ((-(Complex.I * ((2 * Real.pi * dt * velocity dt a (axisShift a (t * δ) x) : ℝ) : ℂ)) *
          Q t) * (δ : ℂ)) t := by
      convert (timeRoot_axis_derivative dt hstable a x (t * δ)).scomp t
        ((hasDerivAt_id t).mul_const δ) using 1
      · funext z
        simp [Q, mul_comm]
      · simp [Q]
        ring
    have hθ : HasDerivAt (fun t => axisPhase dt a u (t * δ))
        (2 * Real.pi * dt * δ * ((12 / 19) * radians (u + Pi.single a (t * δ)) a)) t := by
      have h₁ : HasDerivAt (fun t : ℝ => u a + t * δ) δ t := by
        simpa using ((hasDerivAt_id t).mul_const δ).const_add (u a)
      have h₂ := (((h₁.pow 2).sub_const ((u a) ^ 2)).const_mul (dt * (6 / 19) * (2 * Real.pi) ^ 2))
      convert h₂ using 1
      · rfl
      · simp [radians, Pi.add_apply]
        ring
    have hP : HasDerivAt P (P t * (Complex.I * ((2 * Real.pi * dt * δ *
        ((12 / 19) * radians (u + Pi.single a (t * δ)) a) : ℝ) : ℂ))) t :=
      (hθ.ofReal_comp.const_mul Complex.I).cexp
    convert hQ.mul hP using 1
    unfold f' f v
    push_cast
    ring
  have hbound (t : ℝ) (htm : t ∈ Icc (0 : ℝ) 1) : ‖f' t‖ ≤ C := by
    have he := lift_along u a (t * δ)
    have hvel := velocity_radian_error dt r ht hd hr
      (u + Pi.single a (t * δ)) (band t htm) a
    rw [he] at hvel
    have hv : |v t| ≤ velocityBudget dt r := hvel
    have hq : ‖Q t‖ = 1 := root_unit dt hstable (axisShift a (t * δ) x)
    have hp : ‖P t‖ = 1 := norm_phase _
    have hf : ‖f t‖ = 1 := by
      change ‖Q t * P t‖ = 1
      rw [norm_mul, hq, hp, mul_one]
    dsimp only [f', C]
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, hf, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * dt)]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hder t).hasDerivWithinAt) (fun t ht => hbound t ⟨ht.1, ht.2.le⟩)
  have h0 : f 0 = timeRoot dt (energySq (toTorus u)) := by
    simp [f, Q, P, axisPhase, phase, x]
  have h1 : f 1 = timeRoot dt (energySq (toTorus (u + Pi.single a δ))) *
      phase (axisPhase dt a u δ) := by
    simp [f, Q, P, lift_along, x]
  simpa [h0, h1, C] using hm

/-- The quadratic comparison phase accumulated in one native tick. -/
def parabolicAngle (dt : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  ∑ i, dt * (6 / 19) * (radians u i) ^ 2

private def partialLift (u : Fin 3 → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  fun a => if a.val < k then u a else 0

private theorem partialLift_step (u : Fin 3 → ℝ) (k : Fin 3) :
    partialLift u k.val + Pi.single k (u k) = partialLift u (k.val + 1) := by
  funext a
  by_cases h : a = k
  · subst a
    simp [partialLift]
  · have hn : a.val ≠ k.val := fun hval => h (Fin.ext hval)
    have hiff : a.val < k.val + 1 ↔ a.val < k.val := by omega
    simp [partialLift, Pi.single_eq_of_ne h, hiff]

private theorem partialLift_band (u : Fin 3 → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hu : ∀ a, |radians u a| ≤ r) (k : Fin 3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (a : Fin 3) :
    |radians (partialLift u k.val + (Pi.single k (t * u k) : Fin 3 → ℝ)) a| ≤ r := by
  change |2 * Real.pi * ((partialLift u k.val + (Pi.single k (t * u k) : Fin 3 → ℝ)) a)| ≤ r
  by_cases h : a = k
  · subst a
    simp only [Pi.add_apply, partialLift, lt_self_iff_false, ite_false, Pi.single_eq_same,
      zero_add, show 2 * Real.pi * (t * u k) = t * radians u k by unfold radians; ring,
      abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left (hu k) ht.1).trans (by nlinarith [ht.2])
  · by_cases ha : a.val < k.val
    · simpa [Pi.add_apply, partialLift, Pi.single_eq_of_ne h, ha, radians] using hu a
    · simp [Pi.add_apply, partialLift, Pi.single_eq_of_ne h, ha, hr]

/-- Three applications of the one-axis estimate give the complete
long-wavelength native phase budget. -/
theorem native_parabolic_root (dt r : ℝ) (ht : 0 < dt) (hd : dt ≤ 1 / 25)
    (hr : 0 ≤ r) (u : Fin 3 → ℝ) (hu : ∀ a, |radians u a| ≤ r) :
    ‖timeRoot dt (energySq (toTorus u)) -
        timeRoot dt (energySq (toTorus 0)) * phase (-parabolicAngle dt u)‖ ≤
      3 * dt * r * velocityBudget dt r := by
  let Q := fun i : ℕ => timeRoot dt (energySq (toTorus (partialLift u i)))
  let θ := fun k : Fin 3 => dt * (6 / 19) * (radians u k) ^ 2
  let E := dt * r * velocityBudget dt r
  have hstep (k : Fin 3) : ‖Q (k.val + 1) * phase (θ k) - Q k.val‖ ≤ E := by
    have h := axis_root_parabolic_error dt r ht hd hr k (partialLift u k.val)
      (u k) (fun t ht' => partialLift_band u r hr hu k t ht')
    rw [partialLift_step] at h
    have he : axisPhase dt k (partialLift u k.val) (u k) = θ k := by
      unfold axisPhase θ partialLift radians
      simp
      ring
    rw [he] at h
    change _ ≤ dt * r * velocityBudget dt r
    apply h.trans
    have hb := hu k
    rw [radians, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at hb
    have hV : 0 ≤ velocityBudget dt r := by unfold velocityBudget; positivity
    apply mul_le_mul_of_nonneg_right _ hV
    nlinarith only [mul_le_mul_of_nonneg_left hb ht.le]
  let A := phase (θ 0)
  let B := phase (θ 1)
  let D := phase (θ 2)
  have hA : ‖A‖ = 1 := norm_phase _
  have hB : ‖B‖ = 1 := norm_phase _
  have hD : ‖D‖ = 1 := norm_phase _
  have hsum : ‖Q 3 * (D * B * A) - Q 0‖ ≤ 3 * E := by
    have h₀ : ‖Q 1 * A - Q 0‖ ≤ E := hstep 0
    have h₁ : ‖(Q 2 * B - Q 1) * A‖ ≤ E := by
      rw [norm_mul, hA, mul_one]
      exact hstep 1
    have h₂ : ‖(Q 3 * D - Q 2) * B * A‖ ≤ E := by
      rw [norm_mul, norm_mul, hA, hB, mul_one, mul_one]
      exact hstep 2
    rw [show Q 3 * (D * B * A) - Q 0 =
        ((Q 3 * D - Q 2) * B * A + (Q 2 * B - Q 1) * A) + (Q 1 * A - Q 0) by ring]
    linarith only [(norm_add_le ((Q 3 * D - Q 2) * B * A + (Q 2 * B - Q 1) * A) (Q 1 * A -
        Q 0)).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add h₂ h₁)) h₀)]
  have hθ : D * B * A = phase (parabolicAngle dt u) := by
    unfold D B A parabolicAngle θ
    rw [← phase_add, ← phase_add, Fin.sum_univ_three]
    congr 1
    ring
  rw [hθ] at hsum
  have h0 : partialLift u 0 = 0 := by funext a; simp [partialLift]
  have h3 : partialLift u 3 = u := by funext a; simp [partialLift, a.isLt]
  have hcancel : phase (parabolicAngle dt u) * phase (-parabolicAngle dt u) = 1 := by
    rw [← phase_add, add_neg_cancel]
    simp [phase]
  have heq : (Q 3 * phase (parabolicAngle dt u) - Q 0) * phase (-parabolicAngle dt u) =
      Q 3 - Q 0 * phase (-parabolicAngle dt u) := by
    rw [sub_mul, mul_assoc, hcancel, mul_one]
  have hbridge := congrArg norm heq
  rw [norm_mul, norm_phase, mul_one] at hbridge
  have hfin : ‖Q 3 - Q 0 * phase (-parabolicAngle dt u)‖ ≤ 3 * E := hbridge ▸ hsum
  simpa [Q, h0, h3, E, mul_assoc] using hfin

end
end C19Airy
