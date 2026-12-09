/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon010Certificate

/-! # Uniform stability of the scalar C19 evolution -/

@[expose] public section

namespace KleinGordonFormal

noncomputable section

/-!
This stage leaves the plane-wave sector.  It proves stability estimates for
arbitrary real-valued configurations of the exact scalar tangent derived in
Stage 2.  The constants are computed from the C19 geometry and `chi0`.
-/

/-- Uniform absolute bound for a real lattice field. -/
def UniformBound (u : Site → ℝ) (M : ℝ) : Prop :=
  ∀ x, |u x| ≤ M

theorem uniformBound_nonnegative {u : Site → ℝ} {M : ℝ}
    (h : UniformBound u M) : 0 ≤ M := by
  exact (abs_nonneg (u (0, 0, 0))).trans (h (0, 0, 0))

private theorem weighted_difference_sum_bound
    (bs : List Bond) (u : Site → ℝ) (x : Site) (M : ℝ)
    (_hM : 0 ≤ M) (hu : UniformBound u M) :
    |(bs.map fun b => (b.weight : ℝ) * (u (shift x b) - u x)).sum| ≤
      2 * M * (bs.map fun b => (b.weight : ℝ)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hw : 0 ≤ (b.weight : ℝ) := by positivity
      have hterm :
          |(b.weight : ℝ) * (u (shift x b) - u x)| ≤
            2 * M * (b.weight : ℝ) := by
        rw [abs_mul, abs_of_nonneg hw]
        calc
          (b.weight : ℝ) * |u (shift x b) - u x| ≤
              (b.weight : ℝ) * (|u (shift x b)| + |u x|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) hw
          _ ≤ (b.weight : ℝ) * (M + M) :=
            mul_le_mul_of_nonneg_left (add_le_add (hu _) (hu _)) hw
          _ = 2 * M * (b.weight : ℝ) := by ring
      calc
        |(b.weight : ℝ) * (u (shift x b) - u x) +
            (bs.map fun d => (d.weight : ℝ) * (u (shift x d) - u x)).sum| ≤
            |(b.weight : ℝ) * (u (shift x b) - u x)| +
              |(bs.map fun d =>
                (d.weight : ℝ) * (u (shift x d) - u x)).sum| := abs_add_le _ _
        _ ≤ 2 * M * (b.weight : ℝ) +
              2 * M * (bs.map fun d => (d.weight : ℝ)).sum :=
            add_le_add hterm ih
        _ = 2 * M * ((b.weight : ℝ) +
              (bs.map fun d => (d.weight : ℝ)).sum) := by ring

/-- Total directed weight of the reciprocal C19 stencil. -/
def c19WeightSum : ℝ :=
  (directedBonds.map fun b => (b.weight : ℝ)).sum

theorem c19_weight_sum : c19WeightSum = 24 := by
  norm_num [c19WeightSum, directedBonds, positiveBonds, Bond.reverse]

/-- Global Lipschitz bound for the exact scalar tangent force. -/
def forceLipschitz : ℝ := square chi0 + 4 * c19WeightSum

theorem force_lipschitz_value : forceLipschitz = 457 := by
  norm_num [forceLipschitz, c19_weight_sum, square, chi0]

theorem force_lipschitz_nonnegative : 0 ≤ forceLipschitz := by
  rw [force_lipschitz_value]
  norm_num

theorem scalarForce_uniform_bound (u : Site → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hu : UniformBound u M) :
    UniformBound (scalarForce chi0 u) (forceLipschitz * M) := by
  intro x
  let s := (directedBonds.map fun b =>
    (b.weight : ℝ) * (u (shift x b) - u x)).sum
  have hs : |s| ≤ 2 * M * c19WeightSum := by
    exact weighted_difference_sum_bound directedBonds u x M hM hu
  have hsq : 0 ≤ square chi0 := by
    simpa [square] using mul_self_nonneg chi0
  have hlocal : |-(square chi0) * u x| ≤ square chi0 * M := by
    rw [abs_mul, abs_neg, abs_of_nonneg hsq]
    exact mul_le_mul_of_nonneg_left (hu x) hsq
  have htransport : |(2 : ℝ) * s| ≤ 2 * (2 * M * c19WeightSum) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hcoef : 2 * square chi0 / square chi0 = (2 : ℝ) := by
    norm_num [square, chi0]
  unfold scalarForce
  rw [hcoef]
  change |-(square chi0) * u x + 2 * s| ≤ forceLipschitz * M
  calc
    |-(square chi0) * u x + 2 * s| ≤
        |-(square chi0) * u x| + |2 * s| := abs_add_le _ _
    _ ≤ square chi0 * M + 2 * (2 * M * c19WeightSum) :=
      add_le_add hlocal htransport
    _ = forceLipschitz * M := by unfold forceLipschitz; ring

theorem scalarForce_sub (u v : Site → ℝ) (x : Site) :
    scalarForce chi0 (fun y => u y - v y) x =
      scalarForce chi0 u x - scalarForce chi0 v x := by
  unfold scalarForce
  have hsum :
      (directedBonds.map fun b => (b.weight : ℝ) *
        ((u (shift x b) - v (shift x b)) - (u x - v x))).sum =
      (directedBonds.map fun b =>
        (b.weight : ℝ) * (u (shift x b) - u x)).sum -
      (directedBonds.map fun b =>
        (b.weight : ℝ) * (v (shift x b) - v x)).sum := by
    induction directedBonds with
    | nil => simp
    | cons b bs ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih]
        ring
  rw [hsum]
  ring

/-- A phase state stores one scalar lattice layer and its staggered velocity. -/
@[ext] structure ScalarPhase where
  /-- Scalar field position at the current time layer. -/
  position : Site → ℝ
  /-- Staggered scalar field velocity. -/
  velocity : Site → ℝ

/-- Componentwise difference of two scalar phase states. -/
def ScalarPhase.sub (a b : ScalarPhase) : ScalarPhase :=
  ⟨fun x => a.position x - b.position x,
   fun x => a.velocity x - b.velocity x⟩

/-- Common uniform bound for both components of a phase state. -/
def PhaseBound (s : ScalarPhase) (M : ℝ) : Prop :=
  UniformBound s.position M ∧ UniformBound s.velocity M

/-- Uniform phase-space error bound between two states. -/
def PhaseErrorBound (a b : ScalarPhase) (M : ℝ) : Prop :=
  PhaseBound (a.sub b) M

/-- Symplectic-Euler scalar phase step with an additive residual force. -/
def phaseStepForced (dt : ℝ) (residual : Site → ℝ)
    (s : ScalarPhase) : ScalarPhase :=
  let velocity' := fun x => s.velocity x +
    dt * scalarForce chi0 s.position x + dt * residual x
  ⟨fun x => s.position x + dt * velocity' x, velocity'⟩

/-- Unforced exact scalar phase step. -/
def phaseStep (dt : ℝ) (s : ScalarPhase) : ScalarPhase :=
  phaseStepForced dt (fun _ => 0) s

theorem phase_step_difference (dt : ℝ) (residual : Site → ℝ)
    (a b : ScalarPhase) :
    (phaseStepForced dt residual a).sub (phaseStep dt b) =
      phaseStepForced dt residual (a.sub b) := by
  ext x
  · simp [ScalarPhase.sub, phaseStep, phaseStepForced, scalarForce_sub]
    ring
  · simp [ScalarPhase.sub, phaseStep, phaseStepForced, scalarForce_sub]
    ring

theorem phaseStepForced_bound (dt E R : ℝ) (residual : Site → ℝ)
    (s : ScalarPhase) (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1)
    (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hs : PhaseBound s E) (hr : UniformBound residual R) :
    PhaseBound (phaseStepForced dt residual s)
      ((1 + (forceLipschitz + 1) * dt) * E + dt * R) := by
  have hforce := scalarForce_uniform_bound s.position E hE hs.1
  have hL := force_lipschitz_nonnegative
  constructor
  · intro x
    simp only [phaseStepForced]
    have hv :
        |s.velocity x + dt * scalarForce chi0 s.position x + dt * residual x| ≤
          (1 + forceLipschitz * dt) * E + dt * R := by
      calc
        |s.velocity x + dt * scalarForce chi0 s.position x + dt * residual x| ≤
            |s.velocity x| + |dt * scalarForce chi0 s.position x| +
              |dt * residual x| := by
                exact (abs_add_le _ _).trans
                  (add_le_add (abs_add_le _ _) (le_refl _))
        _ = |s.velocity x| + dt * |scalarForce chi0 s.position x| +
              dt * |residual x| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hdt0]
        _ ≤ E + dt * (forceLipschitz * E) + dt * R := by
              exact add_le_add
                (add_le_add (hs.2 x) (mul_le_mul_of_nonneg_left (hforce x) hdt0))
                (mul_le_mul_of_nonneg_left (hr x) hdt0)
        _ = (1 + forceLipschitz * dt) * E + dt * R := by ring
    calc
      |s.position x + dt *
          (s.velocity x + dt * scalarForce chi0 s.position x + dt * residual x)| ≤
          |s.position x| + dt *
            |s.velocity x + dt * scalarForce chi0 s.position x + dt * residual x| := by
              calc
                _ ≤ |s.position x| +
                    |dt * (s.velocity x + dt * scalarForce chi0 s.position x +
                      dt * residual x)| := abs_add_le _ _
                _ = _ := by rw [abs_mul, abs_of_nonneg hdt0]
      _ ≤ E + dt * ((1 + forceLipschitz * dt) * E + dt * R) :=
        add_le_add (hs.1 x) (mul_le_mul_of_nonneg_left hv hdt0)
      _ ≤ (1 + (forceLipschitz + 1) * dt) * E + dt * R := by
        rw [show (1 + (forceLipschitz + 1) * dt) * E + dt * R =
            E + dt * ((1 + forceLipschitz * dt) * E + dt * R) +
              dt * (1 - dt) * (forceLipschitz * E + R) by ring]
        exact le_add_of_nonneg_right (mul_nonneg
          (mul_nonneg hdt0 (sub_nonneg.mpr hdt1))
          (add_nonneg (mul_nonneg hL hE) hR))
  · intro x
    simp only [phaseStepForced]
    calc
      |s.velocity x + dt * scalarForce chi0 s.position x + dt * residual x| ≤
          |s.velocity x| + |dt * scalarForce chi0 s.position x| +
            |dt * residual x| := by
              exact (abs_add_le _ _).trans
                (add_le_add (abs_add_le _ _) (le_refl _))
      _ = |s.velocity x| + dt * |scalarForce chi0 s.position x| +
            dt * |residual x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hdt0]
      _ ≤ E + dt * (forceLipschitz * E) + dt * R := by
            exact add_le_add
              (add_le_add (hs.2 x) (mul_le_mul_of_nonneg_left (hforce x) hdt0))
              (mul_le_mul_of_nonneg_left (hr x) hdt0)
      _ ≤ (1 + (forceLipschitz + 1) * dt) * E + dt * R := by
        nlinarith [mul_nonneg hdt0 hE]

theorem phaseStep_error_bound (dt E R : ℝ) (residual : Site → ℝ)
    (a b : ScalarPhase) (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1)
    (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hab : PhaseErrorBound a b E) (hr : UniformBound residual R) :
    PhaseErrorBound (phaseStepForced dt residual a) (phaseStep dt b)
      ((1 + (forceLipschitz + 1) * dt) * E + dt * R) := by
  rw [PhaseErrorBound, phase_step_difference]
  exact phaseStepForced_bound dt E R residual (a.sub b)
    hdt0 hdt1 hE hR hab hr

end
end KleinGordonFormal
