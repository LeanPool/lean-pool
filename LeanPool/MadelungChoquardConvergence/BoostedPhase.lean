/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.TravelingSamples
public import LeanPool.MadelungChoquardConvergence.ContinuumReadout
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Galilean phase of the moving Choquard envelope -/

@[expose] public section

namespace C19Madelung

open Complex LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
open scoped ComplexConjugate
noncomputable section

/-- The first coordinate direction used in the moving comparison. -/
abbrev boostAxis : MacroPoint := Pi.single 0 1

/-- Translation velocity associated with the axial wave number. -/
def boostVelocity (k : ℝ) : MacroPoint := (2 * kinetic * k) • boostAxis

/-- Slow matter frequency after the Galilean phase correction. -/
def boostFrequency (freq k : ℝ) : ℝ := freq + kinetic * k ^ 2

/-- Spatial and temporal angle of the axial matter phase. -/
def boostAngle (freq k τ : ℝ) (x : MacroPoint) : ℝ :=
  k * x 0 - boostFrequency freq k * τ

/-- Complex phase of unit norm at the given real angle. -/
def unitPhase (θ : ℝ) : ℂ := exp ((θ : ℂ) * I)

@[simp] theorem unitPhase_norm (θ : ℝ) : ‖unitPhase θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

/-- Translated matter profile multiplied by the Galilean phase. -/
def boostedMatter (A : MacroPoint → ℝ) (freq k τ : ℝ) (x : MacroPoint) : ℂ :=
  unitPhase (boostAngle freq k τ x) * (A (x - τ • boostVelocity k) : ℂ)

/-- Translated regulator profile paired with the boosted matter. -/
def boostedPotential (V : MacroPoint → ℝ) (k τ : ℝ) (x : MacroPoint) : ℝ :=
  translatedProfile V (boostVelocity k) τ x

/-- Derivative of the real comparison amplitude along the boost axis. -/
def boostGradient (A : MacroPoint → ℝ) (x : MacroPoint) : ℝ :=
  fderiv ℝ A x boostAxis

/-- Slow-time derivative of the boosted matter envelope. -/
def boostedTimeRate (A : MacroPoint → ℝ) (freq k τ : ℝ) (x : MacroPoint) : ℂ :=
  let y := x - τ • boostVelocity k
  unitPhase (boostAngle freq k τ x) *
    ((-(2 * kinetic * k) * boostGradient A y : ℝ) - I * (boostFrequency freq k : ℝ) * A y)

/-- Laplacian of the translated and phase-modulated envelope. -/
def boostedLap (A : MacroPoint → ℝ) (freq k τ : ℝ) (x : MacroPoint) : ℂ :=
  let y := x - τ • boostVelocity k
  unitPhase (boostAngle freq k τ x) *
    ((continuumLap A y : ℝ) + 2 * I * (k : ℝ) * boostGradient A y - (k ^ 2 : ℝ) * A y)

theorem phase_line_deriv (θ k t : ℝ) :
    HasDerivAt (fun s => unitPhase (θ + k * s)) (unitPhase (θ + k * t) * ((k : ℂ) * I)) t := by
  have hre : HasDerivAt (fun s : ℝ => θ + k * s) k t := by
    simpa only [one_mul, mul_one, id_eq] using
      (((hasDerivAt_id t).const_mul k).const_add θ)
  simpa only [unitPhase] using (hre.ofReal_comp.mul_const I).cexp

theorem phase_line_iteratedDeriv (θ k : ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s => unitPhase (θ + k * s)) t =
      unitPhase (θ + k * t) * ((k : ℂ) * I) ^ n := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    have h := ((phase_line_deriv θ k t).mul_const (((k : ℂ) * I) ^ n)).deriv
    rw [h, pow_succ]
    ring

/-- Real scalar derivatives commute with the complex-coordinate maps. -/
theorem iteratedDeriv_linear {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (f : ℝ → X) (n : ℕ) (hf : ContDiff ℝ n f) (t : ℝ) :
    iteratedDeriv n (fun s => L (f s)) t = L (iteratedDeriv n f t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hn : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    rw [iteratedDeriv_succ, funext (ih hn), iteratedDeriv_succ]
    have h := (hf.differentiable_iteratedDeriv' n t).hasDerivAt
    exact (L.hasFDerivAt.comp_hasDerivAt t h).deriv

theorem boostedMatter_normSq (A : MacroPoint → ℝ) (freq k τ : ℝ) (x : MacroPoint) :
    normSq (boostedMatter A freq k τ x) = (A (x - τ • boostVelocity k)) ^ 2 := by
  rw [boostedMatter, normSq_mul, normSq_eq_norm_sq, unitPhase_norm, normSq_ofReal]
  ring

theorem boostedMatter_time_derivative (A : MacroPoint → ℝ) (hA : Differentiable ℝ A)
    (freq k τ : ℝ) (x : MacroPoint) :
    HasDerivAt (fun s => boostedMatter A freq k s x) (boostedTimeRate A freq k τ x) τ := by
  let v := boostVelocity k
  have hline : HasDerivAt (fun s : ℝ => x - s • v) (-v) τ := by
    have h := (hasDerivAt_const τ x).sub ((hasDerivAt_id τ).smul_const v)
    change HasDerivAt (fun s : ℝ => x - s • v) (0 - 1 • v) τ at h
    simpa only [one_smul, zero_sub] using h
  have hA' := (hA (x - τ • v)).hasFDerivAt.comp_hasDerivAt τ hline
  change HasDerivAt (fun s => A (x - s • v)) (fderiv ℝ A (x - τ • v) (-v)) τ at hA'
  have hphase := phase_line_deriv (k * x 0) (-boostFrequency freq k) τ
  have hs (s : ℝ) : k * x 0 + -boostFrequency freq k * s = boostAngle freq k s x := by
    unfold boostAngle
    ring
  simp only [hs] at hphase
  have hp := hphase.mul hA'.ofReal_comp
  change HasDerivAt (fun s => boostedMatter A freq k s x) _ τ at hp
  convert hp using 1
  simp only [boostedTimeRate, v, boostVelocity, v, boostGradient, map_neg, map_smul,
    smul_eq_mul, ofReal_neg, ofReal_mul, ofReal_ofNat]
  ring

/-- At the true transported point the Galilean phase cancels the mixed
spatial and temporal terms. The two equations use identical A and V. -/
theorem boosted_continuum_pair {A V : MacroPoint → ℝ} {freq C : ℝ}
    (profile : StandingWeightedProfile A V freq C) (k τ : ℝ) (x : MacroPoint) :
    matterEquation (boostedMatter A freq k τ x) (boostedTimeRate A freq k τ x)
      (boostedLap A freq k τ x) (boostedPotential V k τ x) ∧
    regulatorEquation (boostedMatter A freq k τ x)
      (continuumLap (boostedPotential V k τ) x : ℂ) := by
  let y := x - τ • boostVelocity k
  constructor
  · have h : (12 : ℂ) * (continuumLap A y : ℂ) - 38 * (V y : ℂ) * A y + 38 * (freq : ℂ) * A y = 0
    := by
      exact_mod_cast profile.matterEq y
    unfold matterEquation boostedMatter boostedTimeRate boostedLap boostedPotential
      boostFrequency translatedProfile kinetic
    dsimp only
    push_cast
    change _ = (0 : ℂ)
    have hi := Complex.I_sq
    linear_combination -(unitPhase (boostAngle freq k τ x)) * h +
      (unitPhase (boostAngle freq k τ x)) *
        (38 * (freq : ℂ) * A y + 12 * (k : ℂ) ^ 2 * A y) * hi
  · unfold regulatorEquation boostedPotential
    rw [boostedMatter_normSq, continuumLap_translated V profile.regulatorSmooth]
    have h := profile.regulatorEq y
    push_cast
    have hr : 19 * A y ^ 2 - 12 * continuumLap V y = 0 := by linarith only [h]
    exact_mod_cast hr

end
end C19Madelung
