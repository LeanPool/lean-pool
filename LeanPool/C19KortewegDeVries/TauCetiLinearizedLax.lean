/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19KortewegDeVries.SlowTimePhase
public import TauCeti.Analysis.PDE.KdV.LaxPair

/-! # Linearized Lax-commutator comparator for the native cubic phase

The existing native slow-time result is a *linear* phase limit. Its signed cubic coefficient
identifies a positive time rescaling of the independent KdV Lax commutator linearized at zero
on the reference unit spatial harmonic. The nonlinear term of the independent commutator is
second order in the perturbation parameter; this module does not assert that the native
nonuniform nonlinear dynamics converges to KdV or that it is isospectral.
-/

@[expose] public section

namespace C19KdV

open C19Bogoliubov C19Jeans C19Core.CoarseGraining LeanDirac Filter Set Complex
open scoped Topology
noncomputable section

/-- Real reference harmonic reconstructed from the two quadratures of the native complex phase.
The spatial argument is oriented so the reference harmonic is cos(x - phase). -/
def slowReferenceHarmonic (s τ x : ℝ) : ℝ := Real.cos (x - τ * cubicFrequency s)

/-- The native discrete phase certificate gives the real harmonic readout at the cubic slow time.
This is a scalar phase reconstruction, not a nonlinear solution convergence theorem. -/
theorem comoving_reference_harmonic_limit {l r s τ : ℝ} {ticks : ℕ → ℕ}
    (hs : IsolatedSlope l r s) (hl : 0 < l)
    (ht : Tendsto (fun n => timeStep * (ticks n : ℝ) * pitch n ^ 3) atTop (𝓝 τ)) (x : ℝ) :
    Tendsto (fun n => (comovingPhase l r s n (ticks n)).re * Real.cos x +
      (comovingPhase l r s n (ticks n)).im * Real.sin x) atTop
      (𝓝 (slowReferenceHarmonic s τ x)) := by
  have h := comoving_phase_limit hs hl ht
  have hr := Complex.continuous_re.continuousAt.tendsto.comp h
  have hi := Complex.continuous_im.continuousAt.tendsto.comp h
  have H := (hr.mul_const (Real.cos x)).add (hi.mul_const (Real.sin x))
  have hre : (phase (τ * cubicFrequency s)).re = Real.cos (τ * cubicFrequency s) :=
    Complex.exp_ofReal_mul_I_re _
  have him : (phase (τ * cubicFrequency s)).im = Real.sin (τ * cubicFrequency s) :=
    Complex.exp_ofReal_mul_I_im _
  rw [hre, him] at H
  simpa only [Function.comp_apply, slowReferenceHarmonic, Real.cos_sub, mul_comm (Real.cos x),
    mul_comm (Real.sin x)] using H

/-- The only comparison input to the imported Lax operators is a real infinitesimal perturbation
of the reference harmonic, with test function 1. -/
def laxHarmonicCommutator (s τ ε x : ℝ) : ℝ :=
  let u := fun y : ℝ => ε * slowReferenceHarmonic s τ y
  let test := fun _ : ℝ => (1 : ℝ)
  TauCeti.KdV.laxB u (TauCeti.KdV.laxL u test) x -
    TauCeti.KdV.laxL u (TauCeti.KdV.laxB u test) x

private theorem scaled_harmonic_derivative (s τ ε : ℝ) :
    deriv (fun y : ℝ => ε * slowReferenceHarmonic s τ y) =
      fun y => -ε * Real.sin (y - τ * cubicFrequency s) := by
  funext y
  have h := (Real.hasDerivAt_cos (y - τ * cubicFrequency s)).comp y
    ((hasDerivAt_id y).sub_const (τ * cubicFrequency s))
  change deriv (fun y : ℝ => ε * Real.cos (y - τ * cubicFrequency s)) y = _
  simpa only [Function.comp_apply, id_eq, mul_one, mul_neg, neg_mul] using
    (h.const_mul ε).deriv

private theorem scaled_harmonic_third (s τ ε : ℝ) :
    iteratedDeriv 3 (fun y : ℝ => ε * slowReferenceHarmonic s τ y) =
      fun y => ε * Real.sin (y - τ * cubicFrequency s) := by
  have h₂ : deriv (fun y : ℝ => -ε * Real.sin (y - τ * cubicFrequency s)) =
      fun y => -ε * Real.cos (y - τ * cubicFrequency s) := by
    funext y
    have h := (Real.hasDerivAt_sin (y - τ * cubicFrequency s)).comp y
      ((hasDerivAt_id y).sub_const (τ * cubicFrequency s))
    simpa only [Function.comp_apply, id_eq, mul_one] using (h.const_mul (-ε)).deriv
  have h₃ : deriv (fun y : ℝ => -ε * Real.cos (y - τ * cubicFrequency s)) =
      fun y => ε * Real.sin (y - τ * cubicFrequency s) := by
    funext y
    have h := (Real.hasDerivAt_cos (y - τ * cubicFrequency s)).comp y
      ((hasDerivAt_id y).sub_const (τ * cubicFrequency s))
    simpa only [Function.comp_apply, id_eq, mul_one, neg_mul_neg] using (h.const_mul (-ε)).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, scaled_harmonic_derivative, h₂, h₃]

/-- Exact imported commutator: its term linear in the reference amplitude and its distinct
quadratic term. The latter is not identified with native nonlinear propagation. -/
theorem lax_harmonic_commutator_exact (s τ ε x : ℝ) :
    laxHarmonicCommutator s τ ε x =
      (-6 * Real.cos (x - τ * cubicFrequency s) * Real.sin (x - τ * cubicFrequency s)) * ε ^ 2 -
        Real.sin (x - τ * cubicFrequency s) * ε := by
  unfold laxHarmonicCommutator
  dsimp only
  have hu : ContDiff ℝ 3 (fun y : ℝ => ε * slowReferenceHarmonic s τ y) := by
    unfold slowReferenceHarmonic
    fun_prop
  rw [TauCeti.KdV.laxB_laxL_sub_laxL_laxB hu contDiff_const,
    scaled_harmonic_derivative, scaled_harmonic_third]
  unfold slowReferenceHarmonic
  ring

/-- Actual formal linearization of the imported Lax commutator at zero amplitude. -/
theorem lax_harmonic_linearization (s τ x : ℝ) :
    HasDerivAt (fun ε => laxHarmonicCommutator s τ ε x)
      (-Real.sin (x - τ * cubicFrequency s)) 0 := by
  simp_rw [lax_harmonic_commutator_exact]
  convert (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul
    (-6 * Real.cos (x - τ * cubicFrequency s) * Real.sin (x - τ * cubicFrequency s))).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (Real.sin (x - τ * cubicFrequency s))) using 1
  · funext ε
    simp [Pi.sub_apply, Pi.pow_apply, id_eq]
  · simp

/-- The time generator of the native limiting harmonic equals the positive-rescaled linearized
independent Lax commutator. This is a comparison after deriving the actual cubic coefficient. -/
theorem native_cubic_time_matches_linearized_lax (s τ x : ℝ) :
    HasDerivAt (fun t => slowReferenceHarmonic s t x)
      ((-cubicFrequency s) * deriv (fun ε => laxHarmonicCommutator s τ ε x) 0) τ := by
  rw [(lax_harmonic_linearization s τ x).deriv]
  unfold slowReferenceHarmonic
  convert (Real.hasDerivAt_cos (x - τ * cubicFrequency s)).comp τ
    ((hasDerivAt_const τ x).sub ((hasDerivAt_id τ).mul_const (cubicFrequency s))) using 1
  · funext t
    simp [Pi.sub_apply, id_eq]
  · ring

/-- Nontrivial actual native slow branch: its coefficient is strictly negative, so the comparison
uses a strictly positive time rescaling. At the quadrature x=π/2 the independent linearized
commutator is -1 and the native time generator is exactly the certified cubic coefficient. -/
theorem native_slow_linearized_lax_witness :
    ∃ s : ℝ, IsolatedSlope (64 / 1000) (65 / 1000) s ∧ cubicFrequency s < 0 ∧
      deriv (fun ε => laxHarmonicCommutator s 0 ε (Real.pi / 2)) 0 = -1 ∧
      HasDerivAt (fun t => slowReferenceHarmonic s t (Real.pi / 2)) (cubicFrequency s) 0 ∧
      ∀ᶠ n in atTop, ∃ u,
        LiveSound (periodicC19Geometry (n + 3)) (axisRipple (n + 3) 1) 0 seed (periodicSymbol n)
          (periodicRoot (64 / 1000) (65 / 1000) s n) u := by
  obtain ⟨s, hs, hneg, _, hLive⟩ := slow_live_cubic
  have h := (lax_harmonic_linearization s 0 (Real.pi / 2)).deriv
  have hd : deriv (fun ε => laxHarmonicCommutator s 0 ε (Real.pi / 2)) 0 = -1 := by
    simpa using h
  refine ⟨s, hs, hneg, hd, ?_, hLive⟩
  have ht := native_cubic_time_matches_linearized_lax s 0 (Real.pi / 2)
  rwa [hd, mul_neg_one, neg_neg] at ht

end
end C19KdV
