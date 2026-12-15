/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.AnnularSpecialization
public import LeanPool.FixedTargetFourierLimits.AnalyticComposition
public import LeanPool.FixedTargetFourierLimits.WindingPolyObstruction
public import Mathlib.Analysis.Analytic.Uniqueness

/-! Annular Polynomial Obstruction for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Filter Set Polynomial
open scoped Topology LaurentPolynomial

namespace C153.AnnularPolynomialObstruction
open C153.AnnularLogLift C153.AnnularSpecialization
open C153.NormalizedCompactness C153.AnalyticComposition

/-- The finite Laurent relation is analytic on the actual exponential cover. -/
theorem analytic_cover_eval {q R : ℕ} (a : Coord q R → ℂ)
    {ρ : ℝ} {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L (strip ρ)) :
    AnalyticOnNhd ℂ (fun t => finiteEvalComplex a (Complex.exp t) (L t)) (strip ρ) := by
  intro t ht
  have he : AnalyticAt ℂ (fun w : ℂ => Complex.exp w) t := by
    simpa only [Function.comp_id] using
      (analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) t).cexp
  have hu : AnalyticAt ℂ L t := hL t ht
  have hs : AnalyticAt ℂ
      (∑ s : Fin (q + 1), fun w : ℂ =>
        ∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
          a ⟨s, r⟩ * (Complex.exp w) ^ r.val * (L w) ^ s.val) t := by
    apply Finset.analyticAt_sum
    intro s hs
    have hr : AnalyticAt ℂ
        (∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
          fun w : ℂ => a ⟨s, r⟩ * (Complex.exp w) ^ r.val * (L w) ^ s.val) t := by
      apply Finset.analyticAt_sum
      intro r hr
      exact ((analyticAt_const.mul (he.zpow (Complex.exp_ne_zero t))).mul (hu.pow s.val))
    convert hr using 1
    ext w
    simp
  convert hs using 1
  ext w
  simp [finiteEvalComplex]

/-- A normalized logarithmic lift agrees with the principal local branch near 0. -/
theorem lift_eq_principal_near_zero {ρ : ℝ} (hρ : 0 < ρ)
    {T L : ℂ → ℂ} (hL : ContinuousOn L (strip ρ)) (hL0 : L 0 = 0)
    (hLe : ∀ t ∈ strip ρ, Complex.exp (L t) = T (Complex.exp t)) :
    L =ᶠ[𝓝 0] (fun t => Complex.log (T (Complex.exp t))) := by
  have hcont : ContinuousAt L 0 :=
    (hL 0 (zero_mem_strip hρ)).continuousAt ((strip_open ρ).mem_nhds (zero_mem_strip hρ))
  have him : Tendsto (fun t => (L t).im) (𝓝 (0 : ℂ)) (𝓝 (0 : ℝ)) := by
    simpa only [ContinuousAt, Function.comp_def, hL0, Complex.zero_im] using
      Complex.continuous_im.continuousAt.comp hcont
  have hlo := him.eventually (lt_mem_nhds (show -Real.pi < (0 : ℝ) by linarith [Real.pi_pos]))
  have hhi := him.eventually (gt_mem_nhds Real.pi_pos)
  filter_upwards [(strip_open ρ).mem_nhds (zero_mem_strip hρ), hlo, hhi] with t ht hlo hhi
  rw [← hLe t ht, Complex.log_exp hlo hhi.le]

/-- The local identity propagates over the entire connected strip. -/
theorem cover_identity_of_local_identity {q R : ℕ} (a : Coord q R → ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) {T L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L (strip ρ)) (hL0 : L 0 = 0)
    (hLe : ∀ t ∈ strip ρ, Complex.exp (L t) = T (Complex.exp t))
    (hlocal : (fun z => finiteEvalComplex a z (Complex.log (T z))) =ᶠ[𝓝 1] 0) :
    EqOn (fun t => finiteEvalComplex a (Complex.exp t) (L t)) 0 (strip ρ) := by
  have he : Tendsto Complex.exp (𝓝 (0 : ℂ)) (𝓝 (1 : ℂ)) := by
    simpa using Complex.continuous_exp.tendsto 0
  have hnear : (fun t => finiteEvalComplex a (Complex.exp t) (L t)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [hlocal.comp_tendsto he, lift_eq_principal_near_zero hρ hL.continuousOn hL0 hLe]
      with t ht hlt
    simpa only [Function.comp_def, Pi.zero_apply, hlt] using ht
  exact (analytic_cover_eval a hL).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (strip_convex ρ).isPreconnected (zero_mem_strip hρ) hnear

/-- The actual analytic cover turns one local identity into infinitely many
roots at a generic point inside the annulus. The deck identities must come from
`exists_integer_deck_increment`; they are not supplied polynomial-root premises. -/
theorem impossible_local_polynomial_of_nonzero_deck {q R : ℕ}
    (a : Coord q R → ℂ) (ha : polyOfCoords a ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) {T L : ℂ → ℂ}
    (hL : AnalyticOnNhd ℂ L (strip ρ)) (hL0 : L 0 = 0)
    (hLe : ∀ t ∈ strip ρ, Complex.exp (L t) = T (Complex.exp t))
    (hw : L period ≠ 0)
    (hlocal : (fun z => finiteEvalComplex a z (Complex.log (T z))) =ᶠ[𝓝 1] 0) : False := by
  obtain ⟨w, hdeck⟩ := exists_integer_deck_increment hρ T L hL.continuousOn hLe
  have hw0 : w ≠ 0 := by
    intro hz
    have hd := hdeck 0 (zero_mem_strip hρ) 1
    simp only [hz, hL0, zero_add, one_zsmul, zero_zsmul] at hd
    exact hw hd
  obtain ⟨z, hz, hzp⟩ := exists_polynomial_specialization_ne_zero_annulus
    (polyOfCoords a) ha hρ
  let t : ℂ := Complex.log (z : ℂ)
  have ht : t ∈ strip ρ := log_mem_strip hz
  have hzt : Complex.exp t = (z : ℂ) := Complex.exp_log (Units.ne_zero z)
  let p : ℂ[X] := (polyOfCoords a).map (LaurentPolynomial.eval₂ (RingHom.id ℂ) z)
  have hall := cover_identity_of_local_identity a hρ hL hL0 hLe hlocal
  have hroot (b : ℤ) : p.IsRoot (L t + b • (w • period)) := by
    have hzero := hall (strip_add_int_period ht b)
    dsimp only at hzero
    rw [exp_add_int_period, hdeck t ht b] at hzero
    have heval := polyOfCoords_eval_finiteEvalComplex_units a z (L t + b • (w • period))
    change p.eval (L t + b • (w • period)) = 0
    rw [Polynomial.eval_map, heval]
    simpa only [hzt, Pi.zero_apply] using hzero
  apply hzp
  apply C153.WindingPolyObstruction.polynomial_eq_zero_of_integer_translate_roots p (L t)
    (w • period) _ hroot
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw0
  simpa only [period, zsmul_eq_mul] using mul_ne_zero hwc Complex.two_pi_I_ne_zero

end C153.AnnularPolynomialObstruction
