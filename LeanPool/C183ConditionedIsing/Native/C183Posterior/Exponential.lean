/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C183ConditionedIsing.Native.C183Posterior.Actual
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

/-! Exponential moments under the finite observation posterior. -/

@[expose] public section
namespace C183Posterior
open C183Dipole C183Unsigned C183X Finset unitInterval
noncomputable section

variable {L : ℕ} [NeZero L]

open scoped Classical in
private def rowBase (p : I) : ℝ := (Real.log (p:ℝ)+Real.log (1-(p:ℝ)))/2

open scoped Classical in
theorem half_log_odds_ratio (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) :
    halfLogOdds p=Real.log ((p:ℝ)/(1-(p:ℝ)))/2 := by
  rw [halfLogOdds,Real.log_div hp.ne' (sub_pos.mpr hq).ne']

open scoped Classical in
private theorem bit_mass_exp (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1) (b : Bool) :
    bitMass p b=Real.exp (rowBase p + halfLogOdds p*spin b) := by
  cases b
  · have E : rowBase p+halfLogOdds p*spin false=Real.log (1-(p:ℝ)) := by
      change rowBase p+halfLogOdds p*(-1)=_
      unfold rowBase halfLogOdds
      ring
    rw [E,Real.exp_log (sub_pos.mpr hq)]
    rfl
  · have E : rowBase p+halfLogOdds p*spin true=Real.log (p:ℝ) := by
      change rowBase p+halfLogOdds p*1=_
      unfold rowBase halfLogOdds
      ring
    rw [E,Real.exp_log hp]
    rfl

open scoped Classical in
private theorem row_mass_exp (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (a : Mark L) (y : ZMod L) (d : Bool) :
    rowMass p a y d =
      Real.exp ((L:ℝ)*rowBase p+spin d*(halfLogOdds p*rowScore (canon a) y)) := by
  unfold rowMass
  simp_rw [bit_mass_exp p hp hq,← Real.exp_sum]
  congr 1
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,spin_turn]
  change (L:ℝ)*rowBase p + (∑ x : ZMod L,
    halfLogOdds p*(spin d*spin (canon a x y))) = _
  unfold rowScore
  rw [mul_sum,mul_sum]
  apply congrArg ((L:ℝ)*rowBase p + ·)
  apply sum_congr rfl
  intro x _
  ring

open scoped Classical in
private theorem row_normalizer_exp (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (a : Mark L) (y : ZMod L) :
    rowNormalizer p a y = Real.exp ((L:ℝ)*rowBase p) *
        (2*Real.cosh (halfLogOdds p*rowScore (canon a) y)) := by
  unfold rowNormalizer
  rw [row_mass_exp p hp hq,row_mass_exp p hp hq]
  let z := halfLogOdds p*rowScore (canon a) y
  change Real.exp ((L:ℝ)*rowBase p+1*z) + Real.exp ((L:ℝ)*rowBase p+(-1)*z) =
    Real.exp ((L:ℝ)*rowBase p)*(2*Real.cosh z)
  rw [one_mul,neg_one_mul,Real.exp_add,Real.exp_add,←mul_add,Real.cosh_eq]
  ring

open scoped Classical in
/-- Actual posterior row probability in the normalized exponential form
from the original inference argument. -/
theorem actual_row_posterior_exponential (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    (a : Mark L) (y : ZMod L) (d : Bool) :
    rowPosterior p a y d =
      Real.exp (spin d * (halfLogOdds p*rowScore (canon a) y)) /
        (2*Real.cosh (halfLogOdds p*rowScore (canon a) y)) := by
  rw [rowPosterior,row_normalizer_exp p hp hq,row_mass_exp p hp hq,Real.exp_add]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

open scoped Classical in
/-- Data-only readback of the original conditional product law and actual
domino current, displaying the exponential posterior weights. -/
theorem actual_conditioned_native_exponential_law (p : I) (hp : 0 < (p : ℝ)) (hq : (p : ℝ) < 1)
    {t : ℝ} (t0 : 0 < t) (a : Mark L) (F : Code L → ℝ → ℝ) :
    0 < observedMass p t a ∧
      conditioned p t a (fun b => F (orientation b) (verticalCurrent b)) =
      ∑ d : Code L, (∏ y, Real.exp (spin (d y)*
          (halfLogOdds p*rowScore (readCanonical (observed t a)) y)) /
          (2*Real.cosh (halfLogOdds p*rowScore (readCanonical (observed t a)) y))) *
        F d (∑ y, spin (d y)*rowCurrent (readCanonical (observed t a)) y) := by
  rw [read_canonical_actual t0]
  obtain ⟨E,J⟩ := actual_conditioned_native_joint_law p hp hq t0 a F
  refine ⟨E,?_⟩
  simpa only [actual_row_posterior_exponential p hp hq,canonicalWeight] using J

end
end C183Posterior
