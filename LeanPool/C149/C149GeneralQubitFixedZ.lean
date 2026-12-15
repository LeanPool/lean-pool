/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitScalarShape

/-!
Formulas and bounds for the scalar increment at fixed overlap on each branch.
-/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
open C149.DRE44.QubitPhysicalProfileLower
variable (P : C149.GeneralQubitScalar.Params)

lemma G_formula (z xi : ℝ) : P.G z xi=
    P.B z*min xi (P.alpha*z)+P.a*min (max (xi-P.alpha*z) 0) ((P.beta-P.alpha)*P.m z) := rfl
lemma increment_nonneg (z : ℝ) (hz : P.d ≤ z) : 0≤(P.beta-P.alpha)*P.m z := by
  have hz0 : 0≤z := le_trans P.d_pos.le hz
  have hm : 0≤P.m z := by rw [P.m_formula]; positivity
  exact mul_nonneg (sub_nonneg.mpr P.hab) hm
lemma G_early (z xi : ℝ) (hz : P.d ≤ z) (hxi : xi ≤ P.alpha * z) :
    P.G z xi=P.B z*xi := by
  rw [P.G_formula,min_eq_left hxi,max_eq_right (sub_nonpos.mpr hxi),
    min_eq_left (P.increment_nonneg z hz)]
  ring
lemma G_middle (z xi : ℝ)
    (hlo : P.alpha * z ≤ xi) (hhi : xi ≤ P.Cap z) :
    P.G z xi=P.a*xi+P.alpha*P.L z := by
  have hi : xi-P.alpha*z≤(P.beta-P.alpha)*P.m z := by
    change xi≤P.alpha*z+(P.beta-P.alpha)*P.m z at hhi
    linarith
  rw [P.G_formula,min_eq_right hlo,max_eq_left (sub_nonneg.mpr hlo),min_eq_left hi]
  unfold L w
  ring
lemma G_late (z xi : ℝ) (hz : P.d ≤ z) (hxi : P.Cap z ≤ xi) :
    P.G z xi=P.Y z := by
  have hlo := le_trans (P.Cap_ge z hz) hxi
  have hi : (P.beta-P.alpha)*P.m z≤xi-P.alpha*z := by
    change P.alpha*z+(P.beta-P.alpha)*P.m z≤xi at hxi
    linarith
  rw [P.G_formula,min_eq_right hlo,max_eq_left (sub_nonneg.mpr hlo),min_eq_right hi]
  change P.B z*(P.alpha*z)+P.a*((P.beta-P.alpha)*P.m z)=
    P.alpha*z*P.B z+(P.beta-P.alpha)*P.a*P.m z
  ring
lemma G_le_Y (z xi : ℝ) (hz : z ∈ Set.Icc P.d 1) : P.G z xi≤P.Y z := by
  have hB := P.B_pos z (le_trans P.d_pos.le hz.1)
  have h1 := mul_le_mul_of_nonneg_left (min_le_right xi (P.alpha*z)) hB.le
  have h2 := mul_le_mul_of_nonneg_left
    (min_le_right (max (xi-P.alpha*z) 0) ((P.beta-P.alpha)*P.m z)) P.a_pos.le
  rw [P.G_formula]
  change _≤P.alpha*z*P.B z+(P.beta-P.alpha)*P.a*P.m z
  nlinarith
lemma G_le_line (z xi : ℝ) (hz : z ∈ Set.Icc P.d 1) :
    P.G z xi≤P.a*xi+P.alpha*P.L z := by
  by_cases he : xi≤P.alpha*z
  · rw [P.G_early z xi hz.1 he]
    have hb := P.a_le_B z ⟨le_trans P.d_pos.le hz.1,hz.2⟩
    have hp := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr he)
    unfold L w
    nlinarith
  · have hlo := le_of_not_ge he
    have h1 : min (max (xi-P.alpha*z) 0) ((P.beta-P.alpha)*P.m z)≤xi-P.alpha*z := by
      rw [max_eq_left (sub_nonneg.mpr hlo)]
      exact min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_left h1 P.a_pos.le
    rw [P.G_formula,min_eq_right hlo]
    unfold L w
    nlinarith
lemma G_le_B_input (z xi : ℝ) (hz : z ∈ Set.Icc P.d 1) : P.G z xi≤P.B z*xi := by
  by_cases he : xi≤P.alpha*z
  · rw [P.G_early z xi hz.1 he]
  · have hlo := le_of_not_ge he
    have h := P.G_le_line z xi hz
    have hb := P.a_le_B z ⟨le_trans P.d_pos.le hz.1,hz.2⟩
    have hp := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hlo)
    unfold L w at h
    nlinarith
lemma G_at_capacity (z : ℝ) (hz : P.d ≤ z) : P.G z (P.Cap z)=P.Y z :=
  P.G_late z (P.Cap z) hz le_rfl
lemma G_le_H (z xi : ℝ) (hz : z ∈ Set.Icc P.d 1) : P.G z xi≤P.H xi := by
  have hb : BddAbove ((fun z => P.G z xi) '' Set.Icc P.d 1) := by
    refine ⟨P.Y 1,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact le_trans (P.G_le_Y w xi hw)
      (P.Y_mono hw.1 P.d_le_one hw.2)
  have h := le_csSup hb (show P.G z xi∈((fun v => P.G v xi) '' Set.Icc P.d 1) from ⟨z,hz,rfl⟩)
  exact le_trans h (le_max_right _ _)
lemma H_le (xi value : ℝ) (hp : P.a * min xi P.beta ≤ value)
    (hg : ∀ z ∈ Set.Icc P.d 1, P.G z xi ≤ value) : P.H xi≤value := by
  apply max_le hp
  obtain ⟨z,hz,he⟩ := exists_angleMaximum P.p P.q P.c P.alpha P.beta xi
    P.hp P.hq P.hpq P.hc P.hc1
  rw [←he]
  exact hg z hz

end C149.GeneralQubitScalar.Params
