/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.Compact

/-! Compact scalar support for the DRE46 qubit profile. -/

@[expose] public section

noncomputable section
namespace C149.DRE46Scalar

/-- The constant slope coefficient in the scalar objective. -/
abbrev a : ℝ := 3/4
/-- The lower endpoint of the allowed angle-coordinate interval. -/
abbrev d : ℝ := 16/25
/-- The exact scalar support value at multiplier `a`. -/
abbrev mu : ℝ := 108/2275

/-- The angle-dependent coefficient of the angle coordinate. -/
def B (z : ℝ) : ℝ := 3/(3+z)
/-- The maximal companion mass allowed by the angle coordinate. -/
def mcap (z : ℝ) : ℝ := (z+Real.sqrt (z*(z-d)))/2
/-- The scalar objective for a multiplier and an angle coordinate. -/
def S (lam z : ℝ) : ℝ := (B z-lam)*z+(a-lam)*mcap z

/-- The image of the admissible closed angle interval under the objective. -/
def angleValues (lam : ℝ) : Set ℝ := S lam '' Set.Icc d 1
/-- The supremum of objective values on the admissible angle interval. -/
def angleMax (lam : ℝ) : ℝ := sSup (angleValues lam)
/-- The support envelope of the zero, linear, and angle branches. -/
def Phi (lam : ℝ) : ℝ := max 0 (max (2*(a-lam)) (angleMax lam))

theorem continuousOn_S (lam : ℝ) : ContinuousOn (S lam) (Set.Icc d 1) := by
  have hB : ContinuousOn B (Set.Icc d 1) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
    intro z hz
    have : 0 < (3:ℝ)+z := by have := hz.1; dsimp [d] at *; linarith
    exact ne_of_gt this
  have hm : ContinuousOn mcap (Set.Icc d 1) := by
    exact (continuousOn_id.add
      (continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).sqrt).div_const 2
  exact ((hB.sub continuousOn_const).mul continuousOn_id).add
    (continuousOn_const.mul hm)

theorem angleValues_nonempty (lam : ℝ) : (angleValues lam).Nonempty := by
  exact ⟨S lam d, d, ⟨le_rfl, by norm_num [d]⟩, rfl⟩

theorem angleValues_bddAbove (lam : ℝ) : BddAbove (angleValues lam) := by
  exact isCompact_Icc.bddAbove_image (continuousOn_S lam)

theorem le_angleMax (lam z : ℝ) (hz : z ∈ Set.Icc d 1) :
    S lam z ≤ angleMax lam := by
  exact le_csSup (angleValues_bddAbove lam) ⟨z,hz,rfl⟩

theorem angleMax_le (lam P : ℝ)
    (hP : ∀ z ∈ Set.Icc d 1, S lam z ≤ P) : angleMax lam ≤ P := by
  apply csSup_le (angleValues_nonempty lam)
  rintro y ⟨z,hz,rfl⟩
  exact hP z hz

theorem angleMax_attained (lam : ℝ) :
    ∃ v ∈ Set.Icc d 1, angleMax lam = S lam v := by
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc d (1:ℝ)).Nonempty from ⟨d,le_rfl,by norm_num [d]⟩)
    (continuousOn_S lam)
  refine ⟨v,hv,le_antisymm ?_ (le_angleMax lam v hv)⟩
  exact angleMax_le lam (S lam v) (fun z hz => hmax hz)

theorem Phi_nonneg (lam : ℝ) : 0 ≤ Phi lam := le_max_left _ _

theorem two_h_le_Phi (lam : ℝ) : 2*(a-lam) ≤ Phi lam := by
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem S_le_Phi (lam z : ℝ) (hz : z ∈ Set.Icc d 1) :
    S lam z ≤ Phi lam := by
  exact (le_angleMax lam z hz).trans
    ((le_max_right _ _).trans (le_max_right _ _))

theorem Phi_eq_of_maximizer (lam v : ℝ)
    (hv : v ∈ Set.Icc d 1)
    (hmax : ∀ z ∈ Set.Icc d 1, S lam z ≤ S lam v)
    (hzero : 0 ≤ S lam v) (hprod : 2 * (a - lam) ≤ S lam v) :
    Phi lam = S lam v := by
  apply le_antisymm
  · exact max_le hzero (max_le hprod (angleMax_le lam (S lam v) hmax))
  · exact S_le_Phi lam v hv

theorem a_le_B (z : ℝ) (hz : z ∈ Set.Icc d 1) : a ≤ B z := by
  have hd : 0 < (3:ℝ)+z := by have := hz.1; dsimp [d] at *; linarith
  change (3/4:ℝ) ≤ 3/(3+z)
  apply (le_div_iff₀ hd).2
  nlinarith [hz.2]

/-- Scalar endpoint join only; the matrix endpoint is imported separately. -/
theorem endpoint_difference (z : ℝ) (hz : z ∈ Set.Icc d 1) :
    S a d-S a z=(z-d)*(a-9/((3+z)*(3+d))) := by
  have hzden : (3:ℝ)+z ≠ 0 := by
    have := hz.1; dsimp [d] at *; linarith
  simp only [S,sub_self,zero_mul,add_zero,B]
  norm_num [a,d]
  field_simp [hzden]
  ring

theorem endpoint_value : S a d=mu := by
  norm_num [S,B,a,d,mu]

theorem Phi_endpoint : Phi a=mu := by
  have hmax : ∀ z ∈ Set.Icc d 1, S a z ≤ S a d := by
    intro z hz
    have hzd : 0 ≤ z-d := sub_nonneg.mpr hz.1
    have hden : 0 < (3+z)*(3+d) := by
      have := hz.1; dsimp [d] at *; positivity
    have hb : (9:ℝ)/((3+z)*(3+d)) ≤ a := by
      apply (div_le_iff₀ hden).2
      have := hz.1; dsimp [a,d] at *; nlinarith
    have he := endpoint_difference z hz
    have hp := mul_nonneg hzd (sub_nonneg.mpr hb)
    linarith
  have hp := Phi_eq_of_maximizer a d
    ⟨le_rfl,by norm_num [d]⟩ hmax
    (by rw [endpoint_value]; norm_num [mu])
    (by rw [endpoint_value]; norm_num [a,mu])
  exact hp.trans endpoint_value

end C149.DRE46Scalar
