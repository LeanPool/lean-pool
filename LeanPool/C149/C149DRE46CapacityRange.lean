/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE46ScalarSquare

/-! Literal DRE46 capacity coordinate and its closed input interval.
The endpoint d is used only in C, never in the interior SQ/slope theorem.
This module is purely scalar and assumes neither capacity monotonicity nor a
physical optimizer. Source: SCALAR_JOIN.md, section 4, equation (46.7). -/

@[expose] public section

noncomputable section
namespace C149.DRE46Scalar

theorem C_eq_radical (z : ℝ) : C z = (3*z+R z)/2 := by
  unfold C mcap R
  ring

theorem continuous_C : Continuous C := by
  unfold C mcap
  fun_prop

theorem continuousOn_C : ContinuousOn C (Set.Icc d z1) :=
  continuous_C.continuousOn

theorem C_at_d : C d = 24/25 := by
  norm_num [C,mcap,d]

/-- The source radical branch at z1 has its positive sign proved explicitly. -/
theorem R_at_z1 : R z1 = (3*Real.sqrt 41-13)/100 := by
  have hs0 := Real.sqrt_nonneg (41:ℝ)
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 41 by norm_num)
  have hslo : (32/5:ℝ) < Real.sqrt 41 := by nlinarith
  have hnonneg : 0 ≤ (3*Real.sqrt (41:ℝ)-13)/100 := by linarith
  have hsquare : z1*(z1-d) = ((3*Real.sqrt 41-13)/100)^2 := by
    dsimp [z1,d]
    nlinarith [hs2]
  unfold R
  rw [hsquare,Real.sqrt_sq_eq_abs,abs_of_nonneg hnonneg]

theorem C_at_z1 : C z1 = 1 := by
  rw [C_eq_radical,R_at_z1]
  dsimp [z1]
  ring

/-- Every input in the closed source interval has a capacity parameter. -/
theorem capacity_range (xi : ℝ) (hxi : xi ∈ Set.Icc (24 / 25 : ℝ) 1) :
    ∃ v ∈ Set.Icc d z1, C v = xi := by
  have hdz : d ≤ z1 := by have := z1_bounds.1; dsimp [d]; linarith
  have hvalues : xi ∈ Set.Icc (C d) (C z1) := by
    simpa only [C_at_d,C_at_z1] using hxi
  exact intermediate_value_Icc hdz continuousOn_C hvalues

/-- Inputs strictly above C(d) admit a parameter in the SQ-valid interior. -/
theorem capacity_range_strict (xi : ℝ) (hxi : (24 / 25 : ℝ) < xi) (hxi1 : xi ≤ 1) :
    ∃ v ∈ Set.Ioc d z1, C v = xi := by
  obtain ⟨v,hv,hCv⟩ := capacity_range xi ⟨hxi.le,hxi1⟩
  refine ⟨v,⟨?_,hv.2⟩,hCv⟩
  by_contra hn
  have hvd : v=d := le_antisymm (le_of_not_gt hn) hv.1
  rw [hvd,C_at_d] at hCv
  linarith

end C149.DRE46Scalar
