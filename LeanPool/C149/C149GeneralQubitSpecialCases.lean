/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitCapacityInverse

/-! Printed degenerate controls, and actual inverse-domain safety. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

lemma inverse_denominator_ne_zero (xi : ℝ)
    (hxi : xi ∈ Set.Icc (P.Cap P.d) (P.Cap 1)) :
    let D := (P.alpha+P.beta)*xi-(P.beta-P.alpha)^2*P.d/4
    D+Real.sqrt (D^2-4*P.alpha*P.beta*xi^2)≠0 := by
  dsimp only
  intro hzero
  have he : P.capInv xi=0 := by
    change 2*xi^2/(_+Real.sqrt _)=0
    rw [hzero,div_zero]
  have hm := (P.capInv_mem xi hxi).1
  rw [he] at hm
  linarith [P.d_pos]
lemma Cap_equalfloor (he : P.beta = P.alpha) (z : ℝ) : P.Cap z=P.alpha*z := by
  simp [Cap,C149.ScalarSupportMax.capacity,he]
lemma G_equalfloor (he : P.beta = P.alpha) (z xi : ℝ) :
    P.G z xi=P.B z*min xi (P.alpha*z) := by
  rw [P.G_formula,he,sub_self,zero_mul,min_eq_right (le_max_right _ _)]
  ring
lemma H_equalfloor_middle_at (he : P.beta = P.alpha) (v : ℝ)
    (hv : v ∈ Set.Icc P.d 1) : P.H (P.alpha*v)=P.alpha*P.w v := by
  have hv0 : 0≤v := le_trans P.d_pos.le hv.1
  have hev : P.G v (P.alpha*v)=P.alpha*P.w v := by
    rw [P.G_equalfloor he,min_self]
    unfold w
    ring
  apply le_antisymm
  · apply P.H_le
    · have h1 := mul_le_mul_of_nonneg_left (min_le_left (P.alpha*v) P.beta) P.a_pos.le
      have h2 := mul_le_mul_of_nonneg_right (P.a_le_B v ⟨hv0,hv.2⟩)
        (mul_nonneg P.ha.le hv0)
      unfold w
      nlinarith
    · intro z hz
      rw [P.G_equalfloor he]
      rcases le_total z v with hzv | hvz
      · have hα := mul_le_mul_of_nonneg_left hzv P.ha.le
        rw [min_eq_right hα]
        have h := mul_le_mul_of_nonneg_left
          (P.w_strictMono.monotoneOn (le_trans P.d_pos.le hz.1) hv0 hzv) P.ha.le
        unfold w at h ⊢
        nlinarith
      · have hα := mul_le_mul_of_nonneg_left hvz P.ha.le
        rw [min_eq_left hα]
        have h := mul_le_mul_of_nonneg_right
          (P.B_antitone hv0 (le_trans P.d_pos.le hz.1) hvz)
          (mul_nonneg P.ha.le hv0)
        unfold w
        nlinarith
  · rw [←hev]
    exact P.G_le_H v (P.alpha*v) hv
lemma H_equalfloor_middle (he : P.beta = P.alpha) (xi : ℝ)
    (hxi : xi ∈ Set.Icc (P.alpha * P.d) P.alpha) :
    P.H xi=P.a*xi/(P.a+P.c^2*xi/P.alpha) := by
  let v := xi/P.alpha
  have hv : v∈Set.Icc P.d 1 := by
    constructor
    · exact (le_div_iff₀ P.ha).2 (by nlinarith [hxi.1])
    · exact (div_le_iff₀ P.ha).2 (by nlinarith [hxi.2])
  have hav : P.alpha*v=xi := by dsimp [v]; field_simp [ne_of_gt P.ha]
  have hh := P.H_equalfloor_middle_at he v hv
  rw [hav] at hh
  rw [hh]
  calc
    P.alpha*P.w v = P.a*(P.alpha*v)/(P.a+P.c^2*v) := by
      rw [w,P.B_formula]
      ring
    _ = _ := by rw [hav]; dsimp [v]; congr 1 ; ring
lemma H_equalfloor_initial (xi : ℝ)
    (hxi : xi ∈ Set.Icc 0 (P.alpha * P.d)) : P.H xi=P.B P.d*xi := P.H_initial xi hxi
lemma H_equalfloor_plateau (he : P.beta = P.alpha) (xi : ℝ) (hxi : P.alpha ≤ xi) :
    P.H xi=P.a*P.alpha := by
  rw [←he] at hxi ⊢
  exact P.H_plateau xi hxi
lemma H_tracial (he : P.p = P.q) (xi : ℝ) : P.H xi=P.a*min xi P.beta := by
  have hd : P.d=1 := by dsimp [d]; nlinarith [P.hpq]
  apply le_antisymm
  · apply P.H_le _ _ le_rfl
    intro z hz
    have hz1 : z=1 := by rw [hd] at hz; exact le_antisymm hz.2 hz.1
    subst z
    have h1 := P.G_le_B_input 1 xi ⟨by rw [hd],le_rfl⟩
    rw [P.B_one] at h1
    have h2 := P.G_le_Y 1 xi ⟨by rw [hd],le_rfl⟩
    rw [P.Y_one] at h2
    have h3 := mul_le_mul_of_nonneg_left P.Cap_one_le_beta P.a_pos.le
    by_cases hh : xi≤P.beta
    · rw [min_eq_left hh]; exact h1
    · rw [min_eq_right (le_of_not_ge hh)]
      exact le_trans h2 h3
  · exact le_max_left _ _

end C149.GeneralQubitScalar.Params
