/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitCurve

/-! The printed strict noncommuting-helper gain, for all generic controls.
The value function is the existing literal scalar maximum. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

lemma d_lt_one_of_nontracial (hpq : P.q < P.p) : P.d<1 := by
  have h := sq_pos_of_pos (sub_pos.mpr hpq)
  dsimp [d]
  nlinarith [P.hpq]

lemma a_lt_B (hc : 0 < P.c) (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    P.a<P.B z := by
  rw [P.B_formula]
  apply (lt_div_iff₀ (P.den_pos z hz)).2
  have ha : P.a=1-P.c^2 := rfl
  have hprod := mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hz1)
  nlinarith [P.a_pos, mul_pos P.a_pos hprod]

lemma L_pos_of_lt_one (hc : 0 < P.c) (z : ℝ) (hz : 0 < z) (hz1 : z < 1) :
    0<P.L z := by
  have h := mul_pos hz (sub_pos.mpr (P.a_lt_B hc z hz.le hz1))
  dsimp [L,w]
  nlinarith

/-- The unrestricted literal profile strictly beats the commuting product
benchmark at every positive input strictly below the terminal corner. -/
theorem H_strict_gain (hpq : P.q < P.p) (hc : 0 < P.c)
    (xi : ℝ) (hxi : 0 < xi) (hxis : xi < P.Cap 1) :
    P.a*min xi P.beta<P.H xi := by
  have hd1 := P.d_lt_one_of_nontracial hpq
  have hxb : xi≤P.beta := hxis.le.trans P.Cap_one_le_beta
  rw [min_eq_left hxb]
  by_cases he : xi≤P.alpha*P.d
  · rw [P.H_initial xi ⟨hxi.le,he⟩]
    exact mul_lt_mul_of_pos_right (P.a_lt_B hc P.d P.d_pos.le hd1) hxi
  · by_cases hcap : xi≤P.Cap P.d
    · have hg := P.G_middle P.d xi (le_of_not_ge he) hcap
      have hgain := P.L_pos_of_lt_one hc P.d P.d_pos hd1
      have hlow := P.G_le_H P.d xi ⟨le_rfl,P.d_le_one⟩
      rw [hg] at hlow
      nlinarith [mul_pos P.ha hgain]
    · obtain ⟨z,hz,hzx⟩ := P.exists_capacity xi ⟨(le_of_not_ge hcap),hxis.le⟩
      have hz1 : z<1 := by
        by_contra hn
        have hze : z=1 := le_antisymm hz.2 (le_of_not_gt hn)
        rw [hze] at hzx
        linarith
      have hgain := P.L_pos_of_lt_one hc z (P.d_pos.trans_le hz.1) hz1
      have hg := P.G_at_capacity z hz.1
      have hlow := P.G_le_H z xi hz
      rw [←hzx,hg,P.Y_eq] at hlow
      rw [←hzx]
      nlinarith [mul_pos P.ha hgain]

end C149.GeneralQubitScalar.Params
