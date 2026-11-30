/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitScalarBasic

/-! General noncommuting excess shape, including the regime d < z_s. -/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

lemma sqrt_a_pos : 0<Real.sqrt P.a := Real.sqrt_pos.2 P.a_pos
lemma sqrt_a_sq : (Real.sqrt P.a)^2=P.a := Real.sq_sqrt P.a_pos.le
lemma t_pos : 0<P.t := by have := P.sqrt_a_pos; unfold t; positivity
lemma t_lt_one : P.t<1 := by
  unfold t
  apply (div_lt_one (by positivity)).2
  linarith [P.sqrt_a_pos]
lemma den_t : P.a+P.c^2*P.t=Real.sqrt P.a := by
  unfold t
  have hn : 1+Real.sqrt P.a≠0 := by positivity
  field_simp [hn]
  have ha : P.a=1-P.c^2 := rfl
  linear_combination (Real.sqrt P.a)*ha-P.sqrt_a_sq
lemma zs_mem : P.zs∈Set.Icc P.d 1 := by
  exact ⟨le_max_left _ _,max_le P.d_le_one P.t_lt_one.le⟩
lemma t_le_zs : P.t≤P.zs := le_max_right _ _
lemma L_diff (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    P.L y-P.L x=(y-x)*(P.a^2/((P.a+P.c^2*x)*(P.a+P.c^2*y))-P.a) := by
  have h := P.w_diff x y hx hy
  unfold L
  rw [show P.w y-P.a*y-(P.w x-P.a*x)=(P.w y-P.w x)-P.a*(y-x) by ring,h]
  ring
lemma L_mono_before_t : MonotoneOn P.L (Set.Icc 0 P.t) := by
  intro x hx y hy hxy
  have hdx := P.den_pos x hx.1
  have hdy := P.den_pos y hy.1
  have hxt : P.a+P.c^2*x≤Real.sqrt P.a := by
    rw [←P.den_t]; nlinarith [mul_nonneg (sq_nonneg P.c) (sub_nonneg.mpr hx.2)]
  have hyt : P.a+P.c^2*y≤Real.sqrt P.a := by
    rw [←P.den_t]; nlinarith [mul_nonneg (sq_nonneg P.c) (sub_nonneg.mpr hy.2)]
  have hprod : (P.a+P.c^2*x)*(P.a+P.c^2*y)≤P.a := by
    have h := mul_le_mul hxt hyt hdy.le P.sqrt_a_pos.le
    nlinarith [P.sqrt_a_sq]
  have hf : P.a≤P.a^2/((P.a+P.c^2*x)*(P.a+P.c^2*y)) := by
    apply (le_div_iff₀ (mul_pos hdx hdy)).2
    nlinarith [mul_le_mul_of_nonneg_left hprod P.a_pos.le]
  have h := P.L_diff x y hx.1 hy.1
  have hs := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hf)
  linarith
lemma L_antitone_after_t : AntitoneOn P.L (Set.Ici P.t) := by
  intro x hx y hy hxy
  change P.t≤x at hx
  change P.t≤y at hy
  have hx0 : 0≤x := le_trans P.t_pos.le hx
  have hy0 : 0≤y := le_trans P.t_pos.le hy
  have hdx := P.den_pos x hx0
  have hdy := P.den_pos y hy0
  have hxt : Real.sqrt P.a≤P.a+P.c^2*x := by
    rw [←P.den_t]; nlinarith [mul_nonneg (sq_nonneg P.c) (sub_nonneg.mpr hx)]
  have hyt : Real.sqrt P.a≤P.a+P.c^2*y := by
    rw [←P.den_t]; nlinarith [mul_nonneg (sq_nonneg P.c) (sub_nonneg.mpr hy)]
  have hprod : P.a≤(P.a+P.c^2*x)*(P.a+P.c^2*y) := by
    have h := mul_le_mul hxt hyt P.sqrt_a_pos.le hdx.le
    nlinarith [P.sqrt_a_sq]
  have hf : P.a^2/((P.a+P.c^2*x)*(P.a+P.c^2*y))≤P.a := by
    apply (div_le_iff₀ (mul_pos hdx hdy)).2
    nlinarith [mul_le_mul_of_nonneg_left hprod P.a_pos.le]
  have h := P.L_diff x y hx0 hy0
  have hs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (sub_nonpos.mpr hf)
  linarith
lemma L_mono_before_zs : MonotoneOn P.L (Set.Icc P.d P.zs) := by
  intro x hx y hy hxy
  by_cases hdt : P.d≤P.t
  · have hzs : P.zs=P.t := max_eq_right hdt
    exact P.L_mono_before_t ⟨le_trans P.d_pos.le hx.1,by simpa [hzs] using hx.2⟩
      ⟨le_trans P.d_pos.le hy.1,by simpa [hzs] using hy.2⟩ hxy
  · have hzs : P.zs=P.d := max_eq_left (le_of_not_ge hdt)
    have hxd : x=P.d := by have := hx.2; rw [hzs] at this; linarith [hx.1]
    have hyd : y=P.d := by have := hy.2; rw [hzs] at this; linarith [hy.1]
    simp [hxd,hyd]
lemma L_antitone_after_zs : AntitoneOn P.L (Set.Ici P.zs) := by
  intro x hx y hy hxy
  exact P.L_antitone_after_t (le_trans P.t_le_zs hx) (le_trans P.t_le_zs hy) hxy
lemma L_le_at_zs (z : ℝ) (hz : z ∈ Set.Icc P.d 1) : P.L z≤P.L P.zs := by
  rcases le_total z P.zs with h | h
  · exact P.L_mono_before_zs ⟨hz.1,h⟩ ⟨P.zs_mem.1,le_rfl⟩ h
  · exact P.L_antitone_after_zs (by change P.zs≤P.zs; rfl) h h

end C149.GeneralQubitScalar.Params
