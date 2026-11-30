/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitCurve

/-!
Scalar support inequalities for the initial, matched and linear early branches.
-/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

/-- The literal scalar support inequalities used in the physical rank bound. -/
def IsScalarSupport (lam intercept : ℝ) : Prop :=
  0 ≤ lam ∧ 0 ≤ intercept ∧ P.beta * max 0 (P.a-lam) ≤ intercept ∧
  ∀ z∈Set.Icc P.d 1,
    P.alpha * max 0 (P.B z-lam)*z +
      (P.beta-P.alpha)*max 0 (P.a-lam)*P.m z ≤ intercept

lemma B_le_one (z : ℝ) (hz : 0 ≤ z) : P.B z≤1 := by
  rw [P.B_formula]
  apply (div_le_one (P.den_pos z hz)).2
  nlinarith [mul_nonneg (sq_nonneg P.c) hz]

lemma w_tangent (v z : ℝ) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    P.w z ≤ P.w v+(P.B v)^2*(z-v) := by
  have hvd := P.den_pos v hv
  have hzd := P.den_pos z hz
  have hsq : 0≤P.a^2*P.c^2*(z-v)^2 := by positivity
  have he : P.w v+(P.B v)^2*(z-v)-P.w z=
      P.a^2*P.c^2*(z-v)^2/((P.a+P.c^2*v)^2*(P.a+P.c^2*z)) := by
    unfold w
    simp only [P.B_formula,div_pow]
    generalize hA : P.a+P.c^2*v=A at hvd ⊢
    generalize hC : P.a+P.c^2*z=C at hzd ⊢
    field_simp [ne_of_gt hvd,ne_of_gt hzd]
    rw [←hA,←hC]
    ring
  have hp : 0≤P.a^2*P.c^2*(z-v)^2/((P.a+P.c^2*v)^2*(P.a+P.c^2*z)) := by positivity
  linarith

lemma B_sq_ge_a (v : ℝ) (hv : v ∈ Set.Icc 0 P.t) : P.a≤(P.B v)^2 := by
  have hvd := P.den_pos v hv.1
  have hden : P.a+P.c^2*v≤Real.sqrt P.a := by
    rw [←P.den_t]
    nlinarith [mul_nonneg (sq_nonneg P.c) (sub_nonneg.mpr hv.2)]
  have hs : (P.a+P.c^2*v)^2≤P.a := by
    nlinarith [P.sqrt_a_sq,P.sqrt_a_pos]
  rw [P.B_formula,div_pow]
  apply (le_div_iff₀ (sq_pos_of_pos hvd)).2
  nlinarith [mul_le_mul_of_nonneg_left hs P.a_pos.le]

lemma scalarSupport_initial : P.IsScalarSupport (P.B P.d) 0 := by
  have hba := P.a_le_B P.d ⟨P.d_pos.le,P.d_le_one⟩
  have hmax : max 0 (P.a-P.B P.d)=0 := max_eq_left (by linarith)
  refine ⟨(P.B_pos P.d P.d_pos.le).le,le_rfl,?_,?_⟩
  · simp [hmax]
  · intro z hz
    have hb := P.B_antitone P.d_pos.le (le_trans P.d_pos.le hz.1) hz.1
    have hm : max 0 (P.B z-P.B P.d)=0 := max_eq_left (by linarith)
    simp [hm,hmax]

lemma scalarSupport_matched (v : ℝ) (hv : v ∈ Set.Icc P.d P.t) :
    P.IsScalarSupport ((P.B v)^2) (P.alpha*(P.w v-(P.B v)^2*v)) := by
  have hv0 : 0≤v := le_trans P.d_pos.le hv.1
  have hb0 := (P.B_pos v hv0).le
  have hb1 := P.B_le_one v hv0
  have hbb : (P.B v)^2≤P.B v := by nlinarith
  have hi : 0≤P.w v-(P.B v)^2*v := by
    unfold w
    nlinarith [mul_nonneg (sub_nonneg.mpr hbb) hv0]
  have hba := P.B_sq_ge_a v ⟨hv0,hv.2⟩
  have hmax : max 0 (P.a-(P.B v)^2)=0 := max_eq_left (by linarith)
  refine ⟨sq_nonneg _,mul_nonneg P.ha.le hi,?_,?_⟩
  · simpa only [hmax,mul_zero] using mul_nonneg P.ha.le hi
  · intro z hz
    have hz0 : 0≤z := le_trans P.d_pos.le hz.1
    have ht := P.w_tangent v z hv0 hz0
    rw [hmax]
    simp only [mul_zero,zero_mul,add_zero]
    by_cases hB : P.B z≤(P.B v)^2
    · rw [max_eq_left (sub_nonpos.mpr hB)]
      simp only [mul_zero,zero_mul]
      exact mul_nonneg P.ha.le hi
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hB))]
      have h := mul_le_mul_of_nonneg_left ht P.ha.le
      unfold w at h ⊢
      nlinarith

lemma scalarSupport_linear : P.IsScalarSupport P.a (P.alpha*P.L P.zs) := by
  have hi := mul_nonneg P.ha.le (P.L_nonneg P.zs ⟨le_trans P.d_pos.le P.zs_mem.1,P.zs_mem.2⟩)
  refine ⟨P.a_pos.le,hi,?_,?_⟩
  · simpa using hi
  · intro z hz
    have hb := P.a_le_B z ⟨le_trans P.d_pos.le hz.1,hz.2⟩
    rw [max_eq_right (sub_nonneg.mpr hb)]
    simp only [sub_self,max_self,mul_zero,zero_mul,add_zero]
    have h := mul_le_mul_of_nonneg_left (P.L_le_at_zs z hz) P.ha.le
    unfold L w at h ⊢
    nlinarith

/-- An actual supporting threshold exists throughout the first three source branches. -/
theorem exists_early_support (xi : ℝ) (hxi : xi ∈ Set.Icc 0 (P.Cap P.zs)) :
    ∃ lam intercept, P.IsScalarSupport lam intercept ∧ intercept+lam*xi=P.H xi := by
  by_cases h1 : xi≤P.alpha*P.d
  · refine ⟨P.B P.d,0,P.scalarSupport_initial,?_⟩
    rw [P.H_initial xi ⟨hxi.1,h1⟩]
    ring
  · by_cases h2 : xi≤P.alpha*P.zs
    · let v := xi/P.alpha
      have hvd : P.d≤v := (le_div_iff₀ P.ha).2 (by nlinarith [le_of_not_ge h1])
      have hvzs : v≤P.zs := (div_le_iff₀ P.ha).2 (by nlinarith)
      have hdt : P.d<P.t := by
        by_contra h
        have he : P.zs=P.d := max_eq_left (le_of_not_gt h)
        rw [he] at h2
        exact h1 h2
      have hvt : v≤P.t := by simpa [zs,max_eq_right hdt.le] using hvzs
      refine ⟨(P.B v)^2,P.alpha*(P.w v-(P.B v)^2*v),P.scalarSupport_matched v ⟨hvd,hvt⟩,?_⟩
      rw [P.H_matched xi ⟨le_of_not_ge h1,h2⟩]
      have he : P.alpha*v=xi := by dsimp [v]; field_simp [ne_of_gt P.ha]
      change _=P.alpha*P.w v
      nlinarith
    · refine ⟨P.a,P.alpha*P.L P.zs,P.scalarSupport_linear,?_⟩
      rw [P.H_linear xi ⟨le_of_not_ge h2,hxi.2⟩]
      ring

end C149.GeneralQubitScalar.Params
