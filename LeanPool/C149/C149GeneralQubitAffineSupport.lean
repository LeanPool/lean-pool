/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitEarlySupport
public import Mathlib.Analysis.Convex.Function

/-!
Affine support inequalities and concavity for the scalar qubit profile.
-/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

lemma coefficient_cost_bound (r x cap : ℝ) (hx : 0 ≤ x) (hc : x ≤ cap) :
    r*x ≤ max 0 r*cap := mul_le_mul (le_max_right _ _) hc hx (le_max_left _ _)

lemma G_support_bound (lam intercept z xi : ℝ) (hs : P.IsScalarSupport lam intercept)
    (hz : z ∈ Set.Icc P.d 1) (hxi : 0 ≤ xi) : P.G z xi ≤ intercept+lam*xi := by
  let x := min xi (P.alpha*z)
  let y := min (max (xi-P.alpha*z) 0) ((P.beta-P.alpha)*P.m z)
  have hz0 : 0 ≤ z := le_trans P.d_pos.le hz.1
  have hcap0 : 0 ≤ P.alpha*z := mul_nonneg P.ha.le hz0
  have hx0 : 0 ≤ x := le_min hxi hcap0
  have hxcap : x ≤ P.alpha*z := min_le_right _ _
  have hy0 : 0 ≤ y := le_min (le_max_right _ _) (P.increment_nonneg z hz.1)
  have hycap : y ≤ (P.beta-P.alpha)*P.m z := min_le_right _ _
  have hsum : x+y ≤ xi := by
    by_cases h : xi ≤ P.alpha*z
    · have hy : y=0 := by
        dsimp [y]
        rw [max_eq_right (sub_nonpos.mpr h),min_eq_left (P.increment_nonneg z hz.1)]
      dsimp [x]
      rw [min_eq_left h,hy]
      linarith
    · have h' := le_of_not_ge h
      have hy : y ≤ xi-P.alpha*z := by
        dsimp [y]
        rw [max_eq_left (sub_nonneg.mpr h')]
        exact min_le_left _ _
      dsimp [x]
      rw [min_eq_right h']
      linarith
  have h1 := coefficient_cost_bound (P.B z-lam) x (P.alpha*z) hx0 hxcap
  have h2 := coefficient_cost_bound (P.a-lam) y ((P.beta-P.alpha)*P.m z) hy0 hycap
  have h3 := hs.2.2.2 z hz
  have hl := mul_le_mul_of_nonneg_left hsum hs.1
  change P.B z*x+P.a*y ≤ intercept+lam*xi
  nlinarith

lemma H_support_bound (lam intercept xi : ℝ) (hs : P.IsScalarSupport lam intercept)
    (hxi : 0 ≤ xi) : P.H xi ≤ intercept+lam*xi := by
  apply P.H_le
  · have hx0 : 0 ≤ min xi P.beta := le_min hxi P.beta_pos.le
    have h1 := coefficient_cost_bound (P.a-lam) (min xi P.beta) P.beta hx0 (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left (min_le_left xi P.beta) hs.1
    have h3 := hs.2.2.1
    nlinarith
  · intro z hz
    exact P.G_support_bound lam intercept z xi hs hz hxi

lemma concaveOn_of_affine_support (s : Set ℝ) (f : ℝ → ℝ) (hs : Convex ℝ s)
    (h : ∀ x ∈ s, ∃ lam intercept, intercept + lam * x = f x ∧
      ∀ y ∈ s, f y ≤ intercept + lam * y) : ConcaveOn ℝ s f := by
  refine ⟨hs,?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : a * x + b * y ∈ s := by
    simpa only [smul_eq_mul] using hs hx hy ha hb hab
  obtain ⟨lam, intercept, he, hsup⟩ := h (a * x + b * y) hxy
  have hx' := mul_le_mul_of_nonneg_left (hsup x hx) ha
  have hy' := mul_le_mul_of_nonneg_left (hsup y hy) hb
  simp only [smul_eq_mul]
  have hI : a * intercept + b * intercept = intercept := by
    nlinarith [congrArg (fun t : ℝ => t * intercept) hab]
  nlinarith

lemma concaveOn_H_early : ConcaveOn ℝ (Set.Icc 0 (P.Cap P.zs)) P.H := by
  apply concaveOn_of_affine_support _ _ (convex_Icc _ _)
  intro x hx
  obtain ⟨lam,intercept,hs,he⟩ := P.exists_early_support x hx
  exact ⟨lam,intercept,he,fun y hy =>  P.H_support_bound lam intercept y hs hy.1⟩

lemma H_le_saturation (xi : ℝ) : P.H xi ≤ P.a*P.beta := by
  apply P.H_le
  · exact mul_le_mul_of_nonneg_left (min_le_right _ _) P.a_pos.le
  · intro z hz
    have h1 := P.G_le_Y z xi hz
    have h2 := P.Y_mono hz.1 P.d_le_one hz.2
    rw [P.Y_one] at h2
    exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left P.Cap_one_le_beta P.a_pos.le)

lemma scalarSupport_equalfloor (he : P.beta = P.alpha) (v : ℝ) (hv : v ∈ Set.Icc P.d 1) :
    P.IsScalarSupport ((P.B v)^2) (P.alpha*(P.w v-(P.B v)^2*v)) := by
  have hv0 : 0 ≤ v := le_trans P.d_pos.le hv.1
  have hb0 := (P.B_pos v hv0).le
  have hb1 := P.B_le_one v hv0
  have hbb : (P.B v)^2 ≤ P.B v := by nlinarith
  have hi : 0 ≤ P.w v-(P.B v)^2*v := by
    unfold w
    nlinarith [mul_nonneg (sub_nonneg.mpr hbb) hv0]
  refine ⟨sq_nonneg _,mul_nonneg P.ha.le hi,?_,?_⟩
  · by_cases hh : P.a ≤ (P.B v)^2
    · rw [max_eq_left (sub_nonpos.mpr hh),mul_zero]
      exact mul_nonneg P.ha.le hi
    · rw [he,max_eq_right (sub_nonneg.mpr (le_of_not_ge hh))]
      have ht := P.w_tangent v 1 hv0 (by norm_num)
      have hw1 : P.w 1=P.a := by simp [w,P.B_one]
      rw [hw1] at ht
      have h := mul_le_mul_of_nonneg_left ht P.ha.le
      nlinarith
  · intro z hz
    simp only [he,sub_self,zero_mul,add_zero]
    have hz0 : 0 ≤ z := le_trans P.d_pos.le hz.1
    have ht := P.w_tangent v z hv0 hz0
    by_cases hB : P.B z ≤ (P.B v)^2
    · rw [max_eq_left (sub_nonpos.mpr hB)]
      simp only [mul_zero,zero_mul]
      exact mul_nonneg P.ha.le hi
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hB))]
      have h := mul_le_mul_of_nonneg_left ht P.ha.le
      unfold w at h ⊢
      nlinarith

lemma exists_equalfloor_support (he : P.beta = P.alpha) (xi : ℝ) (hxi : 0 ≤ xi) :
    ∃ lam intercept, P.IsScalarSupport lam intercept ∧ intercept+lam*xi=P.H xi := by
  by_cases h1 : xi ≤ P.alpha*P.d
  · refine ⟨P.B P.d,0,P.scalarSupport_initial,?_⟩
    rw [P.H_initial xi ⟨hxi,h1⟩]; ring
  · by_cases h2 : xi ≤ P.alpha
    · let v := xi/P.alpha
      have hv : v ∈ Set.Icc P.d 1 := by
        constructor
        · exact (le_div_iff₀ P.ha).2 (by nlinarith [le_of_not_ge h1])
        · exact (div_le_iff₀ P.ha).2 (by nlinarith)
      refine ⟨(P.B v)^2,P.alpha*(P.w v-(P.B v)^2*v),P.scalarSupport_equalfloor he v hv,?_⟩
      have hav : P.alpha*v=xi := by dsimp [v]; field_simp [ne_of_gt P.ha]
      have hh := P.H_equalfloor_middle_at he v hv
      rw [hav] at hh
      rw [hh]
      nlinarith
    · refine ⟨0,P.a*P.alpha,?_,?_⟩
      · refine ⟨le_rfl,mul_nonneg P.a_pos.le P.ha.le,?_,?_⟩
        · rw [sub_zero,max_eq_right P.a_pos.le,he]; nlinarith
        · intro z hz
          simp only [he,sub_self,zero_mul,add_zero,sub_zero,max_eq_right (P.B_pos z
            (le_trans P.d_pos.le hz.1)).le]
          have h := P.w_strictMono.monotoneOn (le_trans P.d_pos.le hz.1) (by norm_num :
            (0:ℝ) ≤ 1) hz.2
          have hw1 : P.w 1=P.a := by simp [w,P.B_one]
          rw [hw1] at h
          unfold w at h
          nlinarith [mul_le_mul_of_nonneg_left h P.ha.le]
      · rw [P.H_equalfloor_plateau he xi (le_of_not_ge h2)]
        ring

/-- Printed equal-floor H is globally concave on its entire nonnegative input domain. -/
theorem concaveOn_H_equalfloor (he : P.beta = P.alpha) : ConcaveOn ℝ (Set.Ici 0) P.H := by
  apply concaveOn_of_affine_support _ _ (convex_Ici _)
  intro x hx
  obtain ⟨lam,intercept,hs,heq⟩ := P.exists_equalfloor_support he x hx
  exact ⟨lam,intercept,heq,fun y hy =>  P.H_support_bound lam intercept y hs hy⟩

end C149.GeneralQubitScalar.Params
