/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterThick
public import LeanPool.MandelbrotLocalConnectivity.Thick

/-! # [Jas26b, Lemma 6.1(a),(d) and Lemma 6.9(d)] for a configuration at a center -/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.FinOrb.Config
open MLC.ArmLoop (Inj S₀)
open _root_.MLC.Cusp (spacing)
variable {C : ℝ}

lemma S_nontrivial (K : Config C) : (K.S : Set ℂ).Nontrivial :=
  Finset.one_lt_card_iff_nontrivial.1 (by rw [K.card_S]; exact K.two_le_n)

/-- the arm of the data is the lifted arm -/
lemma arm_eq {K : Config C} {M : Models K} (F : Frame M) {C' : ℝ} (D : Center.Data C')
    (hη : D.η = F.η) (hy : D.y = M.y) (hτ : D.τ = M.τ) (i : ℤ) {s : ℝ} (hs : 0 < s) :
    D.zz i (Complex.I * s) = M.L i (ii s) ∧ D.arm i s = F.pt i s :=
  by
  have h1 : D.zz i (Complex.I * s) = M.L i (ii s) := by
    rw [M.form, coe_ii hs, Center.Data.zz, hτ]; rfl
  refine ⟨h1, ?_⟩
  rw [Center.Data.arm, h1, hη, hy, cay_eq (M.y_pos i), Frame.pt]

/-- `σ_i ≤ C r_i`: the first part of **Lemma 6.1(a)** for all `i`, and with it the last claim -/
theorem lemma_6_1a_all (hU : CuspUniformization) (hU' : _root_.MLC.Cusp.Uniformization)
    (hGB : GaussBonnet) (hC : 1 ≤ C) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (K : Config C) (i : ℤ),
    spacing (range K.w) (K.w i) ≤ A * ‖deriv (K.B i) 0‖ ∧ (∃ j, ¬ ((K.k * K.nm : ℕ) : ℤ)
        ∣ j - i ∧ ‖K.w j - K.w i‖ ≤ A * ‖deriv (K.B i) 0‖) ∧
    ball (K.w i) (spacing (range K.w) (K.w i) / (8 * A)) ⊆ K.B i '' ball 0 (1 / 2) := by
  obtain ⟨C', hCC', hdata⟩ := data_of hU' hGB hC
  obtain ⟨Q, hQ, hτ⟩ := Center.Data.tau_bound (hC.trans hCC')
  refine ⟨Real.exp (2 * π * Q), Real.one_le_exp (by have := Real.pi_pos; positivity), fun K i => ?_⟩
  obtain ⟨M⟩ := K.exists_models hU
  obtain ⟨F⟩ := exists_frame M
  obtain ⟨D, X, -, -, -, -, -, -, -, -, -, -, -, hDτ, -⟩ := hdata K M F
  obtain ⟨q, hq⟩ := hU'.chart (K.S : Set ℂ) K.S.finite_toSet K.S_nontrivial _ (K.mem_S i)
  obtain ⟨κ, hκ, h1⟩ := (M.cusp i).eq_chart (K.mem_S i) hq
  have h2 := (_root_.MLC.Cusp.lemma_2_1_a hU' K.S.finite_toSet K.S_nontrivial (K.mem_S i)).1
  rw [hq.rad_eq (K.mem_S i), K.S_eq] at h2
  -- the derivative of `B i`
  have hBi : ∀ t ∈ ball (0 : ℂ) 1, K.B i t = q (κ * (t * ee (M.τ i t))) := fun t ht => by
    rcases eq_or_ne t 0 with rfl | h0
    · rw [zero_mul, mul_zero, hq.zero, K.B_zero]
    · obtain ⟨z, rfl⟩ := exists_ee h0 (mem_ball_zero_iff.1 ht)
      rw [← M.lift, h1, M.form, ee_add]
  have hG : HasDerivAt (fun t => κ * (t * ee (M.τ i t))) (κ * ee (M.τ i 0)) 0 := by
    have e1 : HasDerivAt (fun t => ee (M.τ i t)) (deriv (fun t => ee (M.τ i t)) 0) 0 :=
      (DifferentiableAt.comp (0 : ℂ) (differentiable_ee _) ((M.diff i).differentiableAt
          (ball_mem_nhds _ one_pos))).hasDerivAt
    simpa using ((hasDerivAt_id (0 : ℂ)).fun_mul e1).const_mul κ
  have hq0 : HasDerivAt q (deriv q 0) (κ * (0 * ee (M.τ i 0))) := by
    rw [zero_mul, mul_zero]; exact (hq.diff.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hcomp := HasDerivAt.comp (h₂ := q) (h := fun t => κ * (t * ee (M.τ i t))) (0 : ℂ) hq0 hG
  have hB' : deriv (K.B i) 0 = deriv q 0 * (κ * ee (M.τ i 0)) := by
    refine (hcomp.congr_of_eventuallyEq ?_).deriv
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using hBi t ht
  have h3 : ‖deriv q 0‖ ≤ Real.exp (2 * π * Q) * ‖deriv (K.B i) 0‖ := by
    have h4 := hτ D i 0 (by norm_num)
    rw [hDτ] at h4
    have h5 := (abs_le.1 (abs_im_le_norm (M.τ i 0))).2.trans h4
    rw [hB', norm_mul, norm_mul, hκ, one_mul, norm_ee]
    have h6 : 1 ≤ Real.exp (2 * π * Q) * Real.exp (-(2 * π * (M.τ i 0).im)) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have : 2 * π * (M.τ i 0).im ≤ 2 * π * Q := mul_le_mul_of_nonneg_left h5 (by positivity)
      linarith
    nlinarith [norm_nonneg (deriv q 0)]
  have h4 := h2.trans h3
  set A := Real.exp (2 * π * Q)
  have hA : 0 < A := Real.exp_pos _
  refine ⟨h4, ?_, ?_⟩
  · obtain ⟨e, ⟨j, rfl⟩, hne, he⟩ := _root_.MLC.Cusp.exists_nearest (E := range K.w)
      (by rw [← K.S_eq]; exact K.S.finite_toSet) (by rw [← K.S_eq]; exact K.S_nontrivial) (K.w i)
    exact ⟨j, fun h => hne (per K.w_per h), by rw [← he]; exact h4⟩
  · have h5 := MLC.koebe.quarter (f := K.B i) (a := 0) (R := 1 / 2) (by norm_num)
      ((K.B_diff i).mono (ball_subset_ball (by norm_num)))
      ((K.B_inj i).mono (ball_subset_ball (by norm_num)))
    rw [K.B_zero] at h5
    refine (ball_subset_ball ?_).trans h5
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ A * ‖deriv (K.B i) 0‖ := h4
      _ = _ := by ring

/-- **Lemma 6.1(d)** and **Lemma 6.9(d)**: the injectivity radius of `X` at the points of internal
modulus `1/2` and at the points of the
arm between internal modulus `1/2` and the vertex -/
theorem lemma_6_9d (hU : CuspUniformization) (hU' : _root_.MLC.Cusp.Uniformization)
    (hGB : GaussBonnet) (hC : 1 ≤ C) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (K : Config C) (i : ℤ),
    (∀ b : ℂ, ‖b‖ = 1 / 2 → Inj K.Y (K.B i b) ρ) ∧ (∀ t : ℝ, 1 / 2 ≤ t → t < 1 → Inj K.Y (K.B i t)
        ρ) ∧ Inj K.Y (K.v i) ρ := by
  obtain ⟨C', hCC', hdata⟩ := data_of hU' hGB hC
  have hC' := hC.trans hCC'
  obtain ⟨Q, hQ, hτ⟩ := Center.Data.tau_bound hC'
  obtain ⟨a₁, k₁, ha₁, h65⟩ := lemma_6_5 hU' hGB hC
  obtain ⟨C₈, hC₈, h68⟩ := Center.Data.lemma_6_8 hC'
  set a := max a₁ k₁ with ha
  have ha1 : 1 ≤ a := by have := le_max_left a₁ (k₁ : ℝ); linarith
  obtain ⟨b, Q₁, hb, hth⟩ := Center.Data.thick_height hC' ha1
  obtain ⟨ρ₁, r1, r1', hρ₁⟩ := inj_height hU' (a := s₀) (b := s₀ + Q) s₀_pos
  obtain ⟨ρ₂, r2, r2', hρ₂⟩ := inj_height hU' (a := b) (b := Q₁) hb
  obtain ⟨ρ₃, r3, r3', hρ₃⟩ := inj_height hU' (a := 1 / (C₈ * a)) (b := C₈) (by positivity)
  set ρ₄ := 1 / 10 / (64 * Real.exp 0) with hρ₄
  have r4 : 0 < ρ₄ := by positivity
  set ρ := min (min ρ₁ ρ₂) (min ρ₃ ρ₄)
  have hmono : ∀ {ρ' : ℝ} {X : Set ℂ} {z : ℂ}, ρ ≤ ρ' → Inj X z ρ' → Inj X z ρ := fun {ρ'}
      _ _ h h1 P hP hP0 =>
    Set.InjOn.mono (show {u : ℂ | ‖u‖ < 1 ∧ MLC.ArmLoop.dd 0 u < ρ} ⊆ {u : ℂ | ‖u‖ < 1 ∧
        MLC.ArmLoop.dd 0 u < ρ'} from
      fun u hu => ⟨hu.1, lt_of_lt_of_le hu.2 h⟩) (h1 P hP hP0)
  refine ⟨ρ, lt_min (lt_min r1 r2) (lt_min r3 r4), (min_le_left _ _).trans ((min_le_left _
      _).trans r1'), fun K i => ?_⟩
  obtain ⟨M⟩ := K.exists_models hU
  obtain ⟨F⟩ := exists_frame M
  obtain ⟨D, X, hDk, -, -, -, -, -, -, -, -, hDη, hDy, hDτ, -⟩ := hdata K M F
  have hk0 : (0 : ℝ) < K.k := by have := K.two_le; exact_mod_cast (by omega : 0 < K.k)
  have hk1 : (1 : ℝ) ≤ K.k := by have := K.two_le; exact_mod_cast (by omega : 1 ≤ K.k)
  have hE := K.S.finite_toSet
  have hE' := K.S_nontrivial
  -- points of `D_a`
  have hdeep : (k₁ : ℝ) ≤ K.k → ∀ z : ℍ, ‖ycay (M.a i) z‖ ≤ 1 - a / K.k → Inj K.Y (M.q i z) ρ :=
      fun hk z hz => by
    have h1 := ((h65 K (by exact_mod_cast hk) M F a (le_max_left _ _)).1 i z hz).1
    exact hmono ((min_le_right _ _).trans (min_le_right _ _)) (h1.inj_at (M.cov_q i) (by norm_num)
        (by norm_num) (by simp))
  refine ⟨fun t ht => ?_, fun t ht1 ht2 => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := exists_ee (t := t) (by rintro rfl; norm_num at ht) (by rw [ht]; norm_num)
    have hzi : z.im = s₀ := by
      rw [norm_ee] at ht
      have h1 := congrArg Real.log ht
      rw [Real.log_exp, one_div, Real.log_inv] at h1
      rw [s₀, eq_div_iff (by positivity)]
      change -(2 * π * z.im) = _ at h1; linarith
    rw [← M.lift]
    have h1 : (M.L i z).im = z.im + (M.τ i (ee z)).im := by
      rw [← UpperHalfPlane.coe_im, M.form, add_im, UpperHalfPlane.coe_im]
    have h2 := hτ D i (ee z) ht.le
    rw [hDτ] at h2
    refine hmono ((min_le_left _ _).trans (min_le_left _ _)) (hρ₁ _ hE hE' _ (K.mem_S i)
        _ (M.cusp i) _ ?_ ?_)
    · rw [h1, hzi]; linarith [M.im i (ee z) (by rw [ht]; norm_num)]
    · rw [h1, hzi]; linarith [(abs_le.1 (abs_im_le_norm (M.τ i (ee z)))).2]
  · have ht0 : 0 < t := by linarith
    set s := -Real.log t / (2 * π) with hs
    have hs0 : 0 < s := div_pos (neg_pos.2 (Real.log_neg ht0 ht2)) (by positivity)
    have hs1 : s ≤ 1 := by
      rw [hs, div_le_one (by positivity)]
      have h1 : -Real.log t ≤ Real.log 2 := by
        rw [← Real.log_inv]; refine Real.log_le_log (by positivity) ?_
        rw [inv_le_comm₀ ht0 (by norm_num)]; linarith
      linarith [Real.log_two_lt_d9, Real.pi_gt_three]
    have hee : ee (ii s) = t := by
      rw [ee_ii hs0]; congr 1
      rw [show -(2 * π * s) = Real.log t by rw [hs]; field_simp, Real.exp_log ht0]
    obtain ⟨e1, e2⟩ := arm_eq F D hDη hDy hDτ i hs0
    rw [← hee, ← M.lift]
    by_cases hcase : (k₁ : ℝ) ≤ K.k ∧ ‖F.pt i s‖ ≤ 1 - a / K.k
    · rw [← F.qg]
      refine hdeep hcase.1 _ ?_
      rw [F.rot]; exact hcase.2
    · have h1 : 1 - ‖D.arm i s‖ ≤ a / D.k := by
        rw [e2, hDk]
        by_cases hk : (k₁ : ℝ) ≤ K.k
        · have := not_le.1 fun h => hcase ⟨hk, h⟩; linarith
        · have h2 : 1 ≤ a / K.k := by rw [one_le_div hk0]; exact
                (not_le.1 hk).le.trans (le_max_right _ _)
          linarith [norm_nonneg (F.pt i s)]
      have h2 := hth D i s hs0 hs1 h1
      rw [e1] at h2
      exact hmono ((min_le_left _ _).trans (min_le_right _ _)) (hρ₂ _ hE hE' _ (K.mem_S i)
          _ (M.cusp i) _ h2.1 h2.2)
  · by_cases hcase : a ≤ K.k
    · rw [← M.q_a i]
      refine hdeep ((le_max_right _ _).trans hcase) _ ?_
      rw [ycay_self, norm_zero, sub_nonneg, div_le_one hk0]; exact hcase
    · have h1 := (h68 D).2.2 i
      rw [hDk, hDy] at h1
      rw [← M.foot i]
      refine hmono ((min_le_right _ _).trans (min_le_left _ _)) (hρ₃ _ hE hE' _ (K.mem_S i)
          _ (M.cusp i) _ ?_ ?_)
      · rw [ii_im (M.y_pos i)]
        refine le_trans ?_ h1.1
        gcongr; exact (not_le.1 hcase).le
      · rw [ii_im (M.y_pos i)]; exact h1.2.trans (div_le_self (by linarith) hk1)

end MLC.FinOrb.Config
