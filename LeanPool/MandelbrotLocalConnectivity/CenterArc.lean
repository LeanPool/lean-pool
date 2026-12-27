/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterHeights
public import LeanPool.MandelbrotLocalConnectivity.ArcLength

/-! # The lifted arm, [Jas26b, Lemma 6.9(b), (c)]

`arm i s` is the point of the lifted arm of `D_i` over internal modulus `e^{-2πs}`, given by the
Cayley formula in the
half-plane coordinate at its end. The return `I` takes `arm i s` to `arm i (s/2)`. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate

namespace MLC.Center.Data
open MLC.Pick
variable {C : ℝ} (D : Data C)

/-- the half-plane coordinate `z(s)`, as a function of a complex variable `ζ = i s` -/
noncomputable def zz (i : ℤ) (ζ : ℂ) : ℂ := ζ + D.τ i (exp (2 * π * Complex.I * ζ))

/-- The lifted arm expressed in the based disk via the cusp coordinate. -/
noncomputable def arm (i : ℤ) (s : ℝ) : ℂ := cay (D.η i) (D.y i) (D.zz i (Complex.I * s))

lemma exp_lt {ζ : ℂ} (h : 0 < ζ.im) : ‖exp (2 * π * Complex.I * ζ)‖ < 1 := by
  rw [norm_exp, Real.exp_lt_one_iff]
  have : (2 * π * Complex.I * ζ).re = -(2 * π * ζ.im) := by simp [mul_re, mul_im]
  rw [this]; have := Real.pi_pos; nlinarith [mul_pos this h]

lemma zz_im (i : ℤ) {ζ : ℂ} (h : 0 < ζ.im) : ζ.im ≤ (D.zz i ζ).im := by
  rw [zz, add_im]; linarith [D.τ_im i _ (exp_lt h)]

lemma cay_add {η z : ℂ} {y : ℝ} (hη : ‖η‖ = 1) (hy : 0 < y) (hz : 0 < z.im) :
    0 < ‖z + Complex.I * y‖ ∧
      ‖η - cay η y z‖ * ‖z + Complex.I * y‖ = 2 * y ∧
        (1 - ‖cay η y z‖ ^ 2) * ‖z + Complex.I * y‖ ^ 2 = 4 * y * z.im ∧ ‖cay η y z‖ < 1 :=
  by
  have h0 : z + Complex.I * y ≠ 0 := fun h => by
    have := congrArg im h
    simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_im] at this
    linarith
  have h1 := norm_pos_iff.2 h0
  have h2 : (1 - ‖cay η y z‖ ^ 2) * ‖z + Complex.I * y‖ ^ 2 = 4 * y * z.im :=
    by
    rw [cay, norm_mul, hη, one_mul, norm_div, div_pow, sub_mul, one_mul,
      div_mul_cancel₀ _ (by positivity)]
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re,
      mul_im, I_re, I_im, ofReal_re, ofReal_im];
    ring
  refine ⟨h1, ?_, h2, ?_⟩
  · have : (η - cay η y z) * (z + Complex.I * y) = η * (2 * Complex.I * y) :=
      by rw [cay]; field_simp; ring
    rw [← norm_mul, this, norm_mul, hη, norm_mul, norm_mul, norm_I, norm_real,
      Real.norm_of_nonneg hy.le, Complex.norm_two];
    ring
  · have h3 : 0 < 1 - ‖cay η y z‖ ^ 2 := by
      by_contra! h4
      nlinarith [mul_pos hy hz, sq_nonneg ‖z + Complex.I * y‖, pow_pos h1 2]
    nlinarith [norm_nonneg (cay η y z)]

lemma I_im' (s : ℝ) : (Complex.I * (s : ℂ)).im = s := by simp

lemma arm_lt (i : ℤ) {s : ℝ} (hs : 0 < s) : ‖D.arm i s‖ < 1 :=
  (cay_add (D.norm_η i) (D.y_pos i)
          (lt_of_lt_of_le (by rw [I_im']; exact hs)
            (D.zz_im i (by rw [I_im']; exact hs)))).2.2.2

/-- `x i` is the point with `s = log 2 / (2π)` -/
lemma x_eq_arm (i : ℤ) : D.x i = D.arm i (Real.log 2 / (2 * π)) :=
  by
  have hpi := Real.pi_pos
  have h1 :
    exp (2 * π * Complex.I * (Complex.I * (Real.log 2 / (2 * π) : ℝ))) = 1 / 2 :=
    by
    have :
      (2 * π * Complex.I * (Complex.I * (Real.log 2 / (2 * π) : ℝ)) : ℂ) =
        ((-Real.log 2 : ℝ) : ℂ) :=
      by push_cast; field_simp; rw [I_sq]; ring
    rw [this, ← ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num)]; push_cast;
    norm_num
  have h2 := D.x_eq i
  have h3 :
    D.zz i (Complex.I * (Real.log 2 / (2 * π) : ℝ)) =
      Complex.I * (Real.log 2 / (2 * π) : ℝ) + D.τ i (1 / 2) :=
    by rw [zz, h1]
  have hs : 0 < Real.log 2 / (2 * π) := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have h4 :=
    (cay_add (D.norm_η i) (D.y_pos i)
        (lt_of_lt_of_le (by rw [I_im']; exact hs)
          (D.zz_im i (ζ := Complex.I * (Real.log 2 / (2 * π) : ℝ))
            (by rw [I_im']; exact hs)))).1
  rw [h3] at h4
  rw [arm, h3, cay, ← mul_div_assoc, eq_div_iff (norm_pos_iff.1 h4)]; exact h2

/-- the hyperbolic speed of the arm is at most `1/s` -/
lemma speed (i : ℤ) {s : ℝ} (hs : 0 < s) : ‖deriv (D.zz i) (Complex.I * s)‖ * s ≤ (D.zz i
    (Complex.I * s)).im := by
  have hw := D.zz_im i (ζ := Complex.I * s) (by rw [I_im']; exact hs)
  rw [I_im'] at hw
  set w₀ := D.zz i (Complex.I * s) with hw₀
  have hw0 : 0 < w₀.im := hs.trans_le hw
  -- `u ↦ i s (1 + u) / (1 - u)`
  set P : ℂ → ℂ := fun u => Complex.I * s * ((1 + u) / (1 - u)) with hP
  have hne : ∀ u : ℂ, ‖u‖ < 1 → 1 - u ≠ 0 := fun u hu h => by
    rw [← sub_eq_zero.1 h, norm_one] at hu; exact lt_irrefl _ hu
  have hPim : ∀ u : ℂ, ‖u‖ < 1 → 0 < (P u).im := fun u hu => by
    have h1 := hne u hu
    have h2 : (P u).im = s * ((1 - ‖u‖ ^ 2) / ‖1 - u‖ ^ 2) := by
      simp only [hP, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, div_re, Complex.sq_norm,
          normSq_apply,
        add_re, add_im, sub_re, sub_im, one_re, one_im]
      ring
    rw [h2]; have := norm_pos_iff.2 h1; have := pos hu; positivity
  have hzd : ∀ ζ : ℂ, 0 < ζ.im → DifferentiableAt ℂ (D.zz i) ζ := fun ζ hζ => by
    have h1 : DifferentiableAt ℂ (D.τ i) (exp (2 * π * Complex.I * ζ)) :=
      (D.τ_diff i).differentiableAt (isOpen_ball.mem_nhds (by simpa using exp_lt hζ))
    exact differentiableAt_id.add (h1.comp ζ (by fun_prop))
  have hPd : ∀ u : ℂ, ‖u‖ < 1 → HasDerivAt P (Complex.I * s * (2 / (1 - u) ^ 2)) u := fun u hu => by
    have h1 := hne u hu
    have h2 := (((hasDerivAt_id' u).const_add 1).fun_div ((hasDerivAt_id' u).const_sub 1)
        h1).const_mul (Complex.I * s)
    exact h2.congr_deriv (by ring)
  set G : ℂ → ℂ := fun u => (D.zz i (P u) - w₀) / (D.zz i (P u) - conj w₀) with hG
  have hden : ∀ u : ℂ, ‖u‖ < 1 → D.zz i (P u) - conj w₀ ≠ 0 := fun u hu h => by
    have h1 := (hPim u hu).trans_le (D.zz_im i (hPim u hu))
    have h2 := congrArg im h
    rw [sub_im, conj_im, zero_im] at h2; linarith
  have hZ : ∀ u : ℂ, ‖u‖ < 1 → HasDerivAt (fun u => D.zz i (P u)) (deriv (D.zz i) (P u)
      * (Complex.I * s * (2 / (1 - u) ^ 2))) u :=
    fun u hu => (hzd _ (hPim u hu)).hasDerivAt.comp u (hPd u hu)
  have hGd : DifferentiableOn ℂ G (ball 0 1) := fun u hu => by
    have hu' : ‖u‖ < 1 := by simpa using hu
    exact (((hZ u hu').sub_const w₀).fun_div ((hZ u hu').sub_const _) (hden u
        hu')).differentiableAt.differentiableWithinAt
  have hG1 : ∀ u : ℂ, ‖u‖ < 1 → ‖G u‖ ≤ 1 := fun u hu => by
    have h1 := (hPim u hu).trans_le (D.zz_im i (hPim u hu))
    simp only [hG]
    rw [norm_div, div_le_one (norm_pos_iff.2 (hden u hu))]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, conj_re, conj_im]
    nlinarith [mul_pos h1 hw0]
  have hP0 : P 0 = Complex.I * s := by simp [hP]
  have h1 := MLC.Arc.pick_deriv hGd hG1 (u := 0) (by simp)
  have h2 : deriv G 0 = deriv (D.zz i) (Complex.I * s) * s / w₀.im := by
    have h3 := (((hZ 0 (by simp)).sub_const w₀).fun_div ((hZ 0 (by simp)).sub_const (conj w₀))
        (hden 0 (by simp))).deriv
    have h4 : w₀ - conj w₀ = 2 * Complex.I * w₀.im := by
      rw [sub_conj]; push_cast; ring
    have h5 : (w₀.im : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
    rw [show G = fun u => (D.zz i (P u) - w₀) / (D.zz i (P u) - conj w₀) from rfl, h3, hP0, ← hw₀,
        h4]
    field_simp
    ring_nf
  rw [h2, norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg
      hw0.le] at h1
  have h3 : ‖deriv (D.zz i) (Complex.I * s)‖ * s / w₀.im ≤ 1 := by
    have : 1 - ‖G 0‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖G 0‖]
    simp only [norm_zero] at h1; linarith
  rwa [div_le_one hw0] at h3

/-- **`I` halves the parameter of the arm** -/
lemma R_arm (i : ℤ) {s : ℝ} (hs : 0 < s) : D.R i (D.arm i s) = D.arm i (s / 2) :=
  by
  have h1 : 0 < (D.zz i (Complex.I * s)).im :=
    hs.trans_le (by simpa using D.zz_im i (ζ := Complex.I * s) (by rw [I_im']; exact hs))
  have e1 :
    ∀ s : ℝ, D.zz i (Complex.I * s) = Complex.I * s + D.τ i (exp (-(2 * π * s : ℝ))) :=
    fun s => by rw [zz]; congr 3; push_cast; linear_combination (2 * π * s : ℂ) * I_sq
  have h2 := D.I_cay i _ h1
  rw [arm, R, h2, arm]
  congr 1
  rw [e1, e1]
  have h3 := D.τ_step i s hs
  have e2 : exp (-(2 * π * (s / 2 : ℝ) : ℝ)) = exp (-(π * s : ℝ)) := by congr 1; push_cast; ring
  rw [e2, h3]; push_cast; ring

lemma R_iter_arm (i : ℤ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (D.R i)^[j] (D.arm i s) = D.arm i (s / 2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, D.R_arm i (by positivity), pow_succ, div_div]

/-! ### (b) -/

/-- the return is a map as in `MLC/ArcLength.lean` -/
theorem map (hC : 1 ≤ C) :
    ∃ C₅ c : ℝ, 1 ≤ C₅ ∧ 0 < c ∧ c ≤ 1 ∧ ∀ (D : Data C) (i : ℤ), Arc.Map C₅ c D.k (D.R i) :=
  by
  obtain ⟨C₅, hC₅, h1⟩ := lemma_6_4 hC
  obtain ⟨c, hc, hc1, h2⟩ := lemma_6_7b hC
  exact
    ⟨C₅, c, hC₅, hc, hc1, fun D i =>
      ⟨by exact_mod_cast D.two_le, D.diff _ _, D.maps _ _, D.zero _ _, h1 D i, h2 D i⟩⟩

/-- a bounded number of returns leads into `D₁`, near the end -/
lemma enter (hC : 1 ≤ C) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) : ∃ (N : ℕ) (A' : ℝ),
    1 ≤ A' ∧ ∀ (D : Data C) (i : ℤ) (u : ℂ),
    ‖u‖ < 1 → ‖D.η i - u‖ ≤ A / D.k → 1 / (B * D.k) ≤ 1 - ‖u‖ →
      ‖(D.R i)^[N] u‖ ≤ 1 - 1 / D.k ∧ ∀ j ≤ N, ‖D.η i - (D.R i)^[j] u‖ ≤ A' / D.k := by
  obtain ⟨q, hq0, hq1, h67⟩ := lemma_6_7a hC le_rfl
  obtain ⟨C₅, c, -, -, -, hmap⟩ := map hC
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2 * B) by positivity) hq1
  have hseq : ∀ N : ℕ, ∃ A' : ℝ, 1 ≤ A' ∧ ∀ (D : Data C) (i : ℤ) (u : ℂ), ‖u‖ < 1 → ‖D.η i - u‖ ≤
      A / D.k →
      1 / (B * D.k) ≤ 1 - ‖u‖ → ∀ j ≤ N, ‖D.η i - (D.R i)^[j] u‖ ≤ A' / D.k := by
    intro N
    induction N with
    | zero => exact ⟨A, hA, fun D i u _ h _ j hj => by rw [Nat.le_zero.1 hj]; exact h⟩
    | succ N ih =>
      obtain ⟨A₁, hA₁, h1⟩ := ih
      refine ⟨4 * A₁ ^ 2 * B, by nlinarith [mul_le_mul (one_le_pow₀ hA₁ (n := 2)) hB zero_le_one (by
        positivity)], fun D i u hu hu1 hu2 j hj => ?_⟩
      have hk0 := D.k_pos
      have hAA : A₁ ≤ 4 * A₁ ^ 2 * B := by
        have bound := mul_le_mul (le_self_pow₀ hA₁ (n := 2) (by norm_num)) hB
          zero_le_one (by positivity)
        nlinarith only [bound, hA₁]
      rcases Nat.lt_or_ge j (N + 1) with hlt | hge
      · exact (h1 D i u hu hu1 hu2 j (by omega)).trans (div_le_div_of_nonneg_right hAA hk0.le)
      · obtain rfl : j = N + 1 := by omega
        have h2 := h1 D i u hu hu1 hu2 N le_rfl
        have hM := hmap D i
        have h3 := hM.iter_maps N hu
        have h4 := hM.anti hu (Nat.zero_le N)
        rw [Function.iterate_succ_apply']
        set v := (D.R i)^[N] u with hv
        have h5 := D.julia i le_rfl h3
        rw [per_congr D.η_per (i := i) (j := i - (D.k * D.nm : ℕ)) ⟨-1, by ring⟩] at h5
        change ‖D.η i - D.R i v‖ ^ 2 * (1 - ‖v‖ ^ 2) ≤ 2 * ‖D.η i - v‖ ^ 2 * (1 - ‖D.R i v‖ ^ 2)
            at h5
        have h6 := hM.maps v h3
        set X := ‖D.η i - D.R i v‖ with hX
        have hX0 : 0 ≤ X := norm_nonneg _
        have h7 : 1 - ‖D.R i v‖ ^ 2 ≤ 2 * X := by
          have := norm_sub_norm_le (D.η i) (D.R i v)
          rw [D.norm_η] at this
          nlinarith [norm_nonneg (D.R i v)]
        have h8 : 1 / (B * D.k) ≤ 1 - ‖v‖ ^ 2 := by
          have : ‖v‖ ≤ ‖u‖ := h4
          nlinarith [norm_nonneg v]
        have h9 : X ^ 2 * (1 / (B * D.k)) ≤ 2 * (A₁ / D.k) ^ 2 * (2 * X) := by
          calc _ ≤ X ^ 2 * (1 - ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h8 (sq_nonneg _)
            _ ≤ _ := h5
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2)
                two_pos.le) h7
              (pos h6).le (by positivity)
        by_contra! hlt
        have hXp : 0 < X := lt_trans (by positivity) hlt
        have h10 : X * (1 / (B * D.k)) ≤ 4 * (A₁ / D.k) ^ 2 := by
          refine le_of_mul_le_mul_left ?_ hXp
          calc _ = X ^ 2 * (1 / (B * D.k)) := by ring
            _ ≤ _ := h9
            _ = _ := by ring
        have h11 : 4 * (A₁ / D.k) ^ 2 = 4 * A₁ ^ 2 * B / D.k * (1 / (B * D.k)) := by field_simp
        rw [h11] at h10
        exact absurd (le_of_mul_le_mul_right h10 (by positivity)) (not_le.2 hlt)
  obtain ⟨A', hA', h1⟩ := hseq N
  refine ⟨N, A', hA', fun D i u hu hu1 hu2 => ⟨?_, h1 D i u hu hu1 hu2⟩⟩
  have hk0 := D.k_pos
  have hk2 : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  have hM := hmap D i
  by_contra! hlt
  have h2 : ∀ j ≤ N, E ((D.R i)^[j] u) ≤ q ^ j * E u := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (h67 D i (by linarith) _ (hM.iter_maps j hu) (hlt.le.trans (hM.anti hu (by
          omega)))).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) hq0.le)
  have h3 := h2 N le_rfl
  have hn := hM.iter_maps N hu
  have h1k : 1 / (D.k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk2
  have h4 : (D.k : ℝ) ≤ E ((D.R i)^[N] u) := by
    rw [E, le_div_iff₀ (by linarith)]
    have : (D.k : ℝ) * (1 - ‖(D.R i)^[N] u‖) ≤ D.k * (1 / D.k) := mul_le_mul_of_nonneg_left (by
        linarith) hk0.le
    rw [mul_one_div_cancel hk0.ne'] at this
    linarith [norm_nonneg ((D.R i)^[N] u)]
  have h5 : E u ≤ 2 * (B * D.k) := by
    rw [E, div_le_iff₀ (by linarith)]
    have : (B * D.k) * (1 / (B * D.k)) ≤ (B * D.k) * (1 - ‖u‖) := mul_le_mul_of_nonneg_left hu2
        (by positivity)
    rw [mul_one_div_cancel (by positivity)] at this
    linarith
  have h6 : q ^ N * E u < D.k := by
    calc _ ≤ q ^ N * (2 * (B * D.k)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ < 1 / (2 * B) * (2 * (B * D.k)) := mul_lt_mul_of_pos_right hN (by positivity)
      _ = _ := by field_simp
  linarith

/-- the orbit of a point near the end stays in a Stolz angle -/
lemma stolz (hC : 1 ≤ C) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (D : Data C)
    (i : ℤ) (u : ℂ),
    ‖u‖ < 1 → ‖D.η i - u‖ ≤ A / D.k → 1 / (B * D.k) ≤ 1 - ‖u‖ →
      ∀ j, ‖D.η i - (D.R i)^[j] u‖ ≤ K * (1 - ‖(D.R i)^[j] u‖) := by
  obtain ⟨N, A', hA', h1⟩ := enter hC hA hB
  obtain ⟨C₅, c, hC₅, hc, hc1, hmap⟩ := map hC
  have hT : 0 ≤ 2 * C₅ / c := by positivity
  refine ⟨A' * B + 2 * C₅ / c + 4, by nlinarith, fun D i u hu hu1 hu2 j => ?_⟩
  have hk0 := D.k_pos
  have hM := hmap D i
  obtain ⟨h2, h3⟩ := h1 D i u hu hu1 hu2
  have hdef : ∀ j, 1 - ‖u‖ ≤ 1 - ‖(D.R i)^[j] u‖ := fun j => sub_le_sub_left (hM.anti hu
      (Nat.zero_le j)) 1
  have hAB : A' ≤ A' * B := le_mul_of_one_le_right (by linarith) hB
  rcases le_total j N with hj | hj
  · have h4 := (h3 j hj)
    have h5 : A' / D.k = A' * B * (1 / (B * D.k)) := by field_simp
    rw [h5] at h4
    have h6 : 1 / (B * D.k) ≤ 1 - ‖(D.R i)^[j] u‖ := hu2.trans (hdef j)
    have h7 : 0 ≤ 1 / (B * D.k) := by positivity
    calc _ ≤ A' * B * (1 / (B * D.k)) := h4
      _ ≤ (A' * B + 2 * C₅ / c + 4) * (1 - ‖(D.R i)^[j] u‖) := mul_le_mul (by linarith)
          h6 h7 (by positivity)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm, Function.iterate_add_apply]
    set v := (D.R i)^[N] u with hv
    have hv1 : ‖v‖ < 1 := hM.iter_maps N hu
    by_cases hall : ∀ l < m, 1 / 2 ≤ ‖(D.R i)^[l] v‖
    · have h4 := hM.deficit hc h2 m hall
      have h5 : ∀ m : ℕ, ‖D.η i - (D.R i)^[m] v‖ ≤ (A' + m * C₅) / D.k := by
        intro m
        induction m with
        | zero => simpa using h3 N le_rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          have h6 := hM.near _ ((hM.anti hv1 (Nat.zero_le m)).trans h2)
          have e : D.η i - D.R i ((D.R i)^[m] v) = (D.η i - (D.R i)^[m] v) - (D.R i ((D.R i)^[m]
              v) - (D.R i)^[m] v) := by ring
          rw [e]
          refine (norm_sub_le _ _).trans ((add_le_add ih h6).trans_eq ?_)
          push_cast; ring
      have h7 : 1 / D.k + c / (2 * D.k) * m ≤ 1 - ‖(D.R i)^[m] v‖ := by linarith
      refine (h5 m).trans ?_
      calc (A' + m * C₅) / D.k = A' * (1 / D.k) + 2 * C₅ / c * (c / (2 * D.k) * m) := by field_simp
        _ ≤ (A' * B + 2 * C₅ / c + 4) * (1 / D.k) + (A' * B + 2 * C₅ / c + 4) * (c / (2 * D.k)
            * m) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
              (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
        _ = (A' * B + 2 * C₅ / c + 4) * (1 / D.k + c / (2 * D.k) * m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
    · push Not at hall
      obtain ⟨l, hl, hl1⟩ := hall
      have h4 := hM.anti hv1 hl.le
      have h5 : ‖D.η i - (D.R i)^[m] v‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [D.norm_η]; linarith [hM.iter_maps m hv1]
      have h6 : (0 : ℝ) ≤ A' * B := by positivity
      nlinarith

/-- the half-plane coordinate is `i s + O(1)` for `s ≥ 1/20` -/
lemma zz_bound (hC : 1 ≤ C) :
    ∃ Q : ℝ,
      1 ≤ Q ∧
        ∀ (D : Data C) (i : ℤ) (s : ℝ),
          1 / 20 ≤ s →
            ‖D.zz i (Complex.I * s) + Complex.I * D.y i‖ ≤ Q * (D.zz i (Complex.I * s)).im ∧
              ‖D.zz i (Complex.I * s)‖ ≤ s + Q :=
  by
  obtain ⟨C₈, hC₈, h68⟩ := lemma_6_8 hC
  set Q₀ := (110 * (1 + C₈) + 1 + 1) * 40 + 1 with hQ₀
  refine ⟨1 + 20 * (Q₀ + C₈), by nlinarith, fun D i s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast (by have := D.two_le; omega : 1 ≤ D.k)
  have hy := D.y_pos i
  have hY : D.y i ≤ C₈ :=
    ((h68 D).2.2 i).2.trans
      (div_le_self (by linarith) hk1)
        -- `τ` at the point
  set b := exp (2 * π * Complex.I * (Complex.I * s)) with hb
  have hbn : ‖b‖ = Real.exp (-(2 * π * s)) := by
    rw [hb, norm_exp]; congr 1; simp [mul_re, mul_im]
  have hb1 : ‖b‖ ≤ 4 / 5 := by
    rw [hbn, Real.exp_neg]
    have h1 := Real.add_one_le_exp (2 * π * s)
    have h2 : (5 : ℝ) / 4 ≤ Real.exp (2 * π * s) := by nlinarith [Real.pi_gt_three]
    calc
      (Real.exp (2 * π * s))⁻¹ ≤ (5 / 4)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = _ := by norm_num
  have h1 :=
    harnack_im (D.τ_diff i) (D.τ_im i) one_pos (u := b) (v := 1 / 2) (by linarith)
      (by norm_num)
  have h2 : 1 / 20 ≤ 1 - ‖φ (1 / 2) b‖ :=
    by
    have h3 := φ_sq (a := 1 / 2) (z := b) (by norm_num) (by linarith)
    have h4 := φ_lt (a := 1 / 2) (z := b) (by norm_num) (by linarith)
    have h5 : ‖1 - conj (1 / 2 : ℂ) * b‖ ^ 2 ≤ (7 / 5) ^ 2 :=
      by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_conj]; norm_num; linarith
    have h6 := norm_pos_iff.2 (den_ne (a := 1 / 2) (z := b) (by norm_num) (by linarith))
    have h7 : (1 : ℝ) - ‖b‖ ^ 2 ≥ 9 / 25 := by nlinarith [norm_nonneg b]
    have h8 : (1 : ℝ) - ‖(1 / 2 : ℂ)‖ ^ 2 = 3 / 4 := by norm_num
    have h9 : 27 / 196 ≤ 1 - ‖φ (1 / 2) b‖ ^ 2 :=
      by
      rw [h3, h8, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [norm_nonneg (φ (1 / 2) b)]
  have h3 : 2 / (1 - ‖φ (1 / 2) b‖) ≤ 40 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h4 : ‖D.τ i (1 / 2)‖ ≤ 110 * (1 + C₈) + 1 :=
    by
    have h5 : D.τ i (1 / 2) = D.Z i - Complex.I * (Real.log 2 / (2 * π) : ℝ) := by
      rw [Z]
      ring
    rw [h5]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real,
      Real.norm_of_nonneg (by linarith [s₀_bounds.1])]
    linarith [D.Z_bound i hY, s₀_bounds.2]
  have h5 : ‖D.τ i b‖ ≤ Q₀ := by
    refine h1.trans ?_
    have :
      (‖D.τ i (1 / 2)‖ + 1) * (2 / (1 - ‖φ (1 / 2) b‖)) ≤ (110 * (1 + C₈) + 1 + 1) * 40 :=
      mul_le_mul (by linarith) h3 (div_nonneg two_pos.le (by linarith)) (by positivity)
    linarith
  have h6 : ‖D.zz i (Complex.I * s)‖ ≤ s + Q₀ :=
    by
    rw [zz]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hs0.le]; linarith
  have h7 := D.zz_im i (ζ := Complex.I * s) (by rw [I_im']; exact hs0)
  rw [I_im'] at h7
  have hQ1 : 0 ≤ Q₀ := by linarith
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hy.le]
    nlinarith
  · linarith

/-- the points of the arm with `1/20 ≤ s ≤ 1` have deficit of the order `1/k` and are within `C/k`
of the end -/
lemma arm_start (hC : 1 ≤ C) : ∃ A : ℝ, 1 ≤ A ∧ ∀ (D : Data C) (i : ℤ) (s : ℝ), 1 / 20 ≤ s → s ≤ 1 →
    ‖D.η i - D.arm i s‖ ≤ A / D.k ∧ 1 / (A * D.k) ≤ 1 - ‖D.arm i s‖ := by
  obtain ⟨C₈, hC₈, h68⟩ := lemma_6_8 hC
  obtain ⟨Q, hQ, hz⟩ := zz_bound hC
  set P := 1 + Q + C₈ with hP
  refine ⟨40 * C₈ + 10 * P ^ 2 * C₈, by nlinarith [show 0 ≤ P ^ 2 * C₈ by positivity],
    fun D i s hs hs1 => ?_⟩
  set A := 40 * C₈ + 10 * P ^ 2 * C₈ with hA
  have hs0 : 0 < s := by linarith
  have hk0 := D.k_pos
  have hk1 : (1 : ℝ) ≤ D.k := by exact_mod_cast (by have := D.two_le; omega : 1 ≤ D.k)
  have hy := D.y_pos i
  obtain ⟨hy1, hy2⟩ := (h68 D).2.2 i
  have hY : D.y i ≤ C₈ := hy2.trans (div_le_self (by linarith) hk1)
  have h7 := D.zz_im i (ζ := Complex.I * s) (by rw [I_im']; exact hs0)
  rw [I_im'] at h7
  obtain ⟨h1, h2, h3, h4⟩ := cay_add (D.norm_η i) hy (hs0.trans_le h7)
  change 0 < ‖D.zz i (Complex.I * s) + Complex.I * D.y i‖ at h1
  set W := ‖D.zz i (Complex.I * s) + Complex.I * D.y i‖ with hW
  have h5 : 1 / 20 ≤ W := by
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
    simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; linarith
  have h6 : W ≤ P := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hy.le]; linarith [(hz D i s hs).2]
  have hx0 := norm_nonneg (D.arm i s)
  constructor
  · have h8 : ‖D.η i - D.arm i s‖ ≤ 40 * D.y i := by
      have := norm_nonneg (D.η i - D.arm i s)
      change ‖D.η i - D.arm i s‖ * W = 2 * D.y i at h2
      nlinarith
    calc _ ≤ 40 * (C₈ / D.k) := h8.trans (by linarith)
      _ = 40 * C₈ / D.k := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by
        rw [hA]
        linarith [show 0 ≤ 10 * P ^ 2 * C₈ by positivity]) hk0.le
  · change (1 - ‖D.arm i s‖ ^ 2) * W ^ 2 = 4 * D.y i * (D.zz i (Complex.I * s)).im at h3
    change ‖D.arm i s‖ < 1 at h4
    have h8 : D.y i / 5 ≤ (1 - ‖D.arm i s‖ ^ 2) * P ^ 2 := by
      calc D.y i / 5 = 4 * D.y i * (1 / 20) := by ring
        _ ≤ 4 * D.y i * (D.zz i (Complex.I * s)).im :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := h3.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le h6 2) (pos h4).le
    have h9 : 1 - ‖D.arm i s‖ ^ 2 ≤ 2 * (1 - ‖D.arm i s‖) := by nlinarith
    have hP0 : 0 < P := by linarith
    have h10 : D.y i ≤ 10 * P ^ 2 * (1 - ‖D.arm i s‖) := by
      nlinarith [mul_le_mul_of_nonneg_right h9 (sq_nonneg P)]
    have h11 : 1 / (A * D.k) ≤ 1 / (10 * P ^ 2) * (1 / (C₈ * D.k)) := by
      rw [one_div_mul_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [hA]; linarith) hk0.le
    refine h11.trans ?_
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith

/-- every `s > 0` below `1/10` is `s' / 2^j` with `1/20 ≤ s' ≤ 1` -/
lemma dyadic {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ (j : ℕ) (s' : ℝ), 1 / 20 ≤ s' ∧ s' ≤ 1 ∧ s = s' / 2 ^ j :=
  by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (one_le_one_div hs hs1) (one_lt_two)
  refine ⟨n, s * 2 ^ n, ?_, ?_, by field_simp⟩
  · rw [div_lt_iff₀ hs, pow_succ] at h2; linarith
  · rw [le_div_iff₀ hs] at h1; linarith

/-- **[Jas26b, Lemma 6.9(b)]**: the lifted arm approaches its end in a Stolz angle -/
theorem lemma_6_9b (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (D : Data C) (i : ℤ) (s : ℝ), 0 < s →
    ‖D.arm i s - D.η i‖ ≤ K * (1 - ‖D.arm i s‖) := by
  obtain ⟨A, hA, h1⟩ := arm_start hC
  obtain ⟨K, hK, h2⟩ := stolz hC hA hA
  obtain ⟨Q, hQ, hz⟩ := zz_bound hC
  refine ⟨K + Q, by linarith, fun D i s hs => ?_⟩
  have hlt := D.arm_lt i hs
  rw [norm_sub_rev]
  rcases le_total s 1 with h | h
  · obtain ⟨j, s', h3, h4, h5⟩ := dyadic hs h
    have hs' : 0 < s' := by linarith
    have h6 := h2 D i (D.arm i s') (D.arm_lt i hs') (h1 D i s' h3 h4).1 (h1 D i s' h3 h4).2 j
    rw [D.R_iter_arm i hs', ← h5] at h6
    nlinarith
  · have h7 := D.zz_im i (ζ := Complex.I * s) (by rw [I_im']; exact hs)
    rw [I_im'] at h7
    obtain ⟨h1', h2', h3', -⟩ := cay_add (D.norm_η i) (D.y_pos i) (hs.trans_le h7)
    have h8 := (hz D i s (by linarith)).1
    change ‖D.η i - D.arm i s‖ * _ = _ at h2'
    change (1 - ‖D.arm i s‖ ^ 2) * _ = _ at h3'
    set W := ‖D.zz i (Complex.I * s) + Complex.I * D.y i‖ with hW
    have h9 : ‖D.η i - D.arm i s‖ ≤ Q * (1 - ‖D.arm i s‖) := by
      have h10 : ‖D.η i - D.arm i s‖ * W ^ 2 ≤ Q * (1 - ‖D.arm i s‖) * W ^ 2 := by
        have h11 : 1 - ‖D.arm i s‖ ^ 2 ≤ 2 * (1 - ‖D.arm i s‖) := by nlinarith [norm_nonneg (D.arm
            i s)]
        calc _ = ‖D.η i - D.arm i s‖ * W * W := by ring
          _ = 2 * D.y i * W := by rw [h2']
          _ ≤ 2 * D.y i * (Q * (D.zz i (Complex.I * s)).im) := mul_le_mul_of_nonneg_left h8 (by
              linarith [D.y_pos i])
          _ = Q * ((1 - ‖D.arm i s‖ ^ 2) * W ^ 2) / 2 := by rw [h3']; ring
          _ ≤ Q * (2 * (1 - ‖D.arm i s‖) * W ^ 2) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h11
                (sq_nonneg _)) (by linarith)) two_pos.le
          _ = _ := by ring
      exact le_of_mul_le_mul_right h10 (by positivity)
    nlinarith

/-! ### (c) -/

/-- the hyperbolic speed of the arm -/
noncomputable def vel (i : ℤ) (s : ℝ) : ℝ := 2 * ‖deriv (D.arm i) s‖ / (1 - ‖D.arm i s‖ ^ 2)

lemma zz_diffAt (i : ℤ) {ζ : ℂ} (hζ : 0 < ζ.im) : DifferentiableAt ℂ (D.zz i) ζ := by
  have h1 : DifferentiableAt ℂ (D.τ i) (exp (2 * π * Complex.I * ζ)) :=
    (D.τ_diff i).differentiableAt (isOpen_ball.mem_nhds (by simpa using exp_lt hζ))
  exact differentiableAt_id.add (h1.comp ζ (by fun_prop))

lemma arm_deriv (i : ℤ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (D.arm i)
      (D.η i * (2 * Complex.I * D.y i / (D.zz i (Complex.I * s) + Complex.I * D.y i) ^ 2) *
        (deriv (D.zz i) (Complex.I * s) * Complex.I))
      s :=
  by
  have h7 := D.zz_im i (ζ := Complex.I * s) (by rw [I_im']; exact hs)
  rw [I_im'] at h7
  have h0 := norm_pos_iff.1 (cay_add (D.norm_η i) (D.y_pos i) (hs.trans_le h7)).1
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I s := by
    simpa using (hasDerivAt_id s).ofReal_comp.const_mul Complex.I
  have h2 : HasDerivAt (D.zz i) (deriv (D.zz i) (Complex.I * s)) (Complex.I * s) :=
    (D.zz_diffAt i (by rw [I_im']; exact hs)).hasDerivAt
  have h3 :
    HasDerivAt (fun t : ℝ => D.zz i (Complex.I * t))
      (deriv (D.zz i) (Complex.I * s) * Complex.I) s :=
    HasDerivAt.comp (h₂ := D.zz i) (h := fun t : ℝ => Complex.I * (t : ℂ)) s h2 h1
  have h4 :=
    ((h3.sub_const (Complex.I * D.y i)).fun_div (h3.add_const (Complex.I * D.y i))
          h0).const_mul
      (D.η i)
  exact h4.congr_deriv (by ring)

/-- the Cayley map is an isometry -/
lemma vel_eq (i : ℤ) {s : ℝ} (hs : 0 < s) :
    D.vel i s = ‖deriv (D.zz i) (Complex.I * s)‖ / (D.zz i (Complex.I * s)).im :=
  by
  have h7 := D.zz_im i (ζ := Complex.I * s) (by rw [I_im']; exact hs)
  rw [I_im'] at h7
  have hy := D.y_pos i
  obtain ⟨h1, -, h3, h4⟩ := cay_add (D.norm_η i) hy (hs.trans_le h7)
  change (1 - ‖D.arm i s‖ ^ 2) * _ = _ at h3
  have h5 := (pos (D.arm_lt i hs)).ne'
  have h6 := (hs.trans_le h7).ne'
  rw [vel, (D.arm_deriv i hs).deriv, norm_mul, norm_mul, norm_mul, D.norm_η, norm_I,
    norm_div, norm_pow, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg hy.le,
    Complex.norm_two]
  have h8 := h1.ne'
  rw [div_eq_div_iff h5 h6]
  field_simp
  linear_combination (-‖deriv (D.zz i) (Complex.I * s)‖) * h3

lemma vel_le (i : ℤ) {s : ℝ} (hs : 0 < s) : D.vel i s ≤ 1 / s := by
  have h7 := D.zz_im i (ζ := Complex.I * s) (by rw [I_im']; exact hs)
  rw [I_im'] at h7
  rw [D.vel_eq i hs, div_le_div_iff₀ (hs.trans_le h7) hs, one_mul]
  exact D.speed i hs

lemma vel_nonneg (i : ℤ) {s : ℝ} (hs : 0 < s) : 0 ≤ D.vel i s :=
  div_nonneg (by positivity) (pos (D.arm_lt i hs)).le

lemma vel_cont (i : ℤ) : ContinuousOn (D.vel i) (Ioi 0) :=
  by
  have hop : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const continuous_im
  have h1 : DifferentiableOn ℂ (D.zz i) {ζ : ℂ | 0 < ζ.im} := fun ζ hζ =>
    (D.zz_diffAt i hζ).differentiableWithinAt
  have hm : MapsTo (fun s : ℝ => Complex.I * (s : ℂ)) (Ioi 0) {ζ : ℂ | 0 < ζ.im} :=
    fun s hs => by simpa using hs
  have hc : ContinuousOn (fun s : ℝ => Complex.I * (s : ℂ)) (Ioi 0) := by fun_prop
  have h2 :
    ContinuousOn
      (fun s : ℝ => ‖deriv (D.zz i) (Complex.I * s)‖ / (D.zz i (Complex.I * s)).im)
      (Ioi 0) :=
    (((h1.deriv hop).continuousOn.comp hc hm).norm).div
      (continuous_im.comp_continuousOn (h1.continuousOn.comp hc hm)) fun s hs =>
      ((show (0 : ℝ) < s from hs).trans_le (by simpa using D.zz_im i (hm hs))).ne'
  exact h2.congr fun s hs => D.vel_eq i hs

lemma deriv_rel {g : ℂ → ℂ} {a b : ℝ → ℂ} {s c : ℝ} {a' b' : ℂ} (ha : HasDerivAt a a' s)
    (hg : DifferentiableAt ℂ g (a s)) (hb : HasDerivAt b b' (s / c))
    (h : ∀ᶠ t in 𝓝 s, g (a t) = b (t / c)) : deriv g (a s) * a' = (1 / c : ℝ) • b' :=
  by
  have h1 : HasDerivAt (fun t : ℝ => b (t / c)) ((1 / c : ℝ) • b') s :=
    HasDerivAt.scomp s hb ((hasDerivAt_id s).div_const _)
  have h2 : HasDerivAt (fun t : ℝ => g (a t)) (deriv g (a s) * a') s :=
    HasDerivAt.comp (h₂ := g) (h := a) s hg.hasDerivAt ha
  exact h2.unique (h1.congr_of_eventuallyEq h)

/-- the speed at `s/2^j` is the speed at `s` times the hyperbolic derivative of the `j`-th return -/
lemma vel_iter {i : ℤ} (hM : ∃ C₅ c, Arc.Map C₅ c D.k (D.R i)) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    D.vel i (s / 2 ^ j) * (1 / 2 ^ j) = Arc.HD (D.R i)^[j] (D.arm i s) * D.vel i s := by
  obtain ⟨C₅, c, hM⟩ := hM
  have hsj : 0 < s / 2 ^ j := by positivity
  have hu := D.arm_lt i hs
  have h3 := deriv_rel (D.arm_deriv i hs).differentiableAt.hasDerivAt
    ((hM.iter_diff j).differentiableAt (isOpen_ball.mem_nhds (by simpa using hu))) (c := 2 ^ j)
    (D.arm_deriv i hsj).differentiableAt.hasDerivAt (by
    filter_upwards [lt_mem_nhds hs] with t ht using D.R_iter_arm i ht j)
  have h4 := congrArg norm h3
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity)] at h4
  have h5 := (pos hu).ne'
  have h6 := (pos (D.arm_lt i hsj)).ne'
  rw [vel, vel, Arc.HD, D.R_iter_arm i hs]
  field_simp
  field_simp at h4
  linear_combination -h4

/-- **[Jas26b, Lemma 6.9(c)]**: the part of the lifted arm between `0` and `x_i` has hyperbolic
length at most `C log (10 k)`.
The part over `s ∈ [s₀/2^J, s₀]`, `s₀ = log 2 / (2π)`, is bounded uniformly in `J`. -/
theorem lemma_6_9c (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (D : Data C) (i : ℤ) (J : ℕ),
    ∫ s in (Real.log 2 / (2 * π) / 2 ^ J)..(Real.log 2 / (2 * π)), D.vel i s ≤ K * Real.log (10 *
        D.k) := by
  obtain ⟨A, hA, h1⟩ := arm_start hC
  obtain ⟨N, A', hA', h2⟩ := enter hC hA hA
  obtain ⟨C₅, c, hC₅, hc, hc1, hmap⟩ := map hC
  obtain ⟨M, hM, h3⟩ := Arc.Map.sum_HD (A := A') hc hc1 hC₅ hA'
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  refine ⟨M + N, by linarith, fun D i J => ?_⟩
  set s₀ := Real.log 2 / (2 * π) with hs₀
  have hs1 : 1 / 10 ≤ s₀ := s₀_bounds.1
  have hs2 : s₀ ≤ 1 := s₀_bounds.2
  have hs0 : 0 < s₀ := by linarith
  have hk0 := D.k_pos
  have hk2 : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  have hlog : 1 ≤ Real.log (10 * D.k) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  -- the sum of the hyperbolic derivatives
  have hsum : ∀ s ∈ Icc (s₀ / 2) s₀, ∑ j ∈ Finset.range J, Arc.HD (D.R i)^[j] (D.arm i s)
      ≤ (M + N) * Real.log (10 * D.k) := by
    intro s hs
    have hs' : 0 < s := by linarith [hs.1]
    have hu := D.arm_lt i hs'
    obtain ⟨h4, h5⟩ := h1 D i s (by linarith [hs.1]) (by linarith [hs.2])
    obtain ⟨h6, h7⟩ := h2 D i _ hu h4 h5
    have hH := hmap D i
    have h8 : 1 - ‖(D.R i)^[N] (D.arm i s)‖ ≤ A' / D.k := by
      have := norm_sub_norm_le (D.η i) ((D.R i)^[N] (D.arm i s))
      rw [D.norm_η] at this; linarith [h7 N le_rfl]
    have h9 := h3 D.k (D.R i) hH _ (by linarith) h8 J
    have h10 : ∑ j ∈ Finset.range J, Arc.HD (D.R i)^[j] (D.arm i s) ≤
        N + ∑ j ∈ Finset.range J, Arc.HD (D.R i)^[j] ((D.R i)^[N] (D.arm i s)) := by
      have h11 : ∑ j ∈ Finset.range J, Arc.HD (D.R i)^[j] (D.arm i s) ≤ ∑ j ∈ Finset.range (N +
          J), Arc.HD (D.R i)^[j] (D.arm i s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ =>
            hH.HD_nonneg j hu
      rw [Finset.sum_range_add] at h11
      have h12 : ∑ j ∈ Finset.range N, Arc.HD (D.R i)^[j] (D.arm i s) ≤ N := by
        calc _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun j _ => hH.HD_le_one j hu
          _ = N := by simp
      have h13 : ∑ j ∈ Finset.range J, Arc.HD (D.R i)^[N + j] (D.arm i s) ≤
          ∑ j ∈ Finset.range J, Arc.HD (D.R i)^[j] ((D.R i)^[N] (D.arm i s)) := Finset.sum_le_sum
              fun j _ => by
        rw [add_comm, hH.HD_add j N hu]
        exact mul_le_of_le_one_right (hH.HD_nonneg j (hH.iter_maps N hu)) (hH.HD_le_one N hu)
      linarith
    nlinarith
  have hint : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (D.vel i) volume a b :=
      fun a b ha hb => by
    have h4 : uIcc a b ⊆ Ioi 0 := fun x hx => mem_Ioi.2 ((lt_min ha hb).trans_le hx.1)
    exact ((D.vel_cont i).mono h4).intervalIntegrable
  -- dyadic pieces
  have hpieces : ∀ J : ℕ, ∫ s in (s₀ / 2 ^ J)..s₀, D.vel i s =
      ∑ j ∈ Finset.range J, ∫ s in (s₀ / 2)..s₀, Arc.HD (D.R i)^[j] (D.arm i s) * D.vel i s := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ← ih, add_comm (∫ s in (s₀ / 2 ^ J)..s₀, D.vel i s),
          ← intervalIntegral.integral_add_adjacent_intervals
        (hint (s₀ / 2 ^ (J + 1)) (s₀ / 2 ^ J) (by positivity) (by positivity)) (hint _ _ (by
            positivity) hs0)]
      congr 1
      have h4 := intervalIntegral.integral_comp_div (f := D.vel i) (a := s₀ / 2) (b := s₀) (c :=
          (2 : ℝ) ^ J) (by positivity)
      have e : s₀ / 2 / 2 ^ J = s₀ / 2 ^ (J + 1) := by rw [pow_succ']; field_simp
      rw [e, smul_eq_mul] at h4
      have h5 : ∫ s in (s₀ / 2)..s₀, Arc.HD (D.R i)^[J] (D.arm i s) * D.vel i s =
          ∫ s in (s₀ / 2)..s₀, D.vel i (s / 2 ^ J) * (1 / 2 ^ J) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le (by linarith)] at hs
        exact (D.vel_iter ⟨C₅, c, hmap D i⟩ (by linarith [hs.1]) J).symm
      rw [h5, intervalIntegral.integral_mul_const, h4]
      field_simp
  rw [hpieces]
  have hHD : ∀ j : ℕ, ContinuousOn (fun s => Arc.HD (D.R i)^[j] (D.arm i s) * D.vel i s) (Ioi 0)
      := fun j => by
    have h4 : ContinuousOn (fun s : ℝ => D.vel i (s / 2 ^ j) * (1 / 2 ^ j)) (Ioi 0) :=
      ((D.vel_cont i).comp (by fun_prop) fun s hs => by
        have : (0 : ℝ) < s := hs
        exact mem_Ioi.2 (by positivity)).mul continuousOn_const
    exact h4.congr fun s hs => (D.vel_iter ⟨C₅, c, hmap D i⟩ hs j).symm
  have hsubs : uIcc (s₀ / 2) s₀ ⊆ Ioi 0 := fun s hs => by
    rw [uIcc_of_le (by linarith)] at hs; exact mem_Ioi.2 (by linarith [hs.1])
  rw [← intervalIntegral.integral_finsetSum fun j _ => ((hHD j).mono hsubs).intervalIntegrable]
  have hbound : ∀ s ∈ Icc (s₀ / 2) s₀, ∑ j ∈ Finset.range J, Arc.HD (D.R i)^[j] (D.arm i s)
      * D.vel i s ≤
      (M + N) * Real.log (10 * D.k) * (2 / s₀) := fun s hs => by
    have hs' : 0 < s := by linarith [hs.1]
    rw [← Finset.sum_mul]
    refine mul_le_mul (hsum s hs) ((D.vel_le i hs').trans ?_) (D.vel_nonneg i hs') (by positivity)
    rw [div_le_div_iff₀ hs' hs0]; linarith [hs.1]
  have h4 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : s₀ / 2 ≤ s₀)
    ((continuousOn_finsetSum _ fun j _ => (hHD j).mono hsubs).intervalIntegrable)
    (intervalIntegrable_const (c := (M + N) * Real.log (10 * D.k) * (2 / s₀))) hbound
  refine h4.trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  apply le_of_eq
  field_simp; ring

end MLC.Center.Data
