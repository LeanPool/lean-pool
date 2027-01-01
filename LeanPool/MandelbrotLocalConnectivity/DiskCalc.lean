/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NearTools
public import LeanPool.MandelbrotLocalConnectivity.Koebe
public import LeanPool.MandelbrotLocalConnectivity.StripHarnack

/-! # A disk calculation, [Jas26b, Lemma 6.6]

Partial returns `I j` of a germ whose `k`-th iterate is close to the identity are close to
rotations. The paper averages over
the `k`-th roots of unity and compares with an integral; here the maximum principle is used
instead. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Disk

/-- A holomorphic function on the disk with small real part is small, up to a logarithm. -/
lemma log_growth {l : ℂ → ℂ} {m : ℝ} (hm : 0 < m) (hl : DifferentiableOn ℂ l (ball 0 1))
    (h0 : l 0 = 0) (hre : ∀ z ∈ ball (0 : ℂ) 1, |(l z).re| ≤ m) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖l z‖ ≤ -(6 * m * Real.log (1 - ‖z‖)) :=
  by
  have hd : ∀ w : ℂ, ‖w‖ < 1 → ‖deriv l w‖ ≤ 6 * m / (1 - ‖w‖) :=
    by
    intro w hw
    have hsub : ball w (1 - ‖w‖) ⊆ ball 0 1 :=
      ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have h1 :=
      MLC.Harnack.norm_deriv_le (g := fun z => l z + (2 * m : ℝ)) (z := w) (R := 1 - ‖w‖)
        (by linarith) ((hl.mono hsub).add_const _)
        (fun u hu => by
          have := abs_le.1 (hre u (hsub hu)); simp only [add_re, ofReal_re]
          linarith [this.1])
    rw [deriv_add_const] at h1
    refine h1.trans ?_
    have h2 := (abs_le.1 (hre w (by simpa using hw))).2
    have h3 : 0 < 1 - ‖w‖ := by linarith
    refine div_le_div_of_nonneg_right ?_ h3.le
    simp only [add_re, ofReal_re]; linarith
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * z‖ ≤ ‖z‖ := fun t ht => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1];
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hder :
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => l (t * z)) (deriv l (t * z) * z) t :=
    by
    intro t ht
    have h1 : HasDerivAt l (deriv l (t * z)) (t * z) :=
      (hl.differentiableAt
          (isOpen_ball.mem_nhds (by simpa using (hin t ht).trans_lt hz))).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
    exact h1.comp t h2
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * ‖z‖ := fun t ht => by
    nlinarith [norm_nonneg z, ht.1, ht.2]
  have key :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := (0 : ℝ)) (b := 1) (f :=
      fun t : ℝ => l (t * z)) (f' := fun t => deriv l (t * z) * z) (B := fun t =>
      -(6 * m * Real.log (1 - t * ‖z‖))) (B' := fun t => 6 * m * ‖z‖ / (1 - t * ‖z‖))
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [h0])
      (fun t ht => by
        have := (hpos t ht).ne'
        fun_prop (disch := assumption))
      (fun t ht => by
        have h1 := (hpos t ⟨ht.1, ht.2.le⟩).ne'
        have h2 : HasDerivAt (fun t : ℝ => 1 - t * ‖z‖) (-‖z‖) t := by
          simpa using ((hasDerivAt_id t).mul_const ‖z‖).const_sub 1
        have h3 := ((h2.log h1).const_mul (6 * m)).neg
        refine (h3.congr_deriv ?_).hasDerivWithinAt
        ring)
      (fun t ht => by
        have h1 := hin t ⟨ht.1, ht.2.le⟩
        rw [norm_mul]
        have h2 := hd (t * z) (h1.trans_lt hz)
        rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1] at h2
        calc
          ‖deriv l (t * z)‖ * ‖z‖ ≤ 6 * m / (1 - t * ‖z‖) * ‖z‖ := by gcongr
          _ = _ := by ring)
      (right_mem_Icc.2 zero_le_one)
  simpa using key

/-- the hypotheses of [Jas26b, Lemma 6.6]; `ζ` is the paper's `ξBar` -/
structure Data (k : ℕ) (A₀ Cξ L : ℝ) (ζ : ℂ) (J : ℕ → ℂ → ℂ) : Prop where
  two_le : 2 ≤ k
  one_le_A : 1 ≤ A₀
  eps : A₀ / k ≤ 1 / 32
  hL : Real.log (10 * k) ≤ L
  prim : IsPrimitiveRoot ζ k
  J0 : ∀ u, J 0 u = u
  diff : ∀ j ≤ k, DifferentiableOn ℂ (J j) (ball 0 (1 - A₀ / k))
  maps : ∀ j ≤ k, MapsTo (J j) (ball 0 (1 - A₀ / k)) (ball 0 1)
  zero : ∀ j ≤ k, J j 0 = 0
  semi : ∀ i j, i + j ≤ k → ∀ᶠ u in 𝓝 0, J i (J j u) = J (i + j) u
  near : ∀ u ∈ ball (0 : ℂ) (1 - A₀ / k), ‖J k u - u‖ ≤ A₀ / k
  der : ‖deriv (J 1) 0 - ζ‖ ≤ Cξ / k ^ 2

namespace Data
variable {k : ℕ} {A₀ Cξ L : ℝ} {ζ : ℂ} {J : ℕ → ℂ → ℂ} (H : Data k A₀ Cξ L ζ J)
include H

lemma k_pos : (0 : ℝ) < k := by have := H.two_le; exact_mod_cast (by omega : 0 < k)

lemma eps_pos : 0 < A₀ / k := div_pos (by linarith [H.one_le_A]) H.k_pos

lemma one_div_le : 1 / (k : ℝ) ≤ A₀ / k := div_le_div_of_nonneg_right H.one_le_A H.k_pos.le

/-- (6.6), upper bound -/
lemma upper {j : ℕ} (hj : j ≤ k) {u : ℂ} (hu : ‖u‖ < 1 - A₀ / k) :
    ‖J j u‖ ≤ (1 + 2 * (A₀ / k)) * ‖u‖ :=
  by
  have h1 := H.eps_pos; have h2 := H.eps
  have h3 :=
    dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1) (H.diff j hj)
      (by rw [H.zero j hj]; exact (H.maps j hj).mono_right ball_subset_closedBall) (z := u)
      (by simpa using hu)
  rw [H.zero j hj, dist_zero_right, dist_zero_right] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [div_le_iff₀ (by linarith)]; nlinarith

lemma lt_of_lt {j : ℕ} (hj : j ≤ k) {u : ℂ} {a : ℝ} (hu : ‖u‖ < 1 - a) (ha : A₀ / k ≤ a) :
    ‖J j u‖ < 1 - a + 2 * (A₀ / k) :=
  by
  have h1 := H.eps_pos
  have := H.upper hj (hu.trans_le (by linarith))
  nlinarith [norm_nonneg u]

/-- composition on a definite disk -/
lemma comp {i j : ℕ} (hij : i + j ≤ k) {u : ℂ} (hu : ‖u‖ < 1 - 8 * (A₀ / k)) :
    J i (J j u) = J (i + j) u := by
  have h1 := H.eps_pos; have h2 := H.eps
  have hsub : ball (0 : ℂ) (1 - 8 * (A₀ / k)) ⊆ ball 0 (1 - A₀ / k) :=
    ball_subset_ball (by linarith)
  have h3 : DifferentiableOn ℂ (fun u => J i (J j u)) (ball 0 (1 - 8 * (A₀ / k))) :=
    (H.diff i (by omega)).comp ((H.diff j (by omega)).mono hsub) fun v hv =>
      by
      rw [mem_ball_zero_iff] at hv ⊢
      linarith [H.lt_of_lt (j := j) (by omega) hv (by linarith)]
  exact
    (h3.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (((H.diff _ hij).mono hsub).analyticOnNhd isOpen_ball)
      (convex_ball _ _).isPreconnected (mem_ball_self (by linarith)) (H.semi i j hij)
      (by simpa using hu)

/-- `I` commutes with `I_j` -/
lemma comm {j : ℕ} (hj : j ≤ k) {u : ℂ} (hu : ‖u‖ < 1 - 16 * (A₀ / k)) :
    J k (J j u) = J j (J k u) := by
  have h1 := H.eps_pos
  have h2 := H.lt_of_lt hj hu (by linarith)
  have h3 : J j (J (k - j) (J j u)) = J k (J j u) :=
    by
    have := H.comp (i := j) (j := k - j) (by omega) (u := J j u) (by linarith)
    rwa [show j + (k - j) = k by omega] at this
  have h4 : J (k - j) (J j u) = J k u :=
    by
    have := H.comp (i := k - j) (j := j) (by omega) (u := u) (by linarith)
    rwa [show k - j + j = k by omega] at this
  rw [← h3, h4]

/-- `|I(u) - u| ≤ 2 ε |u|` -/
lemma near' {u : ℂ} (hu : ‖u‖ < 1 - A₀ / k) : ‖J k u - u‖ ≤ 2 * (A₀ / k) * ‖u‖ :=
  by
  have h1 := H.eps_pos; have h2 := H.eps
  have h3 :=
    dist_le_div_mul_dist_of_mapsTo_ball (f := fun u => J k u - u) (R₂ := A₀ / k) (c := 0)
      ((H.diff k le_rfl).sub differentiableOn_id)
      (fun v hv => by simpa [H.zero k le_rfl, dist_eq_norm] using H.near v hv) (z := u)
      (by simpa using hu)
  simp only [H.zero k le_rfl, sub_zero, dist_zero_right] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- (6.6), lower bound -/
lemma lower {j : ℕ} (hj : j ≤ k) {u : ℂ} (hu : ‖u‖ < 1 - 8 * (A₀ / k)) :
    (1 - 4 * (A₀ / k)) * ‖u‖ ≤ ‖J j u‖ :=
  by
  have h1 := H.eps_pos; have h2 := H.eps
  have h3 := H.lt_of_lt hj hu (by linarith)
  have h4 := H.comp (i := k - j) (j := j) (by omega) hu
  rw [show k - j + j = k by omega] at h4
  have h5 := H.upper (j := k - j) (by omega) (u := J j u) (by linarith)
  rw [h4] at h5
  have h6 := H.near' (u := u) (by linarith)
  have h7 : ‖u‖ ≤ ‖J k u‖ + ‖J k u - u‖ := by
    have := norm_sub_le (J k u) (J k u - u); rwa [sub_sub_cancel] at this
  have h8 := norm_nonneg u
  have h9 := norm_nonneg (J j u)
  have h10 : (1 - 2 * (A₀ / k)) * ‖u‖ ≤ (1 + 2 * (A₀ / k)) * ‖J j u‖ := by linarith
  by_contra! hc
  have h11 :
    (1 + 2 * (A₀ / k)) * ‖J j u‖ < (1 + 2 * (A₀ / k)) * ((1 - 4 * (A₀ / k)) * ‖u‖) :=
    mul_lt_mul_of_pos_left hc (by linarith)
  nlinarith [mul_nonneg (sq_nonneg (A₀ / k)) h8]

lemma deriv_J {j : ℕ} (hj : j ≤ k) : HasDerivAt (J j) (deriv (J 1) 0 ^ j) 0 :=
  by
  have h1 := H.eps
  have hd : ∀ j ≤ k, HasDerivAt (J j) (deriv (J j) 0) 0 := fun j hj =>
    ((H.diff j hj).differentiableAt (ball_mem_nhds _ (by linarith))).hasDerivAt
  induction j with
  | zero =>
    have : J 0 = id := funext H.J0
    rw [this, pow_zero]; exact hasDerivAt_id _
  | succ j ih =>
    have h2 := ih (by omega)
    have h3 : HasDerivAt (J 1) (deriv (J 1) 0) (J j 0) := by
      rw [H.zero j (by omega)]; exact hd 1 (by omega)
    have h4 :=
      (h3.comp 0 h2).congr_of_eventuallyEq (f₁ := J (j + 1))
        (by
          filter_upwards [H.semi 1 j (by omega)] with u hu
          rw [Function.comp_apply, hu, add_comm])
    rwa [pow_succ']

/-- the size of the powers of the derivative -/
lemma pow_bounds (hC : 1 ≤ Cξ) (hk : 4 * Cξ ≤ k) {j : ℕ} (hj : j ≤ k) :
    |Real.log ‖deriv (J 1) 0 ^ j‖| ≤ 2 * Cξ * (A₀ / k) ∧
      ‖deriv (J 1) 0 ^ j - ζ ^ j‖ ≤ 4 * Cξ * (A₀ / k) :=
  by
  have hk0 := H.k_pos
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast H.two_le
  set lam := deriv (J 1) 0
  have hζ : ‖ζ‖ = 1 := H.prim.norm'_eq_one (by have := H.two_le; omega)
  set e := Cξ / (k : ℝ) ^ 2 with he
  have hke : k * e ≤ Cξ * (A₀ / k) :=
    by
    have : k * e = Cξ * (1 / k) := by rw [he]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left H.one_div_le (by linarith)
  have he0 : 0 < e := by positivity
  have he2 : e ≤ 1 / 8 := by rw [he, div_le_iff₀ (by positivity)]; nlinarith
  have h1 : |‖lam‖ - 1| ≤ e := by rw [← hζ]; exact (abs_norm_sub_norm_le _ _).trans H.der
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  have hlog : |Real.log ‖lam‖| ≤ 2 * e :=
    by
    rw [abs_le]; constructor
    · have := Real.one_sub_inv_le_log_of_pos (show 0 < ‖lam‖ by linarith)
      have h2 : ‖lam‖⁻¹ ≤ 1 + 2 * e := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      linarith
    · have := Real.log_le_sub_one_of_pos (show 0 < ‖lam‖ by linarith)
      linarith
  constructor
  · rw [norm_pow, Real.log_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    calc
      (j : ℝ) * |Real.log ‖lam‖| ≤ k * (2 * e) := by gcongr
      _ ≤ _ := by linarith
  · have h3 : ∀ i ≤ k, ‖lam‖ ^ i ≤ 2 := by
      intro i hi
      have hi' : (i : ℝ) ≤ k := by exact_mod_cast hi
      have h4 : ‖lam‖ ^ i ≤ Real.exp (i * e) := by
        rw [Real.exp_natCast_mul]; gcongr
        linarith [Real.add_one_le_exp e]
      have h5 : i * e ≤ 1 / 4 :=
        by
        have : k * e = Cξ / k := by rw [he]; field_simp
        have h6 : Cξ / k ≤ 1 / 4 := by rw [div_le_iff₀ hk0]; linarith
        nlinarith
      have h7 : Real.exp (i * e) ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 h5
      have h8 : Real.exp (1 / 4) ≤ 2 :=
        by
        have :=
          Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
        norm_num at this ⊢; linarith
      linarith
    have h9 : ∀ i ≤ k, ‖lam ^ i - ζ ^ i‖ ≤ i * (2 * e) :=
      by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        have e1 :
          lam ^ (i + 1) - ζ ^ (i + 1) = lam ^ i * (lam - ζ) + (lam ^ i - ζ ^ i) * ζ := by
          ring
        rw [e1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, hζ, mul_one, norm_pow]
        have := mul_le_mul (h3 i (by omega)) H.der (norm_nonneg _) (by norm_num)
        push_cast; linarith [ih (by omega)]
    calc
      ‖lam ^ j - ζ ^ j‖ ≤ j * (2 * e) := h9 j hj
      _ ≤ k * (2 * e) := by gcongr
      _ ≤ _ := by nlinarith [H.eps_pos]

lemma one_le_L : 1 ≤ L := by
  refine le_trans ?_ H.hL
  rw [Real.le_log_iff_exp_le (by have := H.k_pos; positivity)]
  have h1 : (2 : ℝ) ≤ k := by exact_mod_cast H.two_le
  linarith [Real.exp_one_lt_d9]

/--
**[Jas26b, Lemma 6.6], first estimate**, `C₁ = 250 Cξ`: `I_j` is close to the rotation `ζ^j`.
-/
theorem rot (hC : 1 ≤ Cξ) (hs : 60 * Cξ * (A₀ / k * L) ≤ 1) {j : ℕ} (hj : j ≤ k) {u : ℂ}
    (hu : ‖u‖ ≤ 1 - 16 * (A₀ / k)) : ‖J j u - ζ ^ j * u‖ ≤ 250 * Cξ * (A₀ / k * L) :=
  by
  have hL1 := H.one_le_L
  have h1 := H.eps_pos; have h2 := H.eps; have hk0 := H.k_pos
  have hεL : A₀ / k ≤ A₀ / k * L := le_mul_of_one_le_right h1.le hL1
  have hCε : Cξ * (A₀ / k) ≤ Cξ * (A₀ / k * L) := by gcongr
  have hk4 : 4 * Cξ ≤ k :=
    by
    have h3 : Cξ * (1 / k) ≤ Cξ * (A₀ / k) :=
      mul_le_mul_of_nonneg_left H.one_div_le (by linarith)
    have h4 : Cξ / k ≤ 1 / 60 := by rw [← mul_one_div]; linarith
    rw [div_le_iff₀ hk0] at h4; linarith
  obtain ⟨hlog, hpow⟩ := H.pow_bounds hC hk4 hj
  set lj := deriv (J 1) 0 ^ j with hlj
  have hζ : ‖ζ ^ j‖ = 1 := by
    rw [norm_pow, H.prim.norm'_eq_one (by have := H.two_le; omega), one_pow]
  have hlj1 : ‖lj‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' lj (ζ ^ j); rw [hζ] at this; linarith
  have hlj0 : lj ≠ 0 := by intro h; rw [h, zero_sub, norm_neg, hζ] at hpow; linarith
  set R := 1 - 8 * (A₀ / k) with hR
  have hR0 : 0 < R := by linarith
  set q := fun z : ℂ => dslope (J j) 0 (R * z) with hq
  have hmap : ∀ z : ℂ, ‖z‖ < 1 → ‖(R : ℂ) * z‖ < R := fun z hz => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hR0.le];
    exact mul_lt_of_lt_one_right hR0 hz
  have hq0 : q 0 = lj := by
    simp only [hq, mul_zero, dslope_same]
    exact (H.deriv_J hj).deriv
  have hqv : ∀ z : ℂ, z ≠ 0 → q z = J j (R * z) / (R * z) := fun z hz =>
    by
    have : (R : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast hR0.ne') hz
    simp only [hq];
    rw [dslope_of_ne _ this, slope_def_field, H.zero j hj, sub_zero, sub_zero]
  have hqd : DifferentiableOn ℂ q (ball 0 1) :=
    by
    have h3 : DifferentiableOn ℂ (dslope (J j) 0) (ball 0 (1 - A₀ / k)) :=
      (Complex.differentiableOn_dslope (ball_mem_nhds _ (by linarith))).2 (H.diff j hj)
    exact
      h3.comp (by fun_prop) fun z hz => by
        rw [mem_ball_zero_iff] at hz ⊢
        linarith [hmap z hz]
          -- `|q|` is close to `1`
  have hqb :
    ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → 1 - 4 * (A₀ / k) ≤ ‖q z‖ ∧ ‖q z‖ ≤ 1 + 2 * (A₀ / k) :=
    by
    intro z hz hz0
    have h3 := hmap z (by simpa using hz)
    have h4 : (R : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast hR0.ne') hz0
    have h5 := norm_pos_iff.2 h4
    rw [hqv z hz0, norm_div, le_div_iff₀ h5, div_le_iff₀ h5]
    exact ⟨H.lower hj h3, H.upper hj (by linarith)⟩
  have hqne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 :=
    by
    intro z hz h
    rcases eq_or_ne z 0 with rfl | h0
    · exact hlj0 (hq0 ▸ h)
    · have := (hqb z hz h0).1; rw [h, norm_zero] at this; linarith
  obtain ⟨l, hl0, hld, hle⟩ := MLC.Koebe.exists_log hqd hqne
  have hre : ∀ z ∈ ball (0 : ℂ) 1, |(l z).re| ≤ 10 * Cξ * (A₀ / k) :=
    by
    intro z hz
    rcases eq_or_ne z 0 with rfl | h0
    · rw [hl0, zero_re, abs_zero]; positivity
    · have h3 := congrArg (fun w => Real.log ‖w‖) (hle z hz)
      simp only [norm_exp, Real.log_exp, hq0] at h3
      rw [norm_div,
        Real.log_div (norm_ne_zero_iff.2 (hqne z hz)) (norm_ne_zero_iff.2 hlj0)] at h3
      obtain ⟨h4, h5⟩ := hqb z hz h0
      have h6 : Real.log ‖q z‖ ≤ 2 * (A₀ / k) := by
        have := Real.log_le_sub_one_of_pos (norm_pos_iff.2 (hqne z hz)); linarith
      have h7 : -(8 * (A₀ / k)) ≤ Real.log ‖q z‖ :=
        by
        have h8 := Real.one_sub_inv_le_log_of_pos (norm_pos_iff.2 (hqne z hz))
        have h9 : ‖q z‖⁻¹ ≤ 1 + 8 * (A₀ / k) := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
        linarith
      obtain ⟨h10, h11⟩ := abs_le.1 hlog
      have h12 : A₀ / k ≤ Cξ * (A₀ / k) := le_mul_of_one_le_left h1.le hC
      rw [h3, abs_le];
      constructor <;>
        linarith
          -- the point
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [H.zero j hj, mul_zero, sub_zero, norm_zero]; positivity
  set z := u / R with hz
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  have hRz : (R : ℂ) * z = u := by rw [hz, mul_div_cancel₀ _ hRC]
  have hz0 : z ≠ 0 := div_ne_zero hu0 (by exact_mod_cast hR0.ne')
  have hzn : ‖z‖ ≤ 1 - 8 * (A₀ / k) := by
    rw [hz, norm_div, norm_real, Real.norm_of_nonneg hR0.le, div_le_iff₀ hR0]; nlinarith
  have hz1 : ‖z‖ < 1 := by linarith
  have hzb : z ∈ ball (0 : ℂ) 1 := by simpa using hz1
  have hlz : ‖l z‖ ≤ 60 * Cξ * (A₀ / k * L) :=
    by
    have h3 :=
      log_growth (m := 10 * Cξ * (A₀ / k)) (by positivity)
        (fun w hw => (hld w hw).differentiableAt.differentiableWithinAt) hl0 hre hz1
    have h4 : -L ≤ Real.log (1 - ‖z‖) :=
      by
      have h5 : 1 / (10 * (k : ℝ)) ≤ 1 - ‖z‖ :=
        by
        have h6 : 1 / (10 * (k : ℝ)) ≤ 1 / k := one_div_le_one_div_of_le hk0 (by linarith)
        linarith [H.one_div_le]
      have h7 := Real.log_le_log (by positivity) h5
      rw [one_div, Real.log_inv] at h7
      linarith [H.hL]
    have h8 : 0 ≤ 6 * (10 * Cξ * (A₀ / k)) := by positivity
    nlinarith
  have hexp := Complex.norm_exp_sub_one_le (hlz.trans hs)
  rw [hle z hzb, hq0, hqv z hz0, hRz] at hexp
  have h3 : J j u - ζ ^ j * u = lj * u * (J j u / u / lj - 1) + (lj - ζ ^ j) * u := by
    field_simp; ring
  have hu1 : ‖u‖ ≤ 1 := by linarith
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul]
  have h4 : ‖lj‖ * ‖u‖ * ‖J j u / u / lj - 1‖ ≤ 2 * 1 * (2 * (60 * Cξ * (A₀ / k * L))) := by
    gcongr; exact hexp.trans (by linarith)
  have h5 : ‖lj - ζ ^ j‖ * ‖u‖ ≤ 4 * Cξ * (A₀ / k) * 1 := by gcongr
  have h6 : 0 ≤ Cξ * (A₀ / k * L) := by positivity
  linarith

omit H in
/-- a point of a circle is close to the orbit of another one under the `k`-th roots of unity
-/
lemma exists_root {k : ℕ} (hk : 2 ≤ k) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) {u w : ℂ}
    (h : ‖w‖ = ‖u‖) (hu : ‖u‖ ≤ 1) : ∃ m : ℕ, ‖w - ζ ^ m * u‖ ≤ 2 * π / k :=
  by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpi := Real.pi_pos
  rcases eq_or_ne u 0 with rfl | hu0
  · have : w = 0 := by simpa using h
    refine ⟨0, ?_⟩
    rw [this, mul_zero, sub_self, norm_zero]
    positivity
  set t := arg (w / u)
  have hw : w = exp (t * I) * u :=
    by
    have h1 := norm_mul_exp_arg_mul_I (w / u)
    rw [norm_div, h, div_self (norm_ne_zero_iff.2 hu0), ofReal_one, one_mul] at h1
    rw [h1, div_mul_cancel₀ _ hu0]
  set n := round (t * k / (2 * π))
  have h1 := abs_sub_round (t * k / (2 * π))
  have hr : (exp (2 * π * I * n / k)) ^ k = 1 :=
    by
    rw [← exp_natCast_mul,
      show (k : ℂ) * (2 * π * I * n / k) = n * (2 * π * I)
        by
        have : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
        field_simp]
    exact exp_int_mul_two_pi_mul_I n
  have : NeZero k := ⟨by omega⟩
  obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one hr
  refine ⟨m, ?_⟩
  have e1 : exp (2 * π * I * n / k) = exp (((2 * π * n / k : ℝ) : ℂ) * I) := by
    congr 1
    push_cast
    ring
  rw [hm, hw, e1, ← sub_mul, norm_mul]
  have e2 :
    exp ((t : ℂ) * I) - exp (((2 * π * n / k : ℝ) : ℂ) * I) =
      exp (((2 * π * n / k : ℝ) : ℂ) * I) * (exp (I * ((t - 2 * π * n / k : ℝ) : ℂ)) - 1) :=
    by rw [mul_sub, ← exp_add, mul_one]; congr 2; push_cast; ring
  rw [e2, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t - 2 * π * n / k)
  have h3 : ‖t - 2 * π * n / k‖ ≤ 2 * π / k * (1 / 2) :=
    by
    have : t - 2 * π * n / k = 2 * π / k * (t * k / (2 * π) - n) := by field_simp
    rw [this, norm_mul, Real.norm_of_nonneg (by positivity)]
    gcongr; exact h1
  calc
    ‖exp (I * ((t - 2 * π * n / k : ℝ) : ℂ)) - 1‖ * ‖u‖ ≤ 2 * π / k * (1 / 2) * 1 := by
      gcongr; exact h2.trans h3
    _ ≤ _ := by
      have : 0 < 2 * π / k := by positivity
      linarith

private lemma rotation_defect_bound (hC : 1 ≤ Cξ) (hs : 60 * Cξ * (A₀ / k * L) ≤ 1)
    {u : ℂ} (hu : (32 + 1000 * Cξ) * (A₀ / k * L) ≤ 1 - ‖u‖) :
    let ε := A₀ / k
    let C₁ := 250 * Cξ
    let d := 1 - ‖u‖
    let E : ℂ → ℂ := fun v => J k v - v
    ∀ j < k, ‖E (ζ ^ j * u) - ζ ^ j * E u‖ ≤ 12 * C₁ * (ε ^ 2 * L / d) := by
  have hL1 := H.one_le_L
  have h1 := H.eps_pos; have h2 := H.eps; have hk0 := H.k_pos
  intro ε C₁ d E
  have hE : E = fun v => J k v - v := rfl
  have hεL : ε ≤ ε * L := le_mul_of_one_le_right h1.le hL1
  have hd1 : 32 * ε ≤ d := by
    nlinarith [mul_pos (show 0 < Cξ by linarith) (h1.trans_le hεL)]
  have hd2 : 4 * C₁ * (ε * L) ≤ d := by
    nlinarith [mul_pos (show 0 < Cξ by linarith) (h1.trans_le hεL)]
  have hd0 : 0 < d := by linarith
  have hζ1 : ‖ζ‖ = 1 := H.prim.norm'_eq_one (by have := H.two_le; omega)
  have hζj : ∀ j : ℕ, ‖ζ ^ j‖ = 1 := fun j => by rw [norm_pow, hζ1, one_pow]
  have hEd : DifferentiableOn ℂ E (ball 0 (1 - ε)) :=
    (H.diff k le_rfl).sub differentiableOn_id
  have hsub : ∀ v : ℂ, ‖v‖ = ‖u‖ → ∀ w ∈ ball v (d / 2), ‖w‖ < 1 - 16 * ε :=
    fun v hv w hw => by
    rw [mem_ball_iff_norm] at hw
    have := norm_le_norm_add_norm_sub' w v
    rw [hv] at this;
    linarith
  intro j hj
  have hEu : ‖E u‖ ≤ 2 * ε :=
    by
    refine (H.near' (by linarith)).trans ?_
    exact mul_le_of_le_one_right (by linarith) (by linarith)
  have a1 :
    ‖(J j (J k u) - ζ ^ j * J k u) - (J j u - ζ ^ j * u)‖ ≤ 8 * C₁ * (ε ^ 2 * L / d) :=
    by
    have h3 :=
      MLC.Near.osc (g := fun v => J j v - ζ ^ j * v) (a := u) (ρ := d / 2) (C :=
        C₁ * (ε * L)) (z := J k u)
        (((H.diff j hj.le).sub (by fun_prop)).mono fun w hw => by
          rw [mem_ball_zero_iff]
          linarith [hsub u rfl w hw])
        (fun w hw => H.rot hC hs hj.le (hsub u rfl w hw).le)
        (by rw [mem_ball_iff_norm]; exact hEu.trans_lt (by linarith))
    refine h3.trans ?_
    calc
      2 * (C₁ * (ε * L)) / (d / 2) * ‖J k u - u‖ ≤
          2 * (C₁ * (ε * L)) / (d / 2) * (2 * ε) :=
        by gcongr
      _ = _ := by field_simp; ring
  have a2 : ‖E (J j u) - E (ζ ^ j * u)‖ ≤ 4 * C₁ * (ε ^ 2 * L / d) :=
    by
    have h4 := H.rot hC hs hj.le (u := u) (by linarith)
    have h5 : ‖ζ ^ j * u‖ = ‖u‖ := by rw [norm_mul, hζj, one_mul]
    have hpos : 0 < C₁ * (ε * L) := by positivity
    have h3 :=
      MLC.Near.osc (g := E) (a := ζ ^ j * u) (ρ := d / 2) (C := ε) (z := J j u)
        (hEd.mono fun w hw => by rw [mem_ball_zero_iff]; linarith [hsub _ h5 w hw])
        (fun w hw => H.near w (by rw [mem_ball_zero_iff]; linarith [hsub _ h5 w hw]))
        (by rw [mem_ball_iff_norm]; exact h4.trans_lt (by linarith))
    refine h3.trans ?_
    calc
      2 * ε / (d / 2) * ‖J j u - ζ ^ j * u‖ ≤ 2 * ε / (d / 2) * (C₁ * (ε * L)) := by
        gcongr
      _ = _ := by field_simp; ring
  have a3 :
    E (ζ ^ j * u) - ζ ^ j * E u =
      ((J j (J k u) - ζ ^ j * J k u) - (J j u - ζ ^ j * u)) -
        (E (J j u) - E (ζ ^ j * u)) :=
    by simp only [hE]; rw [H.comm hj.le (u := u) (by linarith)]; ring
  rw [a3]
  refine (norm_sub_le _ _).trans ?_
  linarith
/-- **[Jas26b, Lemma 6.6], second estimate** without the factor `|u|²`. -/
theorem second (hC : 1 ≤ Cξ) (hs : 60 * Cξ * (A₀ / k * L) ≤ 1) {u : ℂ}
    (hu : (32 + 1000 * Cξ) * (A₀ / k * L) ≤ 1 - ‖u‖) :
    ‖J k u - deriv (J 1) 0 ^ k * u‖ ≤
      (12 * (250 * Cξ) + 52) * ((A₀ / k) ^ 2 * L / (1 - ‖u‖)) :=
  by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d2
  have hL1 := H.one_le_L
  have h1 := H.eps_pos; have h2 := H.eps; have hk0 := H.k_pos
  set ε := A₀ / k with hε
  set C₁ := 250 * Cξ with hC₁
  have hεL : ε ≤ ε * L := le_mul_of_one_le_right h1.le hL1
  set d := 1 - ‖u‖ with hd
  have hd1 : 32 * ε ≤ d := by
    nlinarith [mul_pos (show 0 < Cξ by linarith) (h1.trans_le hεL)]
  have hd2 : 4 * C₁ * (ε * L) ≤ d := by
    nlinarith [mul_pos (show 0 < Cξ by linarith) (h1.trans_le hεL)]
  have hd0 : 0 < d := by linarith
  have hζ1 : ‖ζ‖ = 1 := H.prim.norm'_eq_one (by have := H.two_le; omega)
  have hζj : ∀ j : ℕ, ‖ζ ^ j‖ = 1 := fun j => by rw [norm_pow, hζ1, one_pow]
  set E := fun v => J k v - v with hE
  have hEd : DifferentiableOn ℂ E (ball 0 (1 - ε)) :=
    (H.diff k le_rfl).sub differentiableOn_id
  have hsub : ∀ v : ℂ, ‖v‖ = ‖u‖ → ∀ w ∈ ball v (d / 2), ‖w‖ < 1 - 16 * ε :=
    fun v hv w hw => by
    rw [mem_ball_iff_norm] at hw
    have := norm_le_norm_add_norm_sub' w v
    rw [hv] at this;
    linarith
  have hterm := rotation_defect_bound H hC hs hu
  -- The averaged function divided by the input.
  set e := dslope E 0 with he
  have hE0 : E 0 = 0 := by simp [hE, H.zero k le_rfl]
  have hev : ∀ v, v * e v = E v := fun v => by
    have := sub_smul_dslope E 0 v; rwa [hE0, sub_zero, sub_zero, smul_eq_mul] at this
  have hed : DifferentiableOn ℂ e (ball 0 (1 - ε)) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ (by linarith))).2 hEd
  have heb : ∀ v ∈ ball (0 : ℂ) (1 - ε), ‖e v‖ ≤ 2 * ε :=
    by
    have h3 : ∀ v ∈ ball (0 : ℂ) (1 - ε), v ≠ 0 → ‖e v‖ ≤ 2 * ε := fun v hv h0 =>
      by
      have h4 := H.near' (u := v) (by simpa using hv)
      have h5 : ‖v‖ * ‖e v‖ ≤ 2 * ε * ‖v‖ := by rw [← norm_mul, hev]; exact h4
      have h6 := norm_pos_iff.2 h0
      exact le_of_mul_le_mul_left (by linarith) h6
    intro v hv
    rcases eq_or_ne v 0 with rfl | h0
    · have h4 : ContinuousAt e 0 :=
        (hed.differentiableAt (ball_mem_nhds _ (by linarith))).continuousAt
      refine le_of_tendsto (h4.tendsto.norm.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by linarith : 0 < 1 - ε))] with w a b
      exact h3 w b a
    · exact h3 v hv h0
  set g := fun v => (∑ j ∈ Finset.range k, e (ζ ^ j * v)) / k with hg
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hrotmem : ∀ (j : ℕ) (v : ℂ), ‖ζ ^ j * v‖ = ‖v‖ := fun j v => by
    rw [norm_mul, hζj, one_mul]
  have hgd : DifferentiableOn ℂ g (ball 0 (1 - ε)) :=
    by
    refine DifferentiableOn.div_const (DifferentiableOn.fun_sum fun j _ => ?_) _
    exact
      hed.comp (by fun_prop) fun v hv => by rw [mem_ball_zero_iff, hrotmem]; simpa using hv
  have hgu : ‖g u * u - E u‖ ≤ 12 * C₁ * (ε ^ 2 * L / d) :=
    by
    have h3 :
      g u * u - E u =
        (∑ j ∈ Finset.range k, (ζ ^ j)⁻¹ * (E (ζ ^ j * u) - ζ ^ j * E u)) / k :=
      by
      have h4 :
        ∀ j ∈ Finset.range k,
          (ζ ^ j)⁻¹ * (E (ζ ^ j * u) - ζ ^ j * E u) = e (ζ ^ j * u) * u - E u :=
        fun j _ =>
        by
        have h5 : ζ ^ j ≠ 0 := norm_ne_zero_iff.1 (by rw [hζj]; norm_num)
        rw [← hev (ζ ^ j * u)]; field_simp
      rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, hg]
      simp only []
      rw [div_mul_eq_mul_div, eq_div_iff hkC, sub_mul, div_mul_cancel₀ _ hkC]; ring
    rw [h3, norm_div, Complex.norm_natCast, div_le_iff₀ hk0]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range k, ‖(ζ ^ j)⁻¹ * (E (ζ ^ j * u) - ζ ^ j * E u)‖ ≤
          ∑ _j ∈ Finset.range k, 12 * C₁ * (ε ^ 2 * L / d) :=
        Finset.sum_le_sum fun j hj => by
          rw [norm_mul, norm_inv, hζj, inv_one, one_mul]
          exact hterm j (Finset.mem_range.1 hj)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  -- The averaged function is invariant under the roots of unity.
  have hinv1 : ∀ v, g (ζ * v) = g v := fun v =>
    by
    simp only [hg]; congr 1
    have h3 := Finset.sum_range_succ (fun j => e (ζ ^ j * v)) k
    have h4 := Finset.sum_range_succ' (fun j => e (ζ ^ j * v)) k
    rw [H.prim.pow_eq_one] at h3
    rw [pow_zero] at h4
    have h5 := add_right_cancel (h3.symm.trans h4)
    rw [h5]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ, mul_assoc]
  have hinv : ∀ (m : ℕ) v, g (ζ ^ m * v) = g v := fun m v => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, hinv1, ih]
  have hcirc : ∀ w : ℂ, ‖w‖ = ‖u‖ → ‖g w - g u‖ ≤ 52 * (ε ^ 2 / d) :=
    by
    intro w hw
    obtain ⟨m, hm⟩ := exists_root H.two_le H.prim hw (by linarith)
    have hk1 : 2 * π / k ≤ 2 * π * ε := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left H.one_div_le (by positivity)
    rw [← hinv m u]
    have h3 :
      g w - g (ζ ^ m * u) =
        (∑ j ∈ Finset.range k, (e (ζ ^ j * w) - e (ζ ^ j * (ζ ^ m * u)))) / k :=
      by simp only [hg]; rw [Finset.sum_sub_distrib, sub_div]
    rw [h3, norm_div, Complex.norm_natCast, div_le_iff₀ hk0]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ j ∈ Finset.range k, ‖e (ζ ^ j * w) - e (ζ ^ j * (ζ ^ m * u))‖ ≤
          ∑ _j ∈ Finset.range k, 52 * (ε ^ 2 / d) :=
        Finset.sum_le_sum fun j _ =>
          by
          have h5 : ‖ζ ^ j * (ζ ^ m * u)‖ = ‖u‖ := by rw [hrotmem, hrotmem]
          have h6 : ‖ζ ^ j * w - ζ ^ j * (ζ ^ m * u)‖ ≤ 2 * π * ε := by
            rw [← mul_sub, norm_mul, hζj, one_mul]; exact hm.trans hk1
          have h7 :=
            MLC.Near.osc (g := e) (a := ζ ^ j * (ζ ^ m * u)) (ρ := d / 2) (C := 2 * ε) (z :=
              ζ ^ j * w)
              (hed.mono fun w hw => by rw [mem_ball_zero_iff]; linarith [hsub _ h5 w hw])
              (fun w hw => heb w (by rw [mem_ball_zero_iff]; linarith [hsub _ h5 w hw]))
              (by rw [mem_ball_iff_norm]; exact h6.trans_lt (by nlinarith))
          refine h7.trans ?_
          calc
            2 * (2 * ε) / (d / 2) * ‖ζ ^ j * w - ζ ^ j * (ζ ^ m * u)‖ ≤
                2 * (2 * ε) / (d / 2) * (2 * π * ε) :=
              by gcongr
            _ = 16 * π * (ε ^ 2 / d) := by field_simp; ring
            _ ≤ _ := by gcongr; linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hg0 : g 0 = deriv (J 1) 0 ^ k - 1 :=
    by
    simp only [hg, mul_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hkC, he, dslope_same]
    exact ((H.deriv_J le_rfl).sub (hasDerivAt_id 0)).deriv
  have hmax : ‖g 0 - g u‖ ≤ 52 * (ε ^ 2 / d) :=
    by
    rcases eq_or_ne u 0 with h0 | h0
    · rw [h0, sub_self, norm_zero]; positivity
    have hu0 := norm_pos_iff.2 h0
    refine
      norm_le_of_forall_mem_frontier_norm_le (f := fun w => g w - g u) (U :=
        ball (0 : ℂ) ‖u‖) isBounded_ball ?_ ?_ (subset_closure (mem_ball_self hu0))
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hu0.ne']
      exact (hgd.mono (closedBall_subset_ball (by linarith))).sub_const _
    · intro w hw
      rw [frontier_ball _ hu0.ne', mem_sphere_zero_iff_norm] at hw
      exact hcirc w hw
  have hfin : J k u - deriv (J 1) 0 ^ k * u = -(g u * u - E u) - (g 0 - g u) * u := by
    rw [hg0]; simp only [hE]; ring
  rw [hfin]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul]
  have h9 : ‖g 0 - g u‖ * ‖u‖ ≤ 52 * (ε ^ 2 / d) * 1 := by gcongr; linarith
  have h10 : ε ^ 2 / d ≤ ε ^ 2 * L / d := by
    gcongr
    exact le_mul_of_one_le_right (by positivity) hL1
  linarith

end Data

/-- **[Jas26b, Lemma 6.6]** -/
theorem lemma_6_6 {Cξ : ℝ} (hC : 1 ≤ Cξ) :
    ∃ c₆ C₆ : ℝ,
      0 < c₆ ∧
        c₆ < 1 ∧
          0 < C₆ ∧
            ∀ (k : ℕ) (A₀ L : ℝ) (ζ : ℂ) (J : ℕ → ℂ → ℂ),
              Data k A₀ Cξ L ζ J →
                A₀ / k * L ≤ c₆ →
                  ∀ u : ℂ,
                    C₆ * (A₀ / k * L) ≤ 1 - ‖u‖ →
                      (∀ j ≤ k, ‖J j u - ζ ^ j * u‖ ≤ C₆ * (A₀ / k * L)) ∧
                        ‖J k u - deriv (J 1) 0 ^ k * u‖ ≤
                          C₆ * ((A₀ / k) ^ 2 * L * ‖u‖ ^ 2 / (1 - ‖u‖)) :=
  by
  set K := 12 * (250 * Cξ) + 52 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨1 / (2 * (32 + 1000 * Cξ)), 8 * K, by positivity, ?_, by positivity, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  intro k A₀ L ζ J H hc u hu
  have h1 := H.eps_pos; have hL1 := H.one_le_L
  have hεL : 0 < A₀ / k * L := by positivity
  rw [le_div_iff₀ (by positivity)] at hc
  have hs : 60 * Cξ * (A₀ / k * L) ≤ 1 := by nlinarith
  have hu2 : (32 + 1000 * Cξ) * (A₀ / k * L) ≤ 1 - ‖u‖ := le_trans (by gcongr; linarith) hu
  have hle : A₀ / k ≤ A₀ / k * L := le_mul_of_one_le_right h1.le hL1
  refine
    ⟨fun j hj =>
      (H.rot hC hs hj (by nlinarith)).trans
        (mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hεL.le),
      ?_⟩
  have hd0 : 0 < 1 - ‖u‖ := lt_of_lt_of_le (by positivity) hu2
  have hq : 0 < (A₀ / k) ^ 2 * L := by positivity
  rcases le_or_gt (1 / 2) ‖u‖ with h | h
  · refine (H.second hC hs hu2).trans ?_
    have h3 : (1 : ℝ) / 4 ≤ ‖u‖ ^ 2 := by nlinarith
    calc
      K * ((A₀ / k) ^ 2 * L / (1 - ‖u‖)) =
          4 * K * ((A₀ / k) ^ 2 * L * (1 / 4) / (1 - ‖u‖)) :=
        by ring
      _ ≤ 8 * K * ((A₀ / k) ^ 2 * L * ‖u‖ ^ 2 / (1 - ‖u‖)) := by gcongr; linarith
  · set G := fun v => J k v - deriv (J 1) 0 ^ k * v with hG
    have hG0 : G 0 = 0 := by simp [hG, H.zero k le_rfl]
    have hε := H.eps
    have hGd : DifferentiableOn ℂ G (ball 0 (1 / 2)) :=
      ((H.diff k le_rfl).mono (ball_subset_ball (by linarith))).sub (by fun_prop)
    have hGb : MapsTo G (ball 0 (1 / 2)) (closedBall (G 0) (2 * K * ((A₀ / k) ^ 2 * L))) :=
      by
      intro v hv
      rw [mem_ball_zero_iff] at hv
      rw [hG0, mem_closedBall_zero_iff]
      refine (H.second hC hs (by linarith)).trans ?_
      have h4 : (A₀ / k) ^ 2 * L / (1 - ‖v‖) ≤ (A₀ / k) ^ 2 * L / (1 / 2) := by gcongr; linarith
      calc
        K * ((A₀ / k) ^ 2 * L / (1 - ‖v‖)) ≤ K * ((A₀ / k) ^ 2 * L / (1 / 2)) := by gcongr
        _ = _ := by ring
    have hGo : (G · - G 0) =o[𝓝 0] (fun w : ℂ => ‖w - 0‖ ^ 1) :=
      by
      have h5 : HasDerivAt G 0 0 :=
        by
        have :=
          (H.deriv_J le_rfl).fun_sub
            ((hasDerivAt_id' (0 : ℂ)).const_mul (deriv (J 1) 0 ^ k))
        rwa [mul_one, sub_self] at this
      have h6 := (hasDerivAt_iff_isLittleO.1 h5).norm_right
      simpa using h6
    have h7 :=
      dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hGd hGb hGo (z := u)
        (by simpa using h)
    rw [hG0, dist_zero_right, dist_zero_right] at h7
    refine h7.trans ?_
    have h8 : (A₀ / k) ^ 2 * L * ‖u‖ ^ 2 ≤ (A₀ / k) ^ 2 * L * ‖u‖ ^ 2 / (1 - ‖u‖) := by
      rw [le_div_iff₀ hd0];
      exact mul_le_of_le_one_right (by positivity) (by linarith [norm_nonneg u])
    calc
      2 * K * ((A₀ / k) ^ 2 * L) * (‖u‖ / (1 / 2)) ^ (1 + 1) =
          8 * K * ((A₀ / k) ^ 2 * L * ‖u‖ ^ 2) :=
        by ring
      _ ≤ _ := by gcongr

end MLC.Disk
