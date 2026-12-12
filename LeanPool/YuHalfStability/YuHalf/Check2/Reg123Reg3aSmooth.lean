/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Ball
public import LeanPool.YuHalfStability.YuHalf.Check2.Reg123Analytic

/-!
# `YuHalf.Check2.Reg123_Reg3aSmooth`: Soundness of Check 2 Region 3a Smooth (`d_lo ≥ 0.005`)

Proves `reg3ab_smooth_sound_aux` via centered-form MVT enclosure on `(s₀, s_v, d)` where
`p₀ = s₀² ∈ [0, 9/16]` and `p₁ = 1 - s_v² ∈ [255/256, 1]`.
-/

@[expose] public section

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

/-! ## Ball Helpers for Exact Endpoints, Nonnegative Lower Bounds, `absMax`, and `GDerivPt` -/

theorem BExact.lowerBall_eq {a : B} (ha : BExact a) : a.lowerBall = a := by
  cases a with
  | mk M R ok =>
    have hR : R = 0 := ha.2
    subst hR
    simp only [B.lowerBall, Nat.sub_eq, Nat.sub_zero, Nat.zero_sub]

theorem BExact.upperBall_eq {a : B} (ha : BExact a) : a.upperBall = a := by
  cases a with
  | mk M R ok =>
    have hR : R = 0 := ha.2
    subst hR
    rfl

private theorem cO_add_R_le_of_lbOf_nonneg {a : B} (h : 0 ≤ a.lbOf) : B.cO + a.R ≤ a.M := by
  unfold B.lbOf B.mid B.rad at h
  have hpos : (0 : ℝ) < 2 ^ 96 := by positivity
  have hmul := mul_nonneg h hpos.le
  have hdiv : (((a.M : ℝ) - 2 ^ 192) / 2 ^ 96 - (a.R : ℝ) / 2 ^ 96) * 2 ^ 96 =
      (a.M : ℝ) - 2 ^ 192 - (a.R : ℝ) := by field_simp
  have hreal : (2 ^ 192 : ℝ) + (a.R : ℝ) ≤ (a.M : ℝ) := by linarith only [hmul, hdiv]
  rw [← B.cO_eq] at hreal
  exact_mod_cast hreal

private theorem isNonnegRaw_of_lbOf_nonneg {a : B} (h : 0 ≤ a.lbOf) : B.isNonnegRaw a = true := by
  have hge := cO_add_R_le_of_lbOf_nonneg h
  unfold B.isNonnegRaw
  cases hblt : Nat.blt a.M (Nat.add B.cO a.R)
  · rfl
  · exfalso
    change Nat.blt a.M (B.cO + a.R) = true at hblt
    have hlt := Nat.blt_eq.mp hblt
    omega

theorem B.add_lbOf_nonneg {a b : B} (ha : 0 ≤ a.lbOf) (hb : 0 ≤ b.lbOf) :
    0 ≤ (B.add a b).lbOf := by
  have hga := cO_add_R_le_of_lbOf_nonneg ha
  have hgb := cO_add_R_le_of_lbOf_nonneg hb
  apply B.lbOf_nonneg_of_cO_add_R_le
  unfold B.add B.addR
  dsimp only
  simp only [Nat.add_eq, Nat.sub_eq]
  omega

private theorem bsel_cO_fromNonneg_lbOf_nonneg (c k : Bool) (lo hi : ℕ) :
    0 ≤ (bsel c ⟨B.cO, 0, k⟩ (B.fromNonnegBounds lo hi k)).lbOf := by
  cases c
  · exact B.fromNonnegBounds_lbOf_nonneg lo hi k
  · exact B.lbOf_nonneg_of_cO_add_R_le (Nat.le_refl B.cO)

private theorem bsel_mul_nonneg {c : Bool} (hc : c = true) (x y : B) :
    bsel c x y = x := by subst hc; rfl

private theorem mulNonnegR_eq (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

theorem B.mul_lbOf_nonneg {a b : B} (ha : 0 ≤ a.lbOf) (hb : 0 ≤ b.lbOf) :
    0 ≤ (B.mul a b).lbOf := by
  have hc : band (B.isNonnegRaw a) (B.isNonnegRaw b) = true :=
    band_eq_true_iff.mpr ⟨isNonnegRaw_of_lbOf_nonneg ha, isNonnegRaw_of_lbOf_nonneg hb⟩
  have hm1 : B.mul a b = B.mulNonnegR a b (band a.ok b.ok) :=
    bsel_mul_nonneg hc _ _
  rw [hm1, mulNonnegR_eq]
  exact bsel_cO_fromNonneg_lbOf_nonneg _ _ _ _

private theorem ok_of_add_left {a b : B} (h : (B.add a b).ok = true) : a.ok = true := by
  rw [B.ok_add, band_eq_true_iff] at h; exact h.1

private theorem ok_of_add_right {a b : B} (h : (B.add a b).ok = true) : b.ok = true := by
  rw [B.ok_add, band_eq_true_iff] at h; exact h.2

private theorem ok_of_sub_left {a b : B} (h : (B.sub a b).ok = true) : a.ok = true := by
  rw [B.ok_sub, band_eq_true_iff] at h; exact h.1

private theorem ok_of_sub_right {a b : B} (h : (B.sub a b).ok = true) : b.ok = true := by
  rw [B.ok_sub, band_eq_true_iff] at h; exact h.2

private theorem exists_absMax_bound {a : B} (hok : a.ok = true) :
    ∃ M : ℝ, Bmem a.absMax M ∧ 0 ≤ M ∧ (∀ x, Bmem a x → |x| ≤ M) :=
  let hex : BExact a.absMax := ⟨(B.ok_absMax a).trans hok, rfl⟩
  ⟨a.absMax.mid, hex.bmem_mid,
   (B.absMax_spec (Bin_lbOf a)).2.2.1, fun _ hx => (B.absMax_spec (hx hok)).2.2.2⟩

private theorem halfwidth_bound {lo m hi : B} {q : ℝ}
    (hlo : BExact lo) (hm : BExact m) (hhi : BExact hi)
    (hq : lo.mid ≤ q ∧ q ≤ hi.mid) :
    ∃ hw_val : ℝ,
      Bmem (B.max (B.sub hi m).upperBall (B.sub m lo).upperBall) hw_val ∧
      |q - m.mid| ≤ hw_val := by
  have hok1 : (B.sub hi m).ok = true := by rw [B.ok_sub, hhi.1, hm.1]; rfl
  have hok2 : (B.sub m lo).ok = true := by rw [B.ok_sub, hm.1, hlo.1]; rfl
  have hm1 : Bmem (B.sub hi m) (hi.mid - m.mid) := Bmem_sub hhi.bmem_mid hm.bmem_mid
  have hm2 : Bmem (B.sub m lo) (m.mid - lo.mid) := Bmem_sub hm.bmem_mid hlo.bmem_mid
  have hle1 : hi.mid - m.mid ≤ (B.sub hi m).ubOf := ((Bin_iff_Icc _ _).mp (hm1 hok1)).2
  have hle2 : m.mid - lo.mid ≤ (B.sub m lo).ubOf := ((Bin_iff_Icc _ _).mp (hm2 hok2)).2
  have hub1 : Bmem (B.sub hi m).upperBall (B.sub hi m).ubOf := Bmem_upperBall_ubOf _
  have hub2 : Bmem (B.sub m lo).upperBall (B.sub m lo).ubOf := Bmem_upperBall_ubOf _
  refine ⟨max (B.sub hi m).ubOf (B.sub m lo).ubOf, Bmem_max hub1 hub2, ?_⟩
  rw [abs_le]
  have hmax1 := le_max_left (B.sub hi m).ubOf (B.sub m lo).ubOf
  have hmax2 := le_max_right (B.sub hi m).ubOf (B.sub m lo).ubOf
  exact ⟨by linarith only [hq.1, hle2, hmax2], by linarith only [hq.2, hle1, hmax1]⟩

theorem lt_one_of_GDerivPt_ok {pB : B} {p : ℝ} (hp : Bmem pB p)
    (hok : (GDerivPt pB).ok = true) : p < 1 := by
  unfold GDerivPt at hok
  by_cases heq : B.exactEq pB B.zero = true
  · have hp0 : p = 0 := B.exactEq_sound heq hp Bmem_zero
    linarith only [hp0]
  · rw [ite_eq_right heq] at hok
    by_cases hle : B.le pB (B.ofRat 1 16) = true
    · have hp16 : p ≤ 1 / 16 := B.le_sound hle hp (by simpa using Bmem_ofRat 1 16)
      linarith only [hp16]
    · rw [ite_eq_right hle] at hok
      unfold GJet GTaylor2 Jet2.mul Jet2.scale Jet2.addConst Jet2.add Jet2.sqrt Jet2.var at hok
      dsimp only at hok
      have h1 := (B.ok_mul (ok_of_add_left hok)).1
      have h2 := ok_of_add_right (ok_of_add_right (B.ok_mul h1).2)
      obtain ⟨hsub_ok, hsqrtV⟩ := B.ok_sqrt h2
      have hpos : 0 < 1 - p := pos_of_sqrtV hsqrtV ((Bmem_sub Bmem_one hp) hsub_ok)
      linarith only [hpos]

theorem lt_one_of_GDerivSafe_ok {pLoB pHiB : B} {pHi : ℝ} (hhi : Bmem pHiB pHi)
    (hok : (GDerivSafe pLoB pHiB).ok = true) : pHi < 1 := by
  unfold GDerivSafe at hok
  rw [B.ok_hull, band_eq_true_iff] at hok
  exact lt_one_of_GDerivPt_ok hhi hok.1

/-! ## Smooth Centered Objective `P3_smooth` and Coordinate Partial Derivatives -/

noncomputable def P3_smooth (al mu lam s0 sv d : ℝ) : ℝ :=
  D_twoPt (s0 ^ 2) (1 - sv ^ 2) d *
    (Spair_twoPt al (s0 ^ 2) (1 - sv ^ 2) + lam * D_twoPt (s0 ^ 2) (1 - sv ^ 2) d) -
  mu * (s_real d) ^ 2 * (sh_twoPt (s0 ^ 2) (1 - sv ^ 2)) ^ 2

private theorem s_real_continuous : Continuous s_real := by
  unfold s_real b_kern
  exact continuous_const.mul ((Real.continuous_sqrt.add
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_id))).sub continuous_const)

private theorem s_real_hasDerivAt {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    HasDerivAt s_real (1 / Real.sqrt d - 1 / Real.sqrt (1 - d)) d := by
  unfold s_real b_kern
  have h1md : 0 < 1 - d := by linarith only [hd1]
  have hd_sq1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt d)) d := Real.hasDerivAt_sqrt hd0.ne'
  have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) d :=
    ((hasDerivAt_id d).const_sub 1).congr_deriv (by ring)
  have hd_sq2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x))
      (-(1 / (2 * Real.sqrt (1 - d)))) d :=
    (HasDerivAt.comp (h := fun x : ℝ => 1 - x) d (Real.hasDerivAt_sqrt h1md.ne')
      hd_sub).congr_deriv (by ring)
  have htot := (((hd_sq1.add hd_sq2).sub (hasDerivAt_const d (1 : ℝ))).const_mul 2)
  exact htot.congr_deriv (by ring)

private theorem G_kern_sq_hasDerivAt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun u : ℝ => G_kern (u ^ 2)) ((2 * x) * G_deriv1 (x ^ 2)) x := by
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx2_lt1 : x ^ 2 < 1 := by nlinarith only [hx0, hx1]
  have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x :=
    (hasDerivAt_pow 2 x).congr_deriv (by ring)
  have hc := HasDerivAt.comp (h := fun u : ℝ => u ^ 2) x (G_kern_hasDerivAt hx2_pos hx2_lt1) hp2
  exact hc.congr_deriv (by rw [← G_deriv1_eq_deriv hx2_pos]; ring)

private theorem G_kern_one_sub_sq_hasDerivAt {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt (fun v : ℝ => G_kern (1 - v ^ 2))
      (4 * (1 - y / Real.sqrt (1 - y ^ 2)) - (2 * y) * G_deriv1 (y ^ 2)) y := by
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy0
  have h1my2_pos : 0 < 1 - y ^ 2 := by nlinarith only [hy0, hy1]
  have hp2 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * y) y :=
    (hasDerivAt_pow 2 y).congr_deriv (by ring)
  have h1mp2 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-(2 * y)) y :=
    ((hasDerivAt_pow 2 y).const_sub 1).congr_deriv (by ring)
  have hsq_v : HasDerivAt (fun v : ℝ => Real.sqrt (v ^ 2)) 1 y := by
    have hc := HasDerivAt.comp (h := fun v : ℝ => v ^ 2) y (Real.hasDerivAt_sqrt hy2_pos.ne') hp2
    refine hc.congr_deriv ?_
    rw [Real.sqrt_sq hy0.le]
    have hy_ne := hy0.ne'
    field_simp [hy_ne]
  have hsq_1mv : HasDerivAt (fun v : ℝ => Real.sqrt (1 - v ^ 2))
      (-(y / Real.sqrt (1 - y ^ 2))) y := by
    have hc := HasDerivAt.comp (h := fun v : ℝ => 1 - v ^ 2) y
      (Real.hasDerivAt_sqrt h1my2_pos.ne') h1mp2
    refine hc.congr_deriv ?_
    have hs_ne := (Real.sqrt_pos.mpr h1my2_pos).ne'
    field_simp [hs_ne]
  have hb_der : HasDerivAt (fun v : ℝ => 2 * b_kern (v ^ 2))
      (4 * (1 - y / Real.sqrt (1 - y ^ 2))) y := by
    unfold b_kern
    exact ((((hsq_v.fun_add hsq_1mv).fun_sub (hasDerivAt_const y (1 : ℝ))).const_mul 2).const_mul
      2).congr_deriv
      (by ring)
  have hg_der := G_kern_sq_hasDerivAt hy0 hy1
  have hsub := hb_der.fun_sub hg_der
  have hfun_eq : (fun v : ℝ => 2 * b_kern (v ^ 2) - G_kern (v ^ 2)) =
      (fun v : ℝ => G_kern (1 - v ^ 2)) := by
    ext v; exact (G_kern_one_sub (v ^ 2)).symm
  rwa [hfun_eq] at hsub

/-- Coordinate 1 MVT bound along `s0 ∈ [s0a, s0b]` at fixed `(sv, d)`. -/
private theorem P3_mvt_s0 {al mu lam s0a s0b sv d a b M0 : ℝ}
    (hs0a : 0 ≤ s0a) (hab_lt : s0b ^ 2 < 1 - sv ^ 2) (_hsv1 : 0 ≤ sv)
    (hd0 : 0 < d) (hd1 : d < 1) (hM0 : 0 ≤ M0)
    (ha : s0a ≤ a ∧ a ≤ s0b) (hb : s0a ≤ b ∧ b ≤ s0b)
    (hder_bound : ∀ x ∈ Set.Ioo s0a s0b,
      |((Spair_twoPt al (x ^ 2) (1 - sv ^ 2) + 2 * lam * D_twoPt (x ^ 2) (1 - sv ^ 2) d) *
          (x * (((1 - d) * G_deriv1 (x ^ 2 + d * (1 - sv ^ 2 - x ^ 2)) +
                 d * G_deriv1 (1 - sv ^ 2 - d * (1 - sv ^ 2 - x ^ 2))) - G_deriv1 (x ^ 2))) +
        D_twoPt (x ^ 2) (1 - sv ^ 2) d * ((1 - al) * ((2 * x) * G_deriv1 (x ^ 2)))) -
       (2 * mu * ((s_real d) ^ 2 * sh_twoPt (x ^ 2) (1 - sv ^ 2))) *
          ((-2 * x) * (1 - G_deriv1 (x ^ 2) / (4 * cL_real)))| ≤ M0) :
    |P3_smooth al mu lam b sv d - P3_smooth al mu lam a sv d| ≤ M0 * |b - a| := by
  set p1 := 1 - sv ^ 2
  have hp1_le1 : p1 ≤ 1 := by dsimp [p1]; nlinarith only [sq_nonneg sv]
  have hcont_sq : ContinuousOn (fun x : ℝ => x ^ 2) (Set.Icc s0a s0b) := continuousOn_pow 2
  have hcont_G0 : ContinuousOn (fun x : ℝ => G_kern (x ^ 2)) (Set.Icc s0a s0b) :=
    G_kern_continuousOn.comp hcont_sq fun x hx =>
      ⟨sq_nonneg x, by
        have hx_nn : 0 ≤ x := hs0a.trans hx.1
        have hx2 : x ^ 2 ≤ s0b ^ 2 := pow_le_pow_left₀ hx_nn hx.2 2
        linarith only [hx2, hab_lt, hp1_le1]⟩
  have hcont_q0_in : ContinuousOn (fun x : ℝ => x ^ 2 + d * (p1 - x ^ 2)) (Set.Icc s0a s0b) :=
    hcont_sq.add (continuousOn_const.mul (continuousOn_const.sub hcont_sq))
  have hcont_Gq0 : ContinuousOn (fun x : ℝ => G_kern (x ^ 2 + d * (p1 - x ^ 2))) (Set.Icc s0a s0b)
    :=
    G_kern_continuousOn.comp hcont_q0_in fun x hx => by
      have hx_nn : 0 ≤ x := hs0a.trans hx.1
      have hx2 : x ^ 2 ≤ s0b ^ 2 := pow_le_pow_left₀ hx_nn hx.2 2
      have hx2_p1 : x ^ 2 ≤ p1 := hx2.trans hab_lt.le
      exact ⟨by nlinarith only [sq_nonneg x, hd0, hx2_p1],
             by nlinarith only [hx2_p1, hp1_le1, hd0, hd1]⟩
  have hcont_q1_in : ContinuousOn (fun x : ℝ => p1 - d * (p1 - x ^ 2)) (Set.Icc s0a s0b) :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub hcont_sq))
  have hcont_Gq1 : ContinuousOn (fun x : ℝ => G_kern (p1 - d * (p1 - x ^ 2))) (Set.Icc s0a s0b) :=
    G_kern_continuousOn.comp hcont_q1_in fun x hx => by
      have hx_nn : 0 ≤ x := hs0a.trans hx.1
      have hx2 : x ^ 2 ≤ s0b ^ 2 := pow_le_pow_left₀ hx_nn hx.2 2
      have hx2_p1 : x ^ 2 ≤ p1 := hx2.trans hab_lt.le
      exact ⟨by nlinarith only [sq_nonneg x, hd1, hx2_p1],
             by nlinarith only [hx2_p1, hp1_le1, hd0]⟩
  have hcont_D : ContinuousOn (fun x : ℝ => D_twoPt (x ^ 2) p1 d) (Set.Icc s0a s0b) := by
    unfold D_twoPt
    exact (((hcont_Gq0.add hcont_Gq1).sub hcont_G0).sub continuousOn_const).div_const 2
  have hcont_Sp : ContinuousOn (fun x : ℝ => Spair_twoPt al (x ^ 2) p1) (Set.Icc s0a s0b) := by
    unfold Spair_twoPt
    exact continuousOn_const.add (continuousOn_const.mul hcont_G0)
  have hcont_sh : ContinuousOn (fun x : ℝ => sh_twoPt (x ^ 2) p1) (Set.Icc s0a s0b) := by
    unfold sh_twoPt fSh_real
    exact continuousOn_const.sub (hcont_sq.sub (hcont_G0.div_const (4 * cL_real)))
  have hcont_P : ContinuousOn (fun x : ℝ => P3_smooth al mu lam x sv d) (Set.Icc s0a s0b) := by
    unfold P3_smooth
    exact (hcont_D.mul (hcont_Sp.add (continuousOn_const.mul hcont_D))).sub
      (continuousOn_const.mul (hcont_sh.pow 2))
  refine mvt_abs_sub_le (f := fun x : ℝ => P3_smooth al mu lam x sv d)
      (f' := fun x : ℝ =>
        ((Spair_twoPt al (x ^ 2) p1 + 2 * lam * D_twoPt (x ^ 2) p1 d) *
            (x * (((1 - d) * G_deriv1 (x ^ 2 + d * (p1 - x ^ 2)) +
                   d * G_deriv1 (p1 - d * (p1 - x ^ 2))) - G_deriv1 (x ^ 2))) +
          D_twoPt (x ^ 2) p1 d * ((1 - al) * ((2 * x) * G_deriv1 (x ^ 2)))) -
         (2 * mu * ((s_real d) ^ 2 * sh_twoPt (x ^ 2) p1)) *
            ((-2 * x) * (1 - G_deriv1 (x ^ 2) / (4 * cL_real))))
      hM0 ha hb hcont_P fun x hx => ⟨?_, hder_bound x hx⟩
  have hx_pos : 0 < x := lt_of_le_of_lt hs0a hx.1
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hx2_lt_p1 : x ^ 2 < p1 :=
    (pow_lt_pow_left₀ hx.2 (hs0a.trans hx.1.le) two_ne_zero).trans hab_lt
  have hx_lt1 : x < 1 := by nlinarith only [hx_pos, hx2_lt_p1, hp1_le1]
  have hq0_pos : 0 < x ^ 2 + d * (p1 - x ^ 2) := by nlinarith only [hx2_pos, hd0, hx2_lt_p1]
  have hq0_lt1 : x ^ 2 + d * (p1 - x ^ 2) < 1 := by nlinarith only [hx2_lt_p1, hp1_le1, hd0, hd1]
  have hq1_pos : 0 < p1 - d * (p1 - x ^ 2) := by nlinarith only [hx2_pos, hd1, hx2_lt_p1]
  have hq1_lt1 : p1 - d * (p1 - x ^ 2) < 1 := by nlinarith only [hx2_lt_p1, hp1_le1, hd0]
  have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x :=
    (hasDerivAt_pow 2 x).congr_deriv (by ring)
  have hd_g0 := G_kern_sq_hasDerivAt hx_pos hx_lt1
  have hd_q0_in : HasDerivAt (fun u : ℝ => u ^ 2 + d * (p1 - u ^ 2)) ((1 - d) * (2 * x)) x :=
    (hp2.fun_add ((hp2.const_sub p1).const_mul d)).congr_deriv (by ring)
  have hd_q0 : HasDerivAt (fun u : ℝ => G_kern (u ^ 2 + d * (p1 - u ^ 2)))
      ((1 - d) * (2 * x) * G_deriv1 (x ^ 2 + d * (p1 - x ^ 2))) x :=
    (HasDerivAt.comp (h := fun u : ℝ => u ^ 2 + d * (p1 - u ^ 2)) x
      (G_kern_hasDerivAt hq0_pos hq0_lt1) hd_q0_in).congr_deriv
      (by rw [← G_deriv1_eq_deriv hq0_pos]; ring)
  have hd_q1_in : HasDerivAt (fun u : ℝ => p1 - d * (p1 - u ^ 2)) (d * (2 * x)) x :=
    ((hp2.const_sub p1).const_mul d |>.const_sub p1).congr_deriv (by ring)
  have hd_q1 : HasDerivAt (fun u : ℝ => G_kern (p1 - d * (p1 - u ^ 2)))
      (d * (2 * x) * G_deriv1 (p1 - d * (p1 - x ^ 2))) x :=
    (HasDerivAt.comp (h := fun u : ℝ => p1 - d * (p1 - u ^ 2)) x
      (G_kern_hasDerivAt hq1_pos hq1_lt1) hd_q1_in).congr_deriv
      (by rw [← G_deriv1_eq_deriv hq1_pos]; ring)
  have hd_D : HasDerivAt (fun u : ℝ => D_twoPt (u ^ 2) p1 d)
      (x * (((1 - d) * G_deriv1 (x ^ 2 + d * (p1 - x ^ 2)) +
             d * G_deriv1 (p1 - d * (p1 - x ^ 2))) - G_deriv1 (x ^ 2))) x := by
    unfold D_twoPt
    exact ((((hd_q0.fun_add hd_q1).fun_sub hd_g0).fun_sub (hasDerivAt_const x (G_kern
      p1))).div_const 2).congr_deriv
      (by ring)
  have hd_Sp : HasDerivAt (fun u : ℝ => Spair_twoPt al (u ^ 2) p1)
      ((1 - al) * ((2 * x) * G_deriv1 (x ^ 2))) x := by
    unfold Spair_twoPt
    exact ((hasDerivAt_const x (al * G_kern p1)).fun_add (hd_g0.const_mul (1 - al))).congr_deriv
      (by ring)
  have hd_sh : HasDerivAt (fun u : ℝ => sh_twoPt (u ^ 2) p1)
      ((-2 * x) * (1 - G_deriv1 (x ^ 2) / (4 * cL_real))) x := by
    unfold sh_twoPt fSh_real
    exact ((hasDerivAt_const x (p1 - G_kern p1 / (4 * cL_real))).fun_sub
      (hp2.fun_sub (hd_g0.div_const (4 * cL_real)))).congr_deriv (by ring)
  have hd_sh2 : HasDerivAt (fun u : ℝ => (sh_twoPt (u ^ 2) p1) ^ 2)
      (2 * sh_twoPt (x ^ 2) p1 * ((-2 * x) * (1 - G_deriv1 (x ^ 2) / (4 * cL_real)))) x :=
    (HasDerivAt.comp (h := fun u : ℝ => sh_twoPt (u ^ 2) p1) x
      (hasDerivAt_pow 2 (sh_twoPt (x ^ 2) p1)) hd_sh).congr_deriv (by ring)
  unfold P3_smooth
  exact ((hd_D.fun_mul (hd_Sp.fun_add (hd_D.const_mul lam))).fun_sub
    (hd_sh2.const_mul (mu * (s_real d) ^ 2))).congr_deriv (by ring)

/-- Coordinate 2 MVT bound along `sv ∈ [sva, svb]` at fixed `(s0, d)`. -/
private theorem P3_mvt_sv {al mu lam s0 sva svb d a b Mv : ℝ}
    (_hs0 : 0 ≤ s0) (hsva : 0 ≤ sva) (hsvb1 : svb < 1)
    (hp01_lt : s0 ^ 2 < 1 - svb ^ 2)
    (hd0 : 0 < d) (hd1 : d < 1) (hMv : 0 ≤ Mv)
    (ha : sva ≤ a ∧ a ≤ svb) (hb : sva ≤ b ∧ b ≤ svb)
    (hder_bound : ∀ y ∈ Set.Ioo sva svb,
      let dg1 := 4 * (1 - y / Real.sqrt (1 - y ^ 2)) - (2 * y) * G_deriv1 (y ^ 2)
      |((Spair_twoPt al (s0 ^ 2) (1 - y ^ 2) + 2 * lam * D_twoPt (s0 ^ 2) (1 - y ^ 2) d) *
          ((-y) * (d * G_deriv1 (s0 ^ 2 + d * (1 - y ^ 2 - s0 ^ 2)) +
                   (1 - d) * G_deriv1 (1 - y ^ 2 - d * (1 - y ^ 2 - s0 ^ 2))) - dg1 / 2) +
        D_twoPt (s0 ^ 2) (1 - y ^ 2) d * (al * dg1)) -
       (2 * mu * ((s_real d) ^ 2 * sh_twoPt (s0 ^ 2) (1 - y ^ 2))) *
          ((-2 * y) - dg1 / (4 * cL_real))| ≤ Mv) :
    |P3_smooth al mu lam s0 b d - P3_smooth al mu lam s0 a d| ≤ Mv * |b - a| := by
  set p0 := s0 ^ 2
  have hp0_nn : 0 ≤ p0 := sq_nonneg s0
  have hcont_sq : ContinuousOn (fun y : ℝ => y ^ 2) (Set.Icc sva svb) := continuousOn_pow 2
  have hcont_1msq : ContinuousOn (fun y : ℝ => 1 - y ^ 2) (Set.Icc sva svb) :=
    continuousOn_const.sub hcont_sq
  have hcont_G1 : ContinuousOn (fun y : ℝ => G_kern (1 - y ^ 2)) (Set.Icc sva svb) :=
    G_kern_continuousOn.comp hcont_1msq fun y hy => by
      have hy_nn : 0 ≤ y := hsva.trans hy.1
      have hy2 : y ^ 2 ≤ svb ^ 2 := pow_le_pow_left₀ hy_nn hy.2 2
      exact ⟨by linarith only [hp0_nn, hp01_lt, hy2], by nlinarith only [sq_nonneg y]⟩
  have hcont_q0_in : ContinuousOn (fun y : ℝ => p0 + d * (1 - y ^ 2 - p0)) (Set.Icc sva svb) :=
    continuousOn_const.add (continuousOn_const.mul (hcont_1msq.sub continuousOn_const))
  have hcont_Gq0 : ContinuousOn (fun y : ℝ => G_kern (p0 + d * (1 - y ^ 2 - p0))) (Set.Icc sva svb)
    :=
    G_kern_continuousOn.comp hcont_q0_in fun y hy => by
      have hy_nn : 0 ≤ y := hsva.trans hy.1
      have hy2 : y ^ 2 ≤ svb ^ 2 := pow_le_pow_left₀ hy_nn hy.2 2
      have hp0_le : p0 ≤ 1 - y ^ 2 := by linarith only [hp01_lt, hy2]
      exact ⟨by nlinarith only [hp0_nn, hd0, hp0_le],
             by nlinarith only [hp0_le, sq_nonneg y, hd0, hd1]⟩
  have hcont_q1_in : ContinuousOn (fun y : ℝ => 1 - y ^ 2 - d * (1 - y ^ 2 - p0)) (Set.Icc sva svb)
    :=
    hcont_1msq.sub (continuousOn_const.mul (hcont_1msq.sub continuousOn_const))
  have hcont_Gq1 : ContinuousOn (fun y : ℝ => G_kern (1 - y ^ 2 - d * (1 - y ^ 2 - p0))) (Set.Icc
    sva svb) :=
    G_kern_continuousOn.comp hcont_q1_in fun y hy => by
      have hy_nn : 0 ≤ y := hsva.trans hy.1
      have hy2 : y ^ 2 ≤ svb ^ 2 := pow_le_pow_left₀ hy_nn hy.2 2
      have hp0_le : p0 ≤ 1 - y ^ 2 := by linarith only [hp0_nn, hp01_lt, hy2]
      exact ⟨by nlinarith only [hp0_nn, hd1, hp0_le],
             by nlinarith only [hp0_le, sq_nonneg y, hd0]⟩
  have hcont_D : ContinuousOn (fun y : ℝ => D_twoPt p0 (1 - y ^ 2) d) (Set.Icc sva svb) := by
    unfold D_twoPt
    exact (((hcont_Gq0.add hcont_Gq1).sub continuousOn_const).sub hcont_G1).div_const 2
  have hcont_Sp : ContinuousOn (fun y : ℝ => Spair_twoPt al p0 (1 - y ^ 2)) (Set.Icc sva svb) := by
    unfold Spair_twoPt
    exact (continuousOn_const.mul hcont_G1).add continuousOn_const
  have hcont_sh : ContinuousOn (fun y : ℝ => sh_twoPt p0 (1 - y ^ 2)) (Set.Icc sva svb) := by
    unfold sh_twoPt fSh_real
    exact (hcont_1msq.sub (hcont_G1.div_const (4 * cL_real))).sub continuousOn_const
  have hcont_P : ContinuousOn (fun y : ℝ => P3_smooth al mu lam s0 y d) (Set.Icc sva svb) := by
    unfold P3_smooth
    exact (hcont_D.mul (hcont_Sp.add (continuousOn_const.mul hcont_D))).sub
      (continuousOn_const.mul (hcont_sh.pow 2))
  refine mvt_abs_sub_le (f := fun y : ℝ => P3_smooth al mu lam s0 y d)
      (f' := fun y : ℝ =>
        let dg1 := 4 * (1 - y / Real.sqrt (1 - y ^ 2)) - (2 * y) * G_deriv1 (y ^ 2)
        ((Spair_twoPt al p0 (1 - y ^ 2) + 2 * lam * D_twoPt p0 (1 - y ^ 2) d) *
            ((-y) * (d * G_deriv1 (p0 + d * (1 - y ^ 2 - p0)) +
                     (1 - d) * G_deriv1 (1 - y ^ 2 - d * (1 - y ^ 2 - p0))) - dg1 / 2) +
          D_twoPt p0 (1 - y ^ 2) d * (al * dg1)) -
         (2 * mu * ((s_real d) ^ 2 * sh_twoPt p0 (1 - y ^ 2))) *
            ((-2 * y) - dg1 / (4 * cL_real)))
      hMv ha hb hcont_P fun y hy => ⟨?_, hder_bound y hy⟩
  have hy_pos : 0 < y := lt_of_le_of_lt hsva hy.1
  have hy_lt1 : y < 1 := lt_of_lt_of_le hy.2 hsvb1.le
  have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy_pos
  have hy2_lt : y ^ 2 < svb ^ 2 := pow_lt_pow_left₀ hy.2 (hsva.trans hy.1.le) two_ne_zero
  have hp0_lt_1my2 : p0 < 1 - y ^ 2 := by linarith only [hp01_lt, hy2_lt]
  have h1my2_lt1 : 1 - y ^ 2 < 1 := by linarith only [hy2_pos]
  have hq0_pos : 0 < p0 + d * (1 - y ^ 2 - p0) := by nlinarith only [hp0_nn, hd0, hp0_lt_1my2]
  have hq0_lt1 : p0 + d * (1 - y ^ 2 - p0) < 1 := by nlinarith only [hp0_lt_1my2, h1my2_lt1, hd0,
    hd1]
  have hq1_pos : 0 < 1 - y ^ 2 - d * (1 - y ^ 2 - p0) := by nlinarith only [hp0_nn, hd1,
    hp0_lt_1my2]
  have hq1_lt1 : 1 - y ^ 2 - d * (1 - y ^ 2 - p0) < 1 := by nlinarith only [hp0_lt_1my2, h1my2_lt1,
    hd0]
  set dg1 := 4 * (1 - y / Real.sqrt (1 - y ^ 2)) - (2 * y) * G_deriv1 (y ^ 2)
  have h1mp2 : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-2 * y) y :=
    ((hasDerivAt_pow 2 y).const_sub 1).congr_deriv (by ring)
  have hd_g1 : HasDerivAt (fun v : ℝ => G_kern (1 - v ^ 2)) dg1 y :=
    G_kern_one_sub_sq_hasDerivAt hy_pos hy_lt1
  have hd_q0_in : HasDerivAt (fun v : ℝ => p0 + d * (1 - v ^ 2 - p0)) (-d * (2 * y)) y :=
    (((h1mp2.sub_const p0).const_mul d).const_add p0).congr_deriv (by ring)
  have hd_q0 : HasDerivAt (fun v : ℝ => G_kern (p0 + d * (1 - v ^ 2 - p0)))
      ((-d * (2 * y)) * G_deriv1 (p0 + d * (1 - y ^ 2 - p0))) y :=
    (HasDerivAt.comp (h := fun v : ℝ => p0 + d * (1 - v ^ 2 - p0)) y
      (G_kern_hasDerivAt hq0_pos hq0_lt1) hd_q0_in).congr_deriv
      (by rw [← G_deriv1_eq_deriv hq0_pos]; ring)
  have hd_q1_in : HasDerivAt (fun v : ℝ => 1 - v ^ 2 - d * (1 - v ^ 2 - p0))
      (-(1 - d) * (2 * y)) y :=
    (h1mp2.fun_sub ((h1mp2.sub_const p0).const_mul d)).congr_deriv (by ring)
  have hd_q1 : HasDerivAt (fun v : ℝ => G_kern (1 - v ^ 2 - d * (1 - v ^ 2 - p0)))
      ((-(1 - d) * (2 * y)) * G_deriv1 (1 - y ^ 2 - d * (1 - y ^ 2 - p0))) y :=
    (HasDerivAt.comp (h := fun v : ℝ => 1 - v ^ 2 - d * (1 - v ^ 2 - p0)) y
      (G_kern_hasDerivAt hq1_pos hq1_lt1) hd_q1_in).congr_deriv
      (by rw [← G_deriv1_eq_deriv hq1_pos]; ring)
  have hd_D : HasDerivAt (fun v : ℝ => D_twoPt p0 (1 - v ^ 2) d)
      ((-y) * (d * G_deriv1 (p0 + d * (1 - y ^ 2 - p0)) +
               (1 - d) * G_deriv1 (1 - y ^ 2 - d * (1 - y ^ 2 - p0))) - dg1 / 2) y := by
    unfold D_twoPt
    exact ((((hd_q0.fun_add hd_q1).fun_sub (hasDerivAt_const y (G_kern p0))).fun_sub
      hd_g1).div_const 2).congr_deriv
      (by ring)
  have hd_Sp : HasDerivAt (fun v : ℝ => Spair_twoPt al p0 (1 - v ^ 2)) (al * dg1) y := by
    unfold Spair_twoPt
    exact ((hd_g1.const_mul al).fun_add (hasDerivAt_const y ((1 - al) * G_kern p0))).congr_deriv
      (by ring)
  have hd_sh : HasDerivAt (fun v : ℝ => sh_twoPt p0 (1 - v ^ 2))
      ((-2 * y) - dg1 / (4 * cL_real)) y := by
    unfold sh_twoPt fSh_real
    exact ((h1mp2.fun_sub (hd_g1.div_const (4 * cL_real))).fun_sub
      (hasDerivAt_const y (p0 - G_kern p0 / (4 * cL_real)))).congr_deriv (by ring)
  have hd_sh2 : HasDerivAt (fun v : ℝ => (sh_twoPt p0 (1 - v ^ 2)) ^ 2)
      (2 * sh_twoPt p0 (1 - y ^ 2) * ((-2 * y) - dg1 / (4 * cL_real))) y :=
    (HasDerivAt.comp (h := fun v : ℝ => sh_twoPt p0 (1 - v ^ 2)) y
      (hasDerivAt_pow 2 (sh_twoPt p0 (1 - y ^ 2))) hd_sh).congr_deriv (by ring)
  unfold P3_smooth
  exact ((hd_D.fun_mul (hd_Sp.fun_add (hd_D.const_mul lam))).fun_sub
    (hd_sh2.const_mul (mu * (s_real d) ^ 2))).congr_deriv (by ring)

/-- Coordinate 3 MVT bound along `d ∈ [da, db]` at fixed `(s0, sv)`. -/
private theorem P3_mvt_d {al mu lam s0 sv da db a b Md : ℝ}
    (_hs0 : 0 ≤ s0) (_hsv : 0 ≤ sv) (hp01_lt : s0 ^ 2 < 1 - sv ^ 2)
    (hda0 : 0 < da) (hdb1 : db < 1)
    (hq0_lo : ∀ w ∈ Set.Ioo da db, 0 < s0 ^ 2 + w * (1 - sv ^ 2 - s0 ^ 2))
    (hq1_hi : ∀ w ∈ Set.Ioo da db, 1 - sv ^ 2 - w * (1 - sv ^ 2 - s0 ^ 2) < 1)
    (hMd : 0 ≤ Md)
    (ha : da ≤ a ∧ a ≤ db) (hb : da ≤ b ∧ b ≤ db)
    (hder_bound : ∀ w ∈ Set.Ioo da db,
      |((Spair_twoPt al (s0 ^ 2) (1 - sv ^ 2) + 2 * lam * D_twoPt (s0 ^ 2) (1 - sv ^ 2) w) *
          (((1 - sv ^ 2 - s0 ^ 2) *
            (G_deriv1 (s0 ^ 2 + w * (1 - sv ^ 2 - s0 ^ 2)) -
             G_deriv1 (1 - sv ^ 2 - w * (1 - sv ^ 2 - s0 ^ 2)))) / 2)) -
       (2 * mu) * ((s_real w * (1 / Real.sqrt w - 1 / Real.sqrt (1 - w))) *
          (sh_twoPt (s0 ^ 2) (1 - sv ^ 2)) ^ 2)| ≤ Md) :
    |P3_smooth al mu lam s0 sv b - P3_smooth al mu lam s0 sv a| ≤ Md * |b - a| := by
  set p0 := s0 ^ 2
  set p1 := 1 - sv ^ 2
  set z := p1 - p0
  have hp0_nn : 0 ≤ p0 := sq_nonneg s0
  have hp1_le1 : p1 ≤ 1 := by dsimp [p1]; nlinarith only [sq_nonneg sv]
  have hz_pos : 0 < z := sub_pos.mpr hp01_lt
  have hcont_Gq0 : ContinuousOn (fun w : ℝ => G_kern (p0 + w * z)) (Set.Icc da db) :=
    G_kern_continuousOn.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun w hw => ⟨by nlinarith only [hp0_nn, hda0, hw.1, hz_pos],
                   by dsimp [z]; nlinarith only [hp1_le1, hz_pos, hw.2, hdb1]⟩
  have hcont_Gq1 : ContinuousOn (fun w : ℝ => G_kern (p1 - w * z)) (Set.Icc da db) :=
    G_kern_continuousOn.comp (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      fun w hw => ⟨by dsimp [z]; nlinarith only [hp0_nn, hz_pos, hw.2, hdb1],
                   by nlinarith only [hp1_le1, hda0, hw.1, hz_pos]⟩
  have hcont_D : ContinuousOn (fun w : ℝ => D_twoPt p0 p1 w) (Set.Icc da db) := by
    unfold D_twoPt
    exact (((hcont_Gq0.add hcont_Gq1).sub continuousOn_const).sub continuousOn_const).div_const 2
  have hcont_P : ContinuousOn (fun w : ℝ => P3_smooth al mu lam s0 sv w) (Set.Icc da db) := by
    unfold P3_smooth
    exact (hcont_D.mul (continuousOn_const.add (continuousOn_const.mul hcont_D))).sub
      ((continuousOn_const.mul (s_real_continuous.continuousOn.pow 2)).mul continuousOn_const)
  refine mvt_abs_sub_le hMd ha hb hcont_P fun w hw => ⟨?_, hder_bound w hw⟩
  have hw0 : 0 < w := lt_of_lt_of_le hda0 hw.1.le
  have hw1 : w < 1 := lt_of_lt_of_le hw.2 hdb1.le
  have hq0_pos : 0 < p0 + w * z := hq0_lo w hw
  have hq0_lt1 : p0 + w * z < 1 := by dsimp [z]; nlinarith only [hp1_le1, hz_pos, hw1]
  have hq1_pos : 0 < p1 - w * z := by dsimp [z]; nlinarith only [hp0_nn, hz_pos, hw1]
  have hq1_lt1 : p1 - w * z < 1 := hq1_hi w hw
  have hd_q0_in : HasDerivAt (fun u : ℝ => p0 + u * z) z w :=
    (((hasDerivAt_id w).mul_const z).const_add p0).congr_deriv (by ring)
  have hd_q0 : HasDerivAt (fun u : ℝ => G_kern (p0 + u * z))
      (z * G_deriv1 (p0 + w * z)) w :=
    (HasDerivAt.comp (h := fun u : ℝ => p0 + u * z) w
      (G_kern_hasDerivAt hq0_pos hq0_lt1) hd_q0_in).congr_deriv
      (by rw [← G_deriv1_eq_deriv hq0_pos]; ring)
  have hd_q1_in : HasDerivAt (fun u : ℝ => p1 - u * z) (-z) w :=
    (((hasDerivAt_id w).mul_const z).const_sub p1).congr_deriv (by ring)
  have hd_q1 : HasDerivAt (fun u : ℝ => G_kern (p1 - u * z))
      ((-z) * G_deriv1 (p1 - w * z)) w :=
    (HasDerivAt.comp (h := fun u : ℝ => p1 - u * z) w
      (G_kern_hasDerivAt hq1_pos hq1_lt1) hd_q1_in).congr_deriv
      (by rw [← G_deriv1_eq_deriv hq1_pos]; ring)
  have hd_D : HasDerivAt (fun u : ℝ => D_twoPt p0 p1 u)
      ((z * (G_deriv1 (p0 + w * z) - G_deriv1 (p1 - w * z))) / 2) w := by
    unfold D_twoPt
    exact ((((hd_q0.fun_add hd_q1).fun_sub (hasDerivAt_const w (G_kern p0))).fun_sub
      (hasDerivAt_const w (G_kern p1))).div_const 2).congr_deriv (by ring)
  have hd_s := s_real_hasDerivAt hw0 hw1
  have hd_s2 : HasDerivAt (fun u : ℝ => (s_real u) ^ 2)
      (2 * s_real w * (1 / Real.sqrt w - 1 / Real.sqrt (1 - w))) w :=
    (HasDerivAt.comp (h := s_real) w (hasDerivAt_pow 2 (s_real w)) hd_s).congr_deriv (by ring)
  unfold P3_smooth
  exact ((hd_D.fun_mul ((hasDerivAt_const w (Spair_twoPt al p0 p1)).fun_add
    (hd_D.const_mul lam))).fun_sub
    ((hd_s2.const_mul mu).mul_const ((sh_twoPt p0 p1) ^ 2))).congr_deriv (by ring)

/-! ## Main Soundness Theorem for Region 3a Smooth -/

private theorem nested_if_eq_true {c1 c2 c3 : Bool} :
    (if c1 then if c2 then c3 else false else false) = true →
    c1 = true ∧ c2 = true ∧ c3 = true := by
  cases c1 <;> cases c2 <;> cases c3 <;> decide

private def smoothBody (al mu lam s0Lo s0Hi svLo svHi daLo dbHi : B) : Bool :=
  let s0m := B.midPt s0Lo s0Hi
  let svm := B.midPt svLo svHi
  let dm := B.midPt daLo dbHi
  let hs0 := B.max (B.sub s0Hi s0m).upperBall (B.sub s0m s0Lo).upperBall
  let hsv := B.max (B.sub svHi svm).upperBall (B.sub svm svLo).upperBall
  let hd := B.max (B.sub dbHi dm).upperBall (B.sub dm daLo).upperBall
  let p0m := B.sq s0m
  let p1m := B.sub B.one (B.sq svm)
  let zm := B.sub p1m p0m
  let g0m := GArb p0m
  let g1m := GArb p1m
  let dmVal := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dm zm)))
    (GArb (B.sub p1m (B.mul dm zm)))) g0m) g1m) B.two
  let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
  let shm := B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))
  let sm := sArb dm
  let pmVal := B.sub (B.mul dmVal (B.add spm (B.mul lam dmVal)))
    (B.mul mu (B.mul (B.sq sm) (B.sq shm)))
  let p0a := (B.sq s0Lo).lowerBall
  let p0b := (B.sq s0Hi).upperBall
  let va := (B.sq svLo).lowerBall
  let vb := (B.sq svHi).upperBall
  let p1a := (B.sub B.one vb).lowerBall
  let p1b := (B.sub B.one va).upperBall
  let zLoPt := B.sub p1a p0b
  let zHiPt := B.sub p1b p0a
  let dLoVal := (B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul daLo zLoPt)))
    (GArb (B.sub p1a (B.mul daLo zLoPt)))) (GArb p0b)) (GArb p1a)) B.two).lowerBall
  let dHiVal := (B.div (B.sub (B.sub (B.add (GArb (B.add p0a (B.mul dbHi zHiPt)))
    (GArb (B.sub p1b (B.mul dbHi zHiPt)))) (GArb p0a)) (GArb p1b)) B.two).upperBall
  if band (B.pos pmVal) (band (B.pos dLoVal) (B.lt p0b p1a)) then
    let s0Iv := B.hull s0Lo s0Hi
    let svIv := B.hull svLo svHi
    let dIv := B.hull daLo dbHi
    let dBigIv := B.hull dLoVal dHiVal
    let pdLo := (B.add (B.mul (B.sub B.one daLo) p0a) (B.mul daLo p1a)).lowerBall
    let pdHi := (B.add (B.mul (B.sub B.one dbHi) p0b) (B.mul dbHi p1b)).upperBall
    let p1dLo := (B.add (B.mul dbHi p0a) (B.mul (B.sub B.one dbHi) p1a)).lowerBall
    let p1dHi := (B.add (B.mul daLo p0b) (B.mul (B.sub B.one daLo) p1b)).upperBall
    if band (B.pos pdLo) (B.lt p1dHi B.one) then
      let gpPd := GDerivSafe pdLo pdHi
      let gpP1d := GDerivSafe p1dLo p1dHi
      let gp0 := GDerivSafe p0a p0b
      let gpv := GDerivSafe va vb
      let dg0Ds0 := B.mul (B.mul B.two s0Iv) gp0
      let dg1Dsv := B.sub (B.mul B.four (B.sub B.one (B.div svIv (B.sqrt (B.sub B.one (B.sq
        svIv))))))
        (B.mul (B.mul B.two svIv) gpv)
      let dDDs0 := B.mul s0Iv (B.sub (B.add (B.mul (B.sub B.one dIv) gpPd) (B.mul dIv gpP1d)) gp0)
      let dDDsv := B.sub (B.mul (B.neg svIv) (B.add (B.mul dIv gpPd) (B.mul (B.sub B.one dIv)
        gpP1d)))
        (B.div dg1Dsv B.two)
      let zIv := B.hull zLoPt zHiPt
      let dDDd := B.div (B.mul zIv (B.sub gpPd gpP1d)) B.two
      let dSpDs0 := B.mul (B.sub B.one al) dg0Ds0
      let dSpDsv := B.mul al dg1Dsv
      let dshDs0 := B.mul (B.mul (B.neg B.two) s0Iv) (B.sub B.one (B.div gp0 fourL))
      let dshDsv := B.sub (B.mul (B.neg B.two) svIv) (B.div dg1Dsv fourL)
      let g0Iv := GValEncl p0a p0b
      let g1Iv := GValEncl p1a p1b
      let spIv := B.add (B.mul al g1Iv) (B.mul (B.sub B.one al) g0Iv)
      let shIv := shEnclNonneg p0a p0b p1a p1b
      let sIv := B.hull (sArb daLo).lowerBall (sArb dbHi).upperBall
      let sPrimeIv := B.sub (B.div B.one (B.sqrt dIv)) (B.div B.one (B.sqrt (B.sub B.one dIv)))
      let dtFac := B.add spIv (B.mul (B.mul B.two lam) dBigIv)
      let twoMuS2Sh := B.mul (B.mul B.two mu) (B.mul (B.sq sIv) shIv)
      let dPDs0 := B.sub (B.add (B.mul dtFac dDDs0) (B.mul dBigIv dSpDs0)) (B.mul twoMuS2Sh dshDs0)
      let dPDsv := B.sub (B.add (B.mul dtFac dDDsv) (B.mul dBigIv dSpDsv)) (B.mul twoMuS2Sh dshDsv)
      let dPDd := B.sub (B.mul dtFac dDDd)
        (B.mul (B.mul B.two mu) (B.mul (B.mul sIv sPrimeIv) (B.sq shIv)))
      let rad := B.add (B.mul dPDs0.absMax hs0) (B.add (B.mul dPDsv.absMax hsv) (B.mul dPDd.absMax
        hd))
      let pLo := B.sub pmVal.lowerBall rad
      B.pos pLo
    else
      false
  else
    false

private theorem checkReg3aSmoothLeaf_eq_body (al mu lam s0a s0b sva svb da db : B) (tag : Nat) :
    checkReg3aSmoothLeaf al mu lam s0a s0b sva svb da db tag =
      smoothBody al mu lam s0a.lowerBall s0b.upperBall sva.lowerBall svb.upperBall
        da.lowerBall db.upperBall := rfl

private structure SmoothUnpack
    (al mu lam s0a s0b sva svb da db s0m svm dm p0a p0b va vb p1a p1b : B) : Type where
  hs0 : B
  hsv : B
  hdB : B
  pmVal : B
  dLoInner : B
  dHiInner : B
  pdLoIn : B
  pdHiIn : B
  p1dLoIn : B
  p1dHiIn : B
  gpPd : B
  gpP1d : B
  gp0 : B
  gpv : B
  s0Iv : B
  svIv : B
  dIv : B
  dBigIv : B
  dg0Ds0 : B
  dg1Dsv : B
  dDDs0 : B
  dDDsv : B
  zIv : B
  dDDd : B
  dSpDs0 : B
  dSpDsv : B
  dshDs0 : B
  dshDsv : B
  spIv : B
  shIv : B
  sIv : B
  sPrimeIv : B
  dtFac : B
  twoMuS2Sh : B
  dPDs0 : B
  dPDsv : B
  dPDd : B
  rad : B
  hLeaf : B.pos (B.sub pmVal.lowerBall rad) = true
  hpmPosB : B.pos pmVal = true
  hdLoPosB : B.pos dLoInner.lowerBall = true
  hp0bLtP1aB : B.lt p0b p1a = true
  hpdLoPosB : B.pos pdLoIn.lowerBall = true
  hp1dHiLt1B : B.lt p1dHiIn.upperBall B.one = true
  hhs0_eq : B.max (B.sub s0b s0m).upperBall (B.sub s0m s0a).upperBall = hs0
  hhsv_eq : B.max (B.sub svb svm).upperBall (B.sub svm sva).upperBall = hsv
  hhd_eq : B.max (B.sub db dm).upperBall (B.sub dm da).upperBall = hdB
  hpmVal_eq :
    B.sub
      (B.mul
        (B.div (B.sub (B.sub (B.add
          (GArb (B.add (B.sq s0m) (B.mul dm (B.sub (B.sub B.one (B.sq svm)) (B.sq s0m)))))
          (GArb (B.sub (B.sub B.one (B.sq svm)) (B.mul dm (B.sub (B.sub B.one (B.sq svm)) (B.sq
            s0m))))))
          (GArb (B.sq s0m))) (GArb (B.sub B.one (B.sq svm)))) B.two)
        (B.add
          (B.add (B.mul al (GArb (B.sub B.one (B.sq svm))))
                 (B.mul (B.sub B.one al) (GArb (B.sq s0m))))
          (B.mul lam
            (B.div (B.sub (B.sub (B.add
              (GArb (B.add (B.sq s0m) (B.mul dm (B.sub (B.sub B.one (B.sq svm)) (B.sq s0m)))))
              (GArb (B.sub (B.sub B.one (B.sq svm)) (B.mul dm (B.sub (B.sub B.one (B.sq svm)) (B.sq
                s0m))))))
              (GArb (B.sq s0m))) (GArb (B.sub B.one (B.sq svm)))) B.two))))
      (B.mul mu (B.mul (B.sq (sArb dm))
        (B.sq (B.sub (B.sub (B.sub B.one (B.sq svm)) (B.div (GArb (B.sub B.one (B.sq svm))) fourL))
                     (B.sub (B.sq s0m) (B.div (GArb (B.sq s0m)) fourL)))))) = pmVal
  hdLoInner_eq :
    B.div (B.sub (B.sub (B.add
      (GArb (B.add p0b (B.mul da (B.sub p1a p0b))))
      (GArb (B.sub p1a (B.mul da (B.sub p1a p0b))))) (GArb p0b)) (GArb p1a)) B.two = dLoInner
  hdHiInner_eq :
    B.div (B.sub (B.sub (B.add
      (GArb (B.add p0a (B.mul db (B.sub p1b p0a))))
      (GArb (B.sub p1b (B.mul db (B.sub p1b p0a))))) (GArb p0a)) (GArb p1b)) B.two = dHiInner
  hpdLoIn_eq : B.add (B.mul (B.sub B.one da) p0a) (B.mul da p1a) = pdLoIn
  hpdHiIn_eq : B.add (B.mul (B.sub B.one db) p0b) (B.mul db p1b) = pdHiIn
  hp1dLoIn_eq : B.add (B.mul db p0a) (B.mul (B.sub B.one db) p1a) = p1dLoIn
  hp1dHiIn_eq : B.add (B.mul da p0b) (B.mul (B.sub B.one da) p1b) = p1dHiIn
  hgpPd_eq : GDerivSafe pdLoIn.lowerBall pdHiIn.upperBall = gpPd
  hgpP1d_eq : GDerivSafe p1dLoIn.lowerBall p1dHiIn.upperBall = gpP1d
  hgp0_eq : GDerivSafe p0a p0b = gp0
  hgpv_eq : GDerivSafe va vb = gpv
  hs0Iv_eq : B.hull s0a s0b = s0Iv
  hsvIv_eq : B.hull sva svb = svIv
  hdIv_eq : B.hull da db = dIv
  hdBig_eq : B.hull dLoInner.lowerBall dHiInner.upperBall = dBigIv
  hdg0_eq : B.mul (B.mul B.two s0Iv) gp0 = dg0Ds0
  hdg1_eq : B.sub (B.mul B.four
    (B.sub B.one (B.div svIv (B.sqrt (B.sub B.one (B.sq svIv))))))
    (B.mul (B.mul B.two svIv) gpv) = dg1Dsv
  hdDDs0_eq : B.mul s0Iv
    (B.sub (B.add (B.mul (B.sub B.one dIv) gpPd) (B.mul dIv gpP1d)) gp0) = dDDs0
  hdDDsv_eq : B.sub
    (B.mul (B.neg svIv) (B.add (B.mul dIv gpPd) (B.mul (B.sub B.one dIv) gpP1d)))
    (B.div dg1Dsv B.two) = dDDsv
  hzIv_eq : B.hull (B.sub p1a p0b) (B.sub p1b p0a) = zIv
  hdDDd_eq : B.div (B.mul zIv (B.sub gpPd gpP1d)) B.two = dDDd
  hdSp0_eq : B.mul (B.sub B.one al) dg0Ds0 = dSpDs0
  hdSpv_eq : B.mul al dg1Dsv = dSpDsv
  hdsh0_eq : B.mul (B.mul (B.neg B.two) s0Iv) (B.sub B.one (B.div gp0 fourL)) = dshDs0
  hdshv_eq : B.sub (B.mul (B.neg B.two) svIv) (B.div dg1Dsv fourL) = dshDsv
  hspIv_eq : B.add (B.mul al (GValEncl p1a p1b))
    (B.mul (B.sub B.one al) (GValEncl p0a p0b)) = spIv
  hshIv_eq : shEnclNonneg p0a p0b p1a p1b = shIv
  hsIv_eq : B.hull (sArb da).lowerBall (sArb db).upperBall = sIv
  hsPr_eq : B.sub (B.div B.one (B.sqrt dIv))
    (B.div B.one (B.sqrt (B.sub B.one dIv))) = sPrimeIv
  hdtFac_eq : B.add spIv (B.mul (B.mul B.two lam) dBigIv) = dtFac
  h2ms_eq : B.mul (B.mul B.two mu) (B.mul (B.sq sIv) shIv) = twoMuS2Sh
  hdPDs0_eq : B.sub (B.add (B.mul dtFac dDDs0) (B.mul dBigIv dSpDs0))
    (B.mul twoMuS2Sh dshDs0) = dPDs0
  hdPDsv_eq : B.sub (B.add (B.mul dtFac dDDsv) (B.mul dBigIv dSpDsv))
    (B.mul twoMuS2Sh dshDsv) = dPDsv
  hdPDd_eq : B.sub (B.mul dtFac dDDd)
    (B.mul (B.mul B.two mu) (B.mul (B.mul sIv sPrimeIv) (B.sq shIv))) = dPDd
  hrad_eq : B.add (B.mul dPDs0.absMax hs0)
    (B.add (B.mul dPDsv.absMax hsv) (B.mul dPDd.absMax hdB)) = rad

private def smoothBody_unpack (al mu lam s0a s0b sva svb da db : B)
    (h : smoothBody al mu lam s0a s0b sva svb da db = true) :
    SmoothUnpack al mu lam s0a s0b sva svb da db
      (B.midPt s0a s0b) (B.midPt sva svb) (B.midPt da db)
      (B.sq s0a).lowerBall (B.sq s0b).upperBall
      (B.sq sva).lowerBall (B.sq svb).upperBall
      (B.sub B.one (B.sq svb).upperBall).lowerBall
      (B.sub B.one (B.sq sva).lowerBall).upperBall :=
  let s0m := B.midPt s0a s0b
  let svm := B.midPt sva svb
  let dm := B.midPt da db
  let hs0 := B.max (B.sub s0b s0m).upperBall (B.sub s0m s0a).upperBall
  let hsv := B.max (B.sub svb svm).upperBall (B.sub svm sva).upperBall
  let hd := B.max (B.sub db dm).upperBall (B.sub dm da).upperBall
  let p0m := B.sq s0m
  let p1m := B.sub B.one (B.sq svm)
  let zm := B.sub p1m p0m
  let g0m := GArb p0m
  let g1m := GArb p1m
  let dmVal := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dm zm)))
    (GArb (B.sub p1m (B.mul dm zm)))) g0m) g1m) B.two
  let spm := B.add (B.mul al g1m) (B.mul (B.sub B.one al) g0m)
  let shm := B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))
  let sm := sArb dm
  let pmVal := B.sub (B.mul dmVal (B.add spm (B.mul lam dmVal)))
    (B.mul mu (B.mul (B.sq sm) (B.sq shm)))
  let p0a := (B.sq s0a).lowerBall
  let p0b := (B.sq s0b).upperBall
  let va := (B.sq sva).lowerBall
  let vb := (B.sq svb).upperBall
  let p1a := (B.sub B.one vb).lowerBall
  let p1b := (B.sub B.one va).upperBall
  let zLoPt := B.sub p1a p0b
  let zHiPt := B.sub p1b p0a
  let dLoInner := B.div (B.sub (B.sub (B.add (GArb (B.add p0b (B.mul da zLoPt)))
    (GArb (B.sub p1a (B.mul da zLoPt)))) (GArb p0b)) (GArb p1a)) B.two
  let dHiInner := B.div (B.sub (B.sub (B.add (GArb (B.add p0a (B.mul db zHiPt)))
    (GArb (B.sub p1b (B.mul db zHiPt)))) (GArb p0a)) (GArb p1b)) B.two
  let dLoVal := dLoInner.lowerBall
  let dHiVal := dHiInner.upperBall
  let s0Iv := B.hull s0a s0b
  let svIv := B.hull sva svb
  let dIv := B.hull da db
  let dBigIv := B.hull dLoVal dHiVal
  let pdLoIn := B.add (B.mul (B.sub B.one da) p0a) (B.mul da p1a)
  let pdHiIn := B.add (B.mul (B.sub B.one db) p0b) (B.mul db p1b)
  let p1dLoIn := B.add (B.mul db p0a) (B.mul (B.sub B.one db) p1a)
  let p1dHiIn := B.add (B.mul da p0b) (B.mul (B.sub B.one da) p1b)
  let pdLo := pdLoIn.lowerBall
  let pdHi := pdHiIn.upperBall
  let p1dLo := p1dLoIn.lowerBall
  let p1dHi := p1dHiIn.upperBall
  let gpPd := GDerivSafe pdLo pdHi
  let gpP1d := GDerivSafe p1dLo p1dHi
  let gp0 := GDerivSafe p0a p0b
  let gpv := GDerivSafe va vb
  let dg0Ds0 := B.mul (B.mul B.two s0Iv) gp0
  let dg1Dsv := B.sub (B.mul B.four (B.sub B.one (B.div svIv (B.sqrt (B.sub B.one (B.sq svIv))))))
    (B.mul (B.mul B.two svIv) gpv)
  let dDDs0 := B.mul s0Iv (B.sub (B.add (B.mul (B.sub B.one dIv) gpPd) (B.mul dIv gpP1d)) gp0)
  let dDDsv := B.sub (B.mul (B.neg svIv) (B.add (B.mul dIv gpPd) (B.mul (B.sub B.one dIv) gpP1d)))
    (B.div dg1Dsv B.two)
  let zIv := B.hull zLoPt zHiPt
  let dDDd := B.div (B.mul zIv (B.sub gpPd gpP1d)) B.two
  let dSpDs0 := B.mul (B.sub B.one al) dg0Ds0
  let dSpDsv := B.mul al dg1Dsv
  let dshDs0 := B.mul (B.mul (B.neg B.two) s0Iv) (B.sub B.one (B.div gp0 fourL))
  let dshDsv := B.sub (B.mul (B.neg B.two) svIv) (B.div dg1Dsv fourL)
  let g0Iv := GValEncl p0a p0b
  let g1Iv := GValEncl p1a p1b
  let spIv := B.add (B.mul al g1Iv) (B.mul (B.sub B.one al) g0Iv)
  let shIv := shEnclNonneg p0a p0b p1a p1b
  let sIv := B.hull (sArb da).lowerBall (sArb db).upperBall
  let sPrimeIv := B.sub (B.div B.one (B.sqrt dIv)) (B.div B.one (B.sqrt (B.sub B.one dIv)))
  let dtFac := B.add spIv (B.mul (B.mul B.two lam) dBigIv)
  let twoMuS2Sh := B.mul (B.mul B.two mu) (B.mul (B.sq sIv) shIv)
  let dPDs0 := B.sub (B.add (B.mul dtFac dDDs0) (B.mul dBigIv dSpDs0)) (B.mul twoMuS2Sh dshDs0)
  let dPDsv := B.sub (B.add (B.mul dtFac dDDsv) (B.mul dBigIv dSpDsv)) (B.mul twoMuS2Sh dshDsv)
  let dPDd := B.sub (B.mul dtFac dDDd)
    (B.mul (B.mul B.two mu) (B.mul (B.mul sIv sPrimeIv) (B.sq shIv)))
  let rad := B.add (B.mul dPDs0.absMax hs0) (B.add (B.mul dPDsv.absMax hsv) (B.mul dPDd.absMax hd))
  let pLo := B.sub pmVal.lowerBall rad
  have h' : (if band (B.pos pmVal) (band (B.pos dLoVal) (B.lt p0b p1a)) then
      if band (B.pos pdLo) (B.lt p1dHi B.one) then B.pos pLo else false
    else false) = true := h
  have hn := nested_if_eq_true h'
  have hc1 := band_eq_true_iff.mp hn.1
  have hc1b := band_eq_true_iff.mp hc1.2
  have hc2 := band_eq_true_iff.mp hn.2.1
  { hs0 := hs0, hsv := hsv, hdB := hd, pmVal := pmVal,
    dLoInner := dLoInner, dHiInner := dHiInner,
    pdLoIn := pdLoIn, pdHiIn := pdHiIn, p1dLoIn := p1dLoIn, p1dHiIn := p1dHiIn,
    gpPd := gpPd, gpP1d := gpP1d, gp0 := gp0, gpv := gpv,
    s0Iv := s0Iv, svIv := svIv, dIv := dIv, dBigIv := dBigIv,
    dg0Ds0 := dg0Ds0, dg1Dsv := dg1Dsv, dDDs0 := dDDs0, dDDsv := dDDsv,
    zIv := zIv, dDDd := dDDd, dSpDs0 := dSpDs0, dSpDsv := dSpDsv,
    dshDs0 := dshDs0, dshDsv := dshDsv, spIv := spIv, shIv := shIv,
    sIv := sIv, sPrimeIv := sPrimeIv, dtFac := dtFac, twoMuS2Sh := twoMuS2Sh,
    dPDs0 := dPDs0, dPDsv := dPDsv, dPDd := dPDd, rad := rad,
    hLeaf := hn.2.2,
    hpmPosB := hc1.1,
    hdLoPosB := hc1b.1,
    hp0bLtP1aB := hc1b.2,
    hpdLoPosB := hc2.1,
    hp1dHiLt1B := hc2.2,
    hhs0_eq := rfl, hhsv_eq := rfl, hhd_eq := rfl, hpmVal_eq := rfl,
    hdLoInner_eq := rfl, hdHiInner_eq := rfl,
    hpdLoIn_eq := rfl, hpdHiIn_eq := rfl, hp1dLoIn_eq := rfl, hp1dHiIn_eq := rfl,
    hgpPd_eq := rfl, hgpP1d_eq := rfl, hgp0_eq := rfl, hgpv_eq := rfl,
    hs0Iv_eq := rfl, hsvIv_eq := rfl, hdIv_eq := rfl, hdBig_eq := rfl,
    hdg0_eq := rfl, hdg1_eq := rfl, hdDDs0_eq := rfl, hdDDsv_eq := rfl,
    hzIv_eq := rfl, hdDDd_eq := rfl, hdSp0_eq := rfl, hdSpv_eq := rfl,
    hdsh0_eq := rfl, hdshv_eq := rfl, hspIv_eq := rfl, hshIv_eq := rfl,
    hsIv_eq := rfl, hsPr_eq := rfl, hdtFac_eq := rfl, h2ms_eq := rfl,
    hdPDs0_eq := rfl, hdPDsv_eq := rfl, hdPDd_eq := rfl, hrad_eq := rfl }

private theorem firstNoisyEndpointEnclosure
    (s0a : B)
    (s0b : B)
    (sva : B)
    (svb : B)
    (da : B)
    (db : B)
    (qs0 : ℝ)
    (qsv : ℝ)
    (hs0a_nn : 0 ≤ s0a.mid)
    (hdb_lt16 : db.mid < 1 / 16)
    (hqs0_lo : s0a.mid ≤ qs0)
    (hqs0_hi : qs0 ≤ s0b.mid)
    (hqsv_lo : sva.mid ≤ qsv)
    (hqsv_hi : qsv ≤ svb.mid)
    (hda_pos : 0 < da.mid)
    (pdLoIn : B)
    (pdHiIn : B)
    (hp0a_le_sq :
      let p0a_val : ℝ := s0a.sq.lbOf;
      p0a_val ≤ s0a.mid ^ 2)
    (hp0b_ge_sq :
      let p0b_val : ℝ := s0b.sq.ubOf;
      s0b.mid ^ 2 ≤ p0b_val)
    (hp0b_lt_p1a :
      let vb : B := svb.sq.upperBall;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      p0b_val < p1a_val)
    (hpdLo_le :
      let vb : B := svb.sq.upperBall;
      let p0a_val : ℝ := s0a.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let pdLo_val : ℝ := pdLoIn.lbOf;
      pdLo_val ≤ (1 - da.mid) * p0a_val + da.mid * p1a_val)
    (hpdHi_ge :
      let p0b_val : ℝ := s0b.sq.ubOf;
      let va_val : ℝ := sva.sq.lbOf;
      let p1b_val : ℝ := 1 - va_val;
      let pdHi_val : ℝ := pdHiIn.ubOf;
      (1 - db.mid) * p0b_val + db.mid * p1b_val ≤ pdHi_val)
    (hbox_p1 :
      let vb : B := svb.sq.upperBall;
      let va_val : ℝ := sva.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1b_val : ℝ := 1 - va_val;
      ∀ (xv : ℝ),
        sva.mid ≤ xv →
          xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val) :
    let vb : B := svb.sq.upperBall;
    let p0a_val : ℝ := s0a.sq.lbOf;
    let p0b_val : ℝ := s0b.sq.ubOf;
    let va_val : ℝ := sva.sq.lbOf;
    let p1a_val : ℝ := (B.one.sub vb).lbOf;
    let p1b_val : ℝ := 1 - va_val;
    let pdLo_val : ℝ := pdLoIn.lbOf;
    let pdHi_val : ℝ := pdHiIn.ubOf;
    ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid →
                  pdLo_val ≤ u0 + ud * (u1 - u0) ∧
                    u0 + ud * (u1 - u0) ≤ pdHi_val := by
  let vb : B := svb.sq.upperBall
  let p0a_val : ℝ := s0a.sq.lbOf
  let p0b_val : ℝ := s0b.sq.ubOf
  let va_val : ℝ := sva.sq.lbOf
  let p1a_val : ℝ := (B.one.sub vb).lbOf
  let p1b_val : ℝ := 1 - va_val
  let pdLo_val : ℝ := pdLoIn.lbOf
  let pdHi_val : ℝ := pdHiIn.ubOf
  change p0a_val ≤ s0a.mid ^ 2 at hp0a_le_sq
  change s0b.mid ^ 2 ≤ p0b_val at hp0b_ge_sq
  change p0b_val < p1a_val at hp0b_lt_p1a
  change pdLo_val ≤ (1 - da.mid) * p0a_val + da.mid * p1a_val at hpdLo_le
  change (1 - db.mid) * p0b_val + db.mid * p1b_val ≤ pdHi_val at hpdHi_ge
  change ∀ (xv : ℝ),
    sva.mid ≤ xv →
      xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val at hbox_p1
  change ∀ (u0 u1 ud : ℝ),
    p0a_val ≤ u0 →
      u0 ≤ p0b_val →
        p1a_val ≤ u1 →
          u1 ≤ p1b_val →
            da.mid ≤ ud →
              ud ≤ db.mid →
                pdLo_val ≤ u0 + ud * (u1 - u0) ∧
                  u0 + ud * (u1 - u0) ≤ pdHi_val
  intro u0 u1 ud hu0a hu0b hu1a hu1b huda hudb
  constructor
  · have h1 : (1 - da.mid) * p0a_val + da.mid * p1a_val ≤ u0 + ud * (u1 - u0) := by
      have hd_pos : 0 ≤ ud := le_trans hda_pos.le huda
      have hd1_pos : 0 ≤ 1 - ud := by linarith only [hudb, hdb_lt16]
      have hstep1 : (1 - ud) * p0a_val + ud * p1a_val ≤ (1 - ud) * u0 + ud * u1 :=
        add_le_add (mul_le_mul_of_nonneg_left hu0a hd1_pos) (mul_le_mul_of_nonneg_left hu1a
          hd_pos)
      have hp0a_lt_p1a : p0a_val ≤ p1a_val :=
        (hp0a_le_sq.trans ((pow_le_pow_left₀ hs0a_nn (hqs0_lo.trans hqs0_hi) 2).trans
          hp0b_ge_sq)).trans hp0b_lt_p1a.le
      have hstep2 : (1 - da.mid) * p0a_val + da.mid * p1a_val ≤ (1 - ud) * p0a_val + ud *
        p1a_val := by
        nlinarith only [huda, hp0a_lt_p1a]
      linarith only [hstep1, hstep2, show (1 - ud) * u0 + ud * u1 = u0 + ud * (u1 - u0) by
        ring]
    exact hpdLo_le.trans h1
  · have h2 : u0 + ud * (u1 - u0) ≤ (1 - db.mid) * p0b_val + db.mid * p1b_val := by
      have hd_pos : 0 ≤ ud := le_trans hda_pos.le huda
      have hd1_pos : 0 ≤ 1 - ud := by linarith only [hudb, hdb_lt16]
      have hstep1 : (1 - ud) * u0 + ud * u1 ≤ (1 - ud) * p0b_val + ud * p1b_val :=
        add_le_add (mul_le_mul_of_nonneg_left hu0b hd1_pos) (mul_le_mul_of_nonneg_left hu1b
          hd_pos)
      have hp0b_le_p1b : p0b_val ≤ p1b_val :=
        hp0b_lt_p1a.le.trans (by
          have := hbox_p1 sva.mid le_rfl (hqsv_lo.trans hqsv_hi)
          exact this.1.trans this.2)
      have hstep2 : (1 - ud) * p0b_val + ud * p1b_val ≤ (1 - db.mid) * p0b_val + db.mid *
        p1b_val := by
        nlinarith only [hudb, hp0b_le_p1b]
      linarith only [hstep1, hstep2, show (1 - ud) * u0 + ud * u1 = u0 + ud * (u1 - u0) by
        ring]
    exact h2.trans hpdHi_ge

private theorem secondNoisyEndpointEnclosure
    (s0a : B)
    (s0b : B)
    (sva : B)
    (svb : B)
    (da : B)
    (db : B)
    (qs0 : ℝ)
    (qsv : ℝ)
    (hs0a_nn : 0 ≤ s0a.mid)
    (hdb_lt16 : db.mid < 1 / 16)
    (hqs0_lo : s0a.mid ≤ qs0)
    (hqs0_hi : qs0 ≤ s0b.mid)
    (hqsv_lo : sva.mid ≤ qsv)
    (hqsv_hi : qsv ≤ svb.mid)
    (hda_pos : 0 < da.mid)
    (p1dLoIn : B)
    (p1dHiIn : B)
    (hp0a_le_sq :
      let p0a_val : ℝ := s0a.sq.lbOf;
      p0a_val ≤ s0a.mid ^ 2)
    (hp0b_ge_sq :
      let p0b_val : ℝ := s0b.sq.ubOf;
      s0b.mid ^ 2 ≤ p0b_val)
    (hp0b_lt_p1a :
      let vb : B := svb.sq.upperBall;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      p0b_val < p1a_val)
    (hp1dLo_le :
      let vb : B := svb.sq.upperBall;
      let p0a_val : ℝ := s0a.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1dLo_val : ℝ := p1dLoIn.lbOf;
      p1dLo_val ≤ db.mid * p0a_val + (1 - db.mid) * p1a_val)
    (hp1dHi_ge :
      let p0b_val : ℝ := s0b.sq.ubOf;
      let va_val : ℝ := sva.sq.lbOf;
      let p1b_val : ℝ := 1 - va_val;
      let p1dHi_val : ℝ := p1dHiIn.ubOf;
      da.mid * p0b_val + (1 - da.mid) * p1b_val ≤ p1dHi_val)
    (hbox_p1 :
      let vb : B := svb.sq.upperBall;
      let va_val : ℝ := sva.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1b_val : ℝ := 1 - va_val;
      ∀ (xv : ℝ),
        sva.mid ≤ xv →
          xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val) :
    let vb : B := svb.sq.upperBall;
    let p0a_val : ℝ := s0a.sq.lbOf;
    let p0b_val : ℝ := s0b.sq.ubOf;
    let va_val : ℝ := sva.sq.lbOf;
    let p1a_val : ℝ := (B.one.sub vb).lbOf;
    let p1b_val : ℝ := 1 - va_val;
    let p1dLo_val : ℝ := p1dLoIn.lbOf;
    let p1dHi_val : ℝ := p1dHiIn.ubOf;
    ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid →
                  p1dLo_val ≤ u1 - ud * (u1 - u0) ∧
                    u1 - ud * (u1 - u0) ≤ p1dHi_val := by
  let vb : B := svb.sq.upperBall
  let p0a_val : ℝ := s0a.sq.lbOf
  let p0b_val : ℝ := s0b.sq.ubOf
  let va_val : ℝ := sva.sq.lbOf
  let p1a_val : ℝ := (B.one.sub vb).lbOf
  let p1b_val : ℝ := 1 - va_val
  let p1dLo_val : ℝ := p1dLoIn.lbOf
  let p1dHi_val : ℝ := p1dHiIn.ubOf
  change p0a_val ≤ s0a.mid ^ 2 at hp0a_le_sq
  change s0b.mid ^ 2 ≤ p0b_val at hp0b_ge_sq
  change p0b_val < p1a_val at hp0b_lt_p1a
  change p1dLo_val ≤ db.mid * p0a_val + (1 - db.mid) * p1a_val at hp1dLo_le
  change da.mid * p0b_val + (1 - da.mid) * p1b_val ≤ p1dHi_val at hp1dHi_ge
  change ∀ (xv : ℝ),
    sva.mid ≤ xv →
      xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val at hbox_p1
  change ∀ (u0 u1 ud : ℝ),
    p0a_val ≤ u0 →
      u0 ≤ p0b_val →
        p1a_val ≤ u1 →
          u1 ≤ p1b_val →
            da.mid ≤ ud →
              ud ≤ db.mid →
                p1dLo_val ≤ u1 - ud * (u1 - u0) ∧
                  u1 - ud * (u1 - u0) ≤ p1dHi_val
  intro u0 u1 ud hu0a hu0b hu1a hu1b huda hudb
  constructor
  · have h1 : db.mid * p0a_val + (1 - db.mid) * p1a_val ≤ u1 - ud * (u1 - u0) := by
      have hd_pos : 0 ≤ ud := le_trans hda_pos.le huda
      have hd1_pos : 0 ≤ 1 - ud := by linarith only [hudb, hdb_lt16]
      have hstep1 : ud * p0a_val + (1 - ud) * p1a_val ≤ ud * u0 + (1 - ud) * u1 :=
        add_le_add (mul_le_mul_of_nonneg_left hu0a hd_pos) (mul_le_mul_of_nonneg_left hu1a
          hd1_pos)
      have hp0a_lt_p1a : p0a_val ≤ p1a_val :=
        (hp0a_le_sq.trans ((pow_le_pow_left₀ hs0a_nn (hqs0_lo.trans hqs0_hi) 2).trans
          hp0b_ge_sq)).trans hp0b_lt_p1a.le
      have hstep2 : db.mid * p0a_val + (1 - db.mid) * p1a_val ≤ ud * p0a_val + (1 - ud) *
        p1a_val := by
        nlinarith only [hudb, hp0a_lt_p1a]
      linarith only [hstep1, hstep2, show ud * u0 + (1 - ud) * u1 = u1 - ud * (u1 - u0) by
        ring]
    exact hp1dLo_le.trans h1
  · have h2 : u1 - ud * (u1 - u0) ≤ da.mid * p0b_val + (1 - da.mid) * p1b_val := by
      have hd_pos : 0 ≤ ud := le_trans hda_pos.le huda
      have hd1_pos : 0 ≤ 1 - ud := by linarith only [hudb, hdb_lt16]
      have hstep1 : ud * u0 + (1 - ud) * u1 ≤ ud * p0b_val + (1 - ud) * p1b_val :=
        add_le_add (mul_le_mul_of_nonneg_left hu0b hd_pos) (mul_le_mul_of_nonneg_left hu1b
          hd1_pos)
      have hp0b_le_p1b : p0b_val ≤ p1b_val :=
        hp0b_lt_p1a.le.trans (by
          have := hbox_p1 sva.mid le_rfl (hqsv_lo.trans hqsv_hi)
          exact this.1.trans this.2)
      have hstep2 : ud * p0b_val + (1 - ud) * p1b_val ≤ da.mid * p0b_val + (1 - da.mid) *
        p1b_val := by
        nlinarith only [huda, hp0b_le_p1b]
      linarith only [hstep1, hstep2, show ud * u0 + (1 - ud) * u1 = u1 - ud * (u1 - u0) by
        ring]
    exact h2.trans hp1dHi_ge

private theorem differenceLowerCornerEnclosure
    (b : BandSpec)
    (s0a : B)
    (s0b : B)
    (sva : B)
    (svb : B)
    (da : B)
    (db : B)
    (qs0 : ℝ)
    (qsv : ℝ)
    (qd : ℝ)
    (hSub : ExactSubBox B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall
      b.dHi.toB.upperBall s0a s0b sva svb da db qs0 qsv qd)
    (hs0a_nn : 0 ≤ s0a.mid)
    (hqs0_lo : s0a.mid ≤ qs0)
    (hqs0_hi : qs0 ≤ s0b.mid)
    (hqsv_lo : sva.mid ≤ qsv)
    (hqsv_hi : qsv ≤ svb.mid)
    (hqd_lo : da.mid ≤ qd)
    (hqd_hi : qd ≤ db.mid)
    (dLoInner : B)
    (pdLoIn : B)
    (pdHiIn : B)
    (p1dLoIn : B)
    (p1dHiIn : B)
    (hdLoInner_eq :
      let p0b : B := s0b.sq.upperBall;
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      ((((GArb (p0b.add (da.mul (p1a.sub p0b)))).add
                      (GArb (p1a.sub (da.mul (p1a.sub p0b))))).sub
                  (GArb p0b)).sub
              (GArb p1a)).div
          B.two =
        dLoInner)
    (hp0a_le_sq :
      let p0a_val : ℝ := s0a.sq.lbOf;
      p0a_val ≤ s0a.mid ^ 2)
    (hp0b_ge_sq :
      let p0b_val : ℝ := s0b.sq.ubOf;
      s0b.mid ^ 2 ≤ p0b_val)
    (hmem_p0b :
      let p0b : B := s0b.sq.upperBall;
      let p0b_val : ℝ := s0b.sq.ubOf;
      Bmem p0b p0b_val)
    (hmem_p1a :
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      Bmem p1a p1a_val)
    (hp0b_lt_p1a :
      let vb : B := svb.sq.upperBall;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      p0b_val < p1a_val)
    (hp0b_nn :
      let p0b_val : ℝ := s0b.sq.ubOf;
      0 ≤ p0b_val)
    (hp1a_le1 :
      let vb : B := svb.sq.upperBall;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      p1a_val ≤ 1)
    (hp0b_lt1 :
      let p0b_val : ℝ := s0b.sq.ubOf;
      p0b_val < 1)
    (hpdLo_pos :
      let pdLo_val : ℝ := pdLoIn.lbOf;
      0 < pdLo_val)
    (hp1dHi_lt1 :
      let p1dHi_val : ℝ := p1dHiIn.ubOf;
      p1dHi_val < 1)
    (hpdHi_lt1 :
      let pdHi_val : ℝ := pdHiIn.ubOf;
      pdHi_val < 1)
    (hp1dLo_nn :
      let p1dLo_val : ℝ := p1dLoIn.lbOf;
      0 ≤ p1dLo_val)
    (hbox_p1 :
      let vb : B := svb.sq.upperBall;
      let va_val : ℝ := sva.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1b_val : ℝ := 1 - va_val;
      ∀ (xv : ℝ),
        sva.mid ≤ xv →
          xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val)
    (hbox_q0 :
      let vb : B := svb.sq.upperBall;
      let p0a_val : ℝ := s0a.sq.lbOf;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let va_val : ℝ := sva.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1b_val : ℝ := 1 - va_val;
      let pdLo_val : ℝ := pdLoIn.lbOf;
      let pdHi_val : ℝ := pdHiIn.ubOf;
      ∀ (u0 u1 ud : ℝ),
        p0a_val ≤ u0 →
          u0 ≤ p0b_val →
            p1a_val ≤ u1 →
              u1 ≤ p1b_val →
                da.mid ≤ ud →
                  ud ≤ db.mid →
                    pdLo_val ≤ u0 + ud * (u1 - u0) ∧
                      u0 + ud * (u1 - u0) ≤ pdHi_val)
    (hbox_q1 :
      let vb : B := svb.sq.upperBall;
      let p0a_val : ℝ := s0a.sq.lbOf;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let va_val : ℝ := sva.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1b_val : ℝ := 1 - va_val;
      let p1dLo_val : ℝ := p1dLoIn.lbOf;
      let p1dHi_val : ℝ := p1dHiIn.ubOf;
      ∀ (u0 u1 ud : ℝ),
        p0a_val ≤ u0 →
          u0 ≤ p0b_val →
            p1a_val ≤ u1 →
              u1 ≤ p1b_val →
                da.mid ≤ ud →
                  ud ≤ db.mid →
                    p1dLo_val ≤ u1 - ud * (u1 - u0) ∧
                      u1 - ud * (u1 - u0) ≤ p1dHi_val) :
    let vb : B := svb.sq.upperBall;
    let p0b_val : ℝ := s0b.sq.ubOf;
    let p1a_val : ℝ := (B.one.sub vb).lbOf;
    Bmem dLoInner (D_twoPt p0b_val p1a_val da.mid) := by
  let p0b : B := s0b.sq.upperBall
  let vb : B := svb.sq.upperBall
  let p1a : B := (B.one.sub vb).lowerBall
  let p0a_val : ℝ := s0a.sq.lbOf
  let p0b_val : ℝ := s0b.sq.ubOf
  let va_val : ℝ := sva.sq.lbOf
  let p1a_val : ℝ := (B.one.sub vb).lbOf
  let p1b_val : ℝ := 1 - va_val
  let pdLo_val : ℝ := pdLoIn.lbOf
  let pdHi_val : ℝ := pdHiIn.ubOf
  let p1dLo_val : ℝ := p1dLoIn.lbOf
  let p1dHi_val : ℝ := p1dHiIn.ubOf
  change ((((GArb (p0b.add (da.mul (p1a.sub p0b)))).add
                  (GArb (p1a.sub (da.mul (p1a.sub p0b))))).sub
              (GArb p0b)).sub
          (GArb p1a)).div
      B.two =
    dLoInner at hdLoInner_eq
  change p0a_val ≤ s0a.mid ^ 2 at hp0a_le_sq
  change s0b.mid ^ 2 ≤ p0b_val at hp0b_ge_sq
  change Bmem p0b p0b_val at hmem_p0b
  change Bmem p1a p1a_val at hmem_p1a
  change p0b_val < p1a_val at hp0b_lt_p1a
  change 0 ≤ p0b_val at hp0b_nn
  change p1a_val ≤ 1 at hp1a_le1
  change p0b_val < 1 at hp0b_lt1
  change 0 < pdLo_val at hpdLo_pos
  change p1dHi_val < 1 at hp1dHi_lt1
  change pdHi_val < 1 at hpdHi_lt1
  change 0 ≤ p1dLo_val at hp1dLo_nn
  change ∀ (xv : ℝ),
    sva.mid ≤ xv →
      xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val at hbox_p1
  change ∀ (u0 u1 ud : ℝ),
    p0a_val ≤ u0 →
      u0 ≤ p0b_val →
        p1a_val ≤ u1 →
          u1 ≤ p1b_val →
            da.mid ≤ ud →
              ud ≤ db.mid →
                pdLo_val ≤ u0 + ud * (u1 - u0) ∧
                  u0 + ud * (u1 - u0) ≤ pdHi_val at hbox_q0
  change ∀ (u0 u1 ud : ℝ),
    p0a_val ≤ u0 →
      u0 ≤ p0b_val →
        p1a_val ≤ u1 →
          u1 ≤ p1b_val →
            da.mid ≤ ud →
              ud ≤ db.mid →
                p1dLo_val ≤ u1 - ud * (u1 - u0) ∧
                  u1 - ud * (u1 - u0) ≤ p1dHi_val at hbox_q1
  change Bmem dLoInner (D_twoPt p0b_val p1a_val da.mid)
  rw [← hdLoInner_eq]; unfold D_twoPt
  have hq0_b := hbox_q0 p0b_val p1a_val da.mid
    (hp0a_le_sq.trans ((pow_le_pow_left₀ hs0a_nn (hqs0_lo.trans hqs0_hi) 2).trans
      hp0b_ge_sq)) le_rfl
    le_rfl (by
      have h := hbox_p1 sva.mid le_rfl (hqsv_lo.trans hqsv_hi)
      exact h.1.trans h.2)
    le_rfl (hqd_lo.trans hqd_hi)
  have hq1_b := hbox_q1 p0b_val p1a_val da.mid
    (hp0a_le_sq.trans ((pow_le_pow_left₀ hs0a_nn (hqs0_lo.trans hqs0_hi) 2).trans
      hp0b_ge_sq)) le_rfl
    le_rfl (by
      have h := hbox_p1 sva.mid le_rfl (hqsv_lo.trans hqsv_hi)
      exact h.1.trans h.2)
    le_rfl (hqd_lo.trans hqd_hi)
  exact Bmem_div
    (Bmem_sub (Bmem_sub (Bmem_add
      (Bmem_GArb (Bmem_add hmem_p0b (Bmem_mul hSub.ex_x2.bmem_mid (Bmem_sub hmem_p1a
        hmem_p0b)))
        (hpdLo_pos.le.trans hq0_b.1) (hq0_b.2.trans hpdHi_lt1.le))
      (Bmem_GArb (Bmem_sub hmem_p1a (Bmem_mul hSub.ex_x2.bmem_mid (Bmem_sub hmem_p1a
        hmem_p0b)))
        (hp1dLo_nn.trans hq1_b.1) (hq1_b.2.trans hp1dHi_lt1.le)))
      (Bmem_GArb hmem_p0b hp0b_nn hp0b_lt1.le))
      (Bmem_GArb hmem_p1a (hp0b_nn.trans hp0b_lt_p1a.le) hp1a_le1))
    Bmem_two

private theorem differenceUpperCornerEnclosure
    (b : BandSpec)
    (s0a : B)
    (s0b : B)
    (sva : B)
    (svb : B)
    (da : B)
    (db : B)
    (qs0 : ℝ)
    (qsv : ℝ)
    (qd : ℝ)
    (hSub : ExactSubBox B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall
      b.dHi.toB.upperBall s0a s0b sva svb da db qs0 qsv qd)
    (hs0a_nn : 0 ≤ s0a.mid)
    (hqs0_lo : s0a.mid ≤ qs0)
    (hqs0_hi : qs0 ≤ s0b.mid)
    (hqsv_lo : sva.mid ≤ qsv)
    (hqsv_hi : qsv ≤ svb.mid)
    (hqd_lo : da.mid ≤ qd)
    (hqd_hi : qd ≤ db.mid)
    (dHiInner : B)
    (pdLoIn : B)
    (pdHiIn : B)
    (p1dLoIn : B)
    (p1dHiIn : B)
    (hdHiInner_eq :
      let p0a : B := s0a.sq.lowerBall;
      let va : B := sva.sq.lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      ((((GArb (p0a.add (db.mul (p1b.sub p0a)))).add
                      (GArb (p1b.sub (db.mul (p1b.sub p0a))))).sub
                  (GArb p0a)).sub
              (GArb p1b)).div
          B.two =
        dHiInner)
    (hp0a_nn :
      let p0a_val : ℝ := s0a.sq.lbOf;
      0 ≤ p0a_val)
    (hp0a_le_sq :
      let p0a_val : ℝ := s0a.sq.lbOf;
      p0a_val ≤ s0a.mid ^ 2)
    (hp0b_ge_sq :
      let p0b_val : ℝ := s0b.sq.ubOf;
      s0b.mid ^ 2 ≤ p0b_val)
    (hmem_p0a :
      let p0a : B := s0a.sq.lowerBall;
      let p0a_val : ℝ := s0a.sq.lbOf;
      Bmem p0a p0a_val)
    (hp0b_lt_p1a :
      let vb : B := svb.sq.upperBall;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      p0b_val < p1a_val)
    (hmem_p1b :
      let va : B := sva.sq.lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      let va_val : ℝ := sva.sq.lbOf;
      let p1b_val : ℝ := 1 - va_val;
      Bmem p1b p1b_val)
    (hp1b_le1 :
      let va_val : ℝ := sva.sq.lbOf;
      let p1b_val : ℝ := 1 - va_val;
      p1b_val ≤ 1)
    (hp0b_nn :
      let p0b_val : ℝ := s0b.sq.ubOf;
      0 ≤ p0b_val)
    (hp0b_lt1 :
      let p0b_val : ℝ := s0b.sq.ubOf;
      p0b_val < 1)
    (hpdLo_pos :
      let pdLo_val : ℝ := pdLoIn.lbOf;
      0 < pdLo_val)
    (hp1dHi_lt1 :
      let p1dHi_val : ℝ := p1dHiIn.ubOf;
      p1dHi_val < 1)
    (hpdHi_lt1 :
      let pdHi_val : ℝ := pdHiIn.ubOf;
      pdHi_val < 1)
    (hp1dLo_nn :
      let p1dLo_val : ℝ := p1dLoIn.lbOf;
      0 ≤ p1dLo_val)
    (hbox_p1 :
      let vb : B := svb.sq.upperBall;
      let va_val : ℝ := sva.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1b_val : ℝ := 1 - va_val;
      ∀ (xv : ℝ),
        sva.mid ≤ xv →
          xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val)
    (hbox_q0 :
      let vb : B := svb.sq.upperBall;
      let p0a_val : ℝ := s0a.sq.lbOf;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let va_val : ℝ := sva.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1b_val : ℝ := 1 - va_val;
      let pdLo_val : ℝ := pdLoIn.lbOf;
      let pdHi_val : ℝ := pdHiIn.ubOf;
      ∀ (u0 u1 ud : ℝ),
        p0a_val ≤ u0 →
          u0 ≤ p0b_val →
            p1a_val ≤ u1 →
              u1 ≤ p1b_val →
                da.mid ≤ ud →
                  ud ≤ db.mid →
                    pdLo_val ≤ u0 + ud * (u1 - u0) ∧
                      u0 + ud * (u1 - u0) ≤ pdHi_val)
    (hbox_q1 :
      let vb : B := svb.sq.upperBall;
      let p0a_val : ℝ := s0a.sq.lbOf;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let va_val : ℝ := sva.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1b_val : ℝ := 1 - va_val;
      let p1dLo_val : ℝ := p1dLoIn.lbOf;
      let p1dHi_val : ℝ := p1dHiIn.ubOf;
      ∀ (u0 u1 ud : ℝ),
        p0a_val ≤ u0 →
          u0 ≤ p0b_val →
            p1a_val ≤ u1 →
              u1 ≤ p1b_val →
                da.mid ≤ ud →
                  ud ≤ db.mid →
                    p1dLo_val ≤ u1 - ud * (u1 - u0) ∧
                      u1 - ud * (u1 - u0) ≤ p1dHi_val) :
    let p0a_val : ℝ := s0a.sq.lbOf;
    let va_val : ℝ := sva.sq.lbOf;
    let p1b_val : ℝ := 1 - va_val;
    Bmem dHiInner (D_twoPt p0a_val p1b_val db.mid) := by
  let p0a : B := s0a.sq.lowerBall
  let va : B := sva.sq.lowerBall
  let vb : B := svb.sq.upperBall
  let p1b : B := (B.one.sub va).upperBall
  let p0a_val : ℝ := s0a.sq.lbOf
  let p0b_val : ℝ := s0b.sq.ubOf
  let va_val : ℝ := sva.sq.lbOf
  let p1a_val : ℝ := (B.one.sub vb).lbOf
  let p1b_val : ℝ := 1 - va_val
  let pdLo_val : ℝ := pdLoIn.lbOf
  let pdHi_val : ℝ := pdHiIn.ubOf
  let p1dLo_val : ℝ := p1dLoIn.lbOf
  let p1dHi_val : ℝ := p1dHiIn.ubOf
  change ((((GArb (p0a.add (db.mul (p1b.sub p0a)))).add
                  (GArb (p1b.sub (db.mul (p1b.sub p0a))))).sub
              (GArb p0a)).sub
          (GArb p1b)).div
      B.two =
    dHiInner at hdHiInner_eq
  change 0 ≤ p0a_val at hp0a_nn
  change p0a_val ≤ s0a.mid ^ 2 at hp0a_le_sq
  change s0b.mid ^ 2 ≤ p0b_val at hp0b_ge_sq
  change Bmem p0a p0a_val at hmem_p0a
  change p0b_val < p1a_val at hp0b_lt_p1a
  change Bmem p1b p1b_val at hmem_p1b
  change p1b_val ≤ 1 at hp1b_le1
  change 0 ≤ p0b_val at hp0b_nn
  change p0b_val < 1 at hp0b_lt1
  change 0 < pdLo_val at hpdLo_pos
  change p1dHi_val < 1 at hp1dHi_lt1
  change pdHi_val < 1 at hpdHi_lt1
  change 0 ≤ p1dLo_val at hp1dLo_nn
  change ∀ (xv : ℝ),
    sva.mid ≤ xv →
      xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val at hbox_p1
  change ∀ (u0 u1 ud : ℝ),
    p0a_val ≤ u0 →
      u0 ≤ p0b_val →
        p1a_val ≤ u1 →
          u1 ≤ p1b_val →
            da.mid ≤ ud →
              ud ≤ db.mid →
                pdLo_val ≤ u0 + ud * (u1 - u0) ∧
                  u0 + ud * (u1 - u0) ≤ pdHi_val at hbox_q0
  change ∀ (u0 u1 ud : ℝ),
    p0a_val ≤ u0 →
      u0 ≤ p0b_val →
        p1a_val ≤ u1 →
          u1 ≤ p1b_val →
            da.mid ≤ ud →
              ud ≤ db.mid →
                p1dLo_val ≤ u1 - ud * (u1 - u0) ∧
                  u1 - ud * (u1 - u0) ≤ p1dHi_val at hbox_q1
  change Bmem dHiInner (D_twoPt p0a_val p1b_val db.mid)
  rw [← hdHiInner_eq]; unfold D_twoPt
  have hp0a_le_b : p0a_val ≤ p0b_val :=
    hp0a_le_sq.trans ((pow_le_pow_left₀ hs0a_nn (hqs0_lo.trans hqs0_hi) 2).trans hp0b_ge_sq)
  have hp1a_le_b : p1a_val ≤ p1b_val := by
    have := hbox_p1 sva.mid le_rfl (hqsv_lo.trans hqsv_hi); exact this.1.trans this.2
  have hq0_b := hbox_q0 p0a_val p1b_val db.mid le_rfl hp0a_le_b hp1a_le_b le_rfl
    (hqd_lo.trans hqd_hi) le_rfl
  have hq1_b := hbox_q1 p0a_val p1b_val db.mid le_rfl hp0a_le_b hp1a_le_b le_rfl
    (hqd_lo.trans hqd_hi) le_rfl
  exact Bmem_div
    (Bmem_sub (Bmem_sub (Bmem_add
      (Bmem_GArb (Bmem_add hmem_p0a (Bmem_mul hSub.ex_y2.bmem_mid (Bmem_sub hmem_p1b
        hmem_p0a)))
        (hpdLo_pos.le.trans hq0_b.1) (hq0_b.2.trans hpdHi_lt1.le))
      (Bmem_GArb (Bmem_sub hmem_p1b (Bmem_mul hSub.ex_y2.bmem_mid (Bmem_sub hmem_p1b
        hmem_p0a)))
        (hp1dLo_nn.trans hq1_b.1) (hq1_b.2.trans hp1dHi_lt1.le)))
      (Bmem_GArb hmem_p0a hp0a_nn (hp0a_le_b.trans hp0b_lt1.le)))
      (Bmem_GArb hmem_p1b ((hp0b_nn.trans hp0b_lt_p1a.le).trans hp1a_le_b) hp1b_le1))
    Bmem_two

private theorem firstCoordinateMeanValue (b : BandSpec) (s0a s0b sva svb da db : B)
    (qs0 qsv qd : ℝ)
    (hSub : ExactSubBox B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall
      b.dHi.toB.upperBall s0a s0b sva svb da db qs0 qsv qd) (hs0a_nn : 0 ≤ s0a.mid)
    (hsva_nn : 0 ≤ sva.mid) (hdb_lt16 : db.mid < 1 / 16) (hqs0_lo : s0a.mid ≤ qs0)
    (hqs0_hi : qs0 ≤ s0b.mid) (hda_pos : 0 < da.mid) :
    let s0m : B := s0a.midPt s0b;
    let svm : B := sva.midPt svb;
    let dm : B := da.midPt db;
    ∀ (_hm_s0 : s0a.mid ≤ (s0a.midPt s0b).mid ∧ (s0a.midPt s0b).mid ≤ s0b.mid),
    ∀ (_hm_sv : sva.mid ≤ (sva.midPt svb).mid ∧ (sva.midPt svb).mid ≤ svb.mid),
    ∀ (_hm_d : da.mid ≤ (da.midPt db).mid ∧ (da.midPt db).mid ≤ db.mid),
    let p0a : B := s0a.sq.lowerBall;
    let p0b : B := s0b.sq.upperBall;
    let vb : B := svb.sq.upperBall;
    ∀ (gpPd : B),
    ∀ (gpP1d : B),
    ∀ (gp0 : B),
    ∀ (s0Iv : B),
    ∀ (dIv : B),
    ∀ (dBigIv : B),
    ∀ (dg0Ds0 : B),
    ∀ (dDDs0 : B),
    ∀ (dSpDs0 : B),
    ∀ (dshDs0 : B),
    ∀ (spIv : B),
    ∀ (shIv : B),
    ∀ (sIv : B),
    ∀ (dtFac : B),
    ∀ (twoMuS2Sh : B),
    ∀ (dPDs0 : B),
    ∀ (_hgp0_eq : GDerivSafe p0a p0b = gp0),
    ∀ (_hs0Iv_eq : s0a.hull s0b = s0Iv),
    ∀ (_hdIv_eq : da.hull db = dIv),
    ∀ (_hdg0_eq : (B.two.mul s0Iv).mul gp0 = dg0Ds0),
    ∀ (_hdDDs0_eq : s0Iv.mul ((((B.one.sub dIv).mul gpPd).add (dIv.mul gpP1d)).sub gp0) =
      dDDs0),
    ∀ (_hdSp0_eq : (B.one.sub b.al.toB).mul dg0Ds0 = dSpDs0),
    ∀ (_hdsh0_eq : (B.two.neg.mul s0Iv).mul (B.one.sub (gp0.div fourL)) = dshDs0),
    ∀ (_hdtFac_eq : spIv.add ((B.two.mul b.lam.toB).mul dBigIv) = dtFac),
    ∀ (_h2ms_eq : (B.two.mul b.mu.toB).mul (sIv.sq.mul shIv) = twoMuS2Sh),
    ∀ (_hdPDs0_eq : ((dtFac.mul dDDs0).add (dBigIv.mul dSpDs0)).sub (twoMuS2Sh.mul dshDs0) =
      dPDs0),
    let p0a_val : ℝ := s0a.sq.lbOf;
    let p0b_val : ℝ := s0b.sq.ubOf;
    let va_val : ℝ := sva.sq.lbOf;
    let p1a_val : ℝ := (B.one.sub vb).lbOf;
    ∀ (_hp0a_nn : 0 ≤ p0a_val),
    ∀ (_hmem_p0a : Bmem p0a p0a_val),
    ∀ (_hmem_p0b : Bmem p0b p0b_val),
    let p1b_val : ℝ := 1 - va_val;
    ∀ (_hs0b2_lt_1msvb2 : s0b.mid ^ 2 < 1 - svb.mid ^ 2),
    ∀ (_hp0b_lt1 : p0b_val < 1),
    ∀ (_hbox_p0 : ∀ (x0 : ℝ),
      s0a.mid ≤ x0 → x0 ≤ s0b.mid → p0a_val ≤ x0 ^ 2 ∧ x0 ^ 2 ≤ p0b_val),
    ∀ (_hbox_p1 : ∀ (xv : ℝ),
      sva.mid ≤ xv →
        xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val),
    ∀ (_hbox_dBig : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud → ud ≤ db.mid → Bmem dBigIv (D_twoPt u0 u1 ud)),
    ∀ (_hbox_sIv : ∀ (ud : ℝ), da.mid ≤ ud → ud ≤ db.mid → Bmem sIv (s_real ud)),
    ∀ (_hbox_spIv : ∀ (u0 u1 : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 → u1 ≤ p1b_val → Bmem spIv (Spair_twoPt b.alR u0 u1)),
    ∀ (_hbox_shIv : ∀ (u0 u1 : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 → u1 ≤ p1b_val → Bmem shIv (sh_twoPt u0 u1)),
    ∀ (_hbox_gpPd : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid → Bmem gpPd (G_deriv1 (u0 + ud * (u1 - u0)))),
    ∀ (_hbox_gpP1d : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid → Bmem gpP1d (G_deriv1 (u1 - ud * (u1 - u0)))),
    ∀ (M0 : ℝ),
    ∀ (_hM0_nn : 0 ≤ M0),
    ∀ (_hM0_bd : ∀ (x : ℝ), Bmem dPDs0 x → |x| ≤ M0),
    ∀ (hs0_val : ℝ),
    ∀ (_hhs0_bd : |qs0 - s0m.mid| ≤ hs0_val),
    |P3_smooth b.alR b.muR b.lamR qs0 svm.mid dm.mid -
          P3_smooth b.alR b.muR b.lamR s0m.mid svm.mid dm.mid| ≤
      M0 * hs0_val := by
  intro s0m svm dm hm_s0 hm_sv hm_d p0a p0b vb gpPd gpP1d gp0 s0Iv dIv dBigIv dg0Ds0 dDDs0 dSpDs0
    dshDs0 spIv shIv sIv dtFac twoMuS2Sh dPDs0 hgp0_eq hs0Iv_eq hdIv_eq hdg0_eq hdDDs0_eq hdSp0_eq
    hdsh0_eq hdtFac_eq h2ms_eq hdPDs0_eq p0a_val p0b_val va_val p1a_val hp0a_nn hmem_p0a hmem_p0b
    p1b_val hs0b2_lt_1msvb2 hp0b_lt1 hbox_p0 hbox_p1 hbox_dBig hbox_sIv hbox_spIv hbox_shIv
    hbox_gpPd hbox_gpP1d M0 hM0_nn hM0_bd hs0_val hhs0_bd
  have h1d := P3_mvt_s0 (al := b.alR) (mu := b.muR) (lam := b.lamR)
    hs0a_nn
    (by
      have hsv_sq : svm.mid ^ 2 ≤ svb.mid ^ 2 :=
        pow_le_pow_left₀ (hsva_nn.trans hm_sv.1) hm_sv.2 2
      linarith only [hs0b2_lt_1msvb2, hsv_sq])
    (hsva_nn.trans hm_sv.1)
    (lt_of_lt_of_le hda_pos hm_d.1)
    (lt_of_le_of_lt hm_d.2 (hdb_lt16.trans (by norm_num)))
    hM0_nn hm_s0 ⟨hqs0_lo, hqs0_hi⟩
    (fun x hx => by
      apply hM0_bd; rw [← hdPDs0_eq]
      obtain ⟨hx2a, hx2b⟩ := hbox_p0 x hx.1.le hx.2.le
      obtain ⟨hp1ma, hp1mb⟩ := hbox_p1 svm.mid hm_sv.1 hm_sv.2
      have hm_x : Bmem s0Iv x := by
        rw [← hs0Iv_eq]
        exact Bmem_hull hSub.ex_x0.bmem_mid hSub.ex_y0.bmem_mid
          ⟨(min_le_left _ _).trans hx.1.le, hx.2.le.trans (le_max_right _ _)⟩
      have hm_dm : Bmem dIv dm.mid := by
        rw [← hdIv_eq]
        exact Bmem_hull hSub.ex_x2.bmem_mid hSub.ex_y2.bmem_mid
          ⟨(min_le_left _ _).trans hm_d.1, hm_d.2.trans (le_max_right _ _)⟩
      have hm_gp0 : Bmem gp0 (G_deriv1 (x ^ 2)) := by
        rw [← hgp0_eq]; exact Bmem_GDerivSafe hmem_p0a hmem_p0b hp0a_nn hp0b_lt1 ⟨hx2a, hx2b⟩
      have hm_dg0 : Bmem dg0Ds0 ((2 * x) * G_deriv1 (x ^ 2)) := by
        rw [← hdg0_eq]; exact Bmem_mul (Bmem_mul Bmem_two hm_x) hm_gp0
      have hm_dDDs0 : Bmem dDDs0
          (x * (((1 - dm.mid) * G_deriv1 (x ^ 2 + dm.mid * (1 - svm.mid ^ 2 - x ^ 2)) +
                 dm.mid * G_deriv1 (1 - svm.mid ^ 2 - dm.mid * (1 - svm.mid ^ 2 - x ^ 2))) -
                G_deriv1 (x ^ 2))) := by
        rw [← hdDDs0_eq]
        exact Bmem_mul hm_x
          (Bmem_sub
            (Bmem_add
              (Bmem_mul (Bmem_sub Bmem_one hm_dm)
                (hbox_gpPd (x ^ 2) (1 - svm.mid ^ 2) dm.mid hx2a hx2b hp1ma hp1mb hm_d.1
                  hm_d.2))
              (Bmem_mul hm_dm
                (hbox_gpP1d (x ^ 2) (1 - svm.mid ^ 2) dm.mid hx2a hx2b hp1ma hp1mb hm_d.1
                  hm_d.2)))
            hm_gp0)
      have hm_dSp0 : Bmem dSpDs0 ((1 - b.alR) * ((2 * x) * G_deriv1 (x ^ 2))) := by
        rw [← hdSp0_eq]; exact Bmem_mul (Bmem_sub Bmem_one (Bmem_RatPair_toB b.al)) hm_dg0
      have hm_dsh0 : Bmem dshDs0 ((-2 * x) * (1 - G_deriv1 (x ^ 2) / (4 * cL_real))) := by
        rw [← hdsh0_eq]
        have hneg2 : (-2 : ℝ) = -(2 : ℝ) := by norm_num
        rw [hneg2]
        exact Bmem_mul (Bmem_mul (Bmem_neg Bmem_two) hm_x)
          (Bmem_sub Bmem_one (Bmem_div hm_gp0 (Bmem_mul Bmem_four Bmem_cL)))
      have hm_D := hbox_dBig (x ^ 2) (1 - svm.mid ^ 2) dm.mid hx2a hx2b hp1ma hp1mb hm_d.1
        hm_d.2
      have hm_dt : Bmem dtFac
          (Spair_twoPt b.alR (x ^ 2) (1 - svm.mid ^ 2) +
            2 * b.lamR * D_twoPt (x ^ 2) (1 - svm.mid ^ 2) dm.mid) := by
        rw [← hdtFac_eq]
        exact Bmem_add (hbox_spIv (x ^ 2) (1 - svm.mid ^ 2) hx2a hx2b hp1ma hp1mb)
          (Bmem_mul (Bmem_mul Bmem_two (Bmem_RatPair_toB b.lam)) hm_D)
      have hm_2ms : Bmem twoMuS2Sh
          (2 * b.muR * ((s_real dm.mid) ^ 2 * sh_twoPt (x ^ 2) (1 - svm.mid ^ 2))) := by
        rw [← h2ms_eq]
        exact Bmem_mul (Bmem_mul Bmem_two (Bmem_RatPair_toB b.mu))
          (Bmem_mul (Bmem_sq (hbox_sIv dm.mid hm_d.1 hm_d.2))
            (hbox_shIv (x ^ 2) (1 - svm.mid ^ 2) hx2a hx2b hp1ma hp1mb))
      exact Bmem_sub (Bmem_add (Bmem_mul hm_dt hm_dDDs0) (Bmem_mul hm_D hm_dSp0))
        (Bmem_mul hm_2ms hm_dsh0))
  exact h1d.trans (mul_le_mul_of_nonneg_left hhs0_bd hM0_nn)

private theorem secondCoordinateMeanValue (b : BandSpec) (s0a s0b sva svb da db : B)
    (qs0 qsv qd : ℝ)
    (hSub : ExactSubBox B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall
      b.dHi.toB.upperBall s0a s0b sva svb da db qs0 qsv qd) (hsva_nn : 0 ≤ sva.mid)
    (hsvb_hi : svb.mid ≤ 1 / 16) (hdb_lt16 : db.mid < 1 / 16) (hqs0_lo : s0a.mid ≤ qs0)
    (hqs0_hi : qs0 ≤ s0b.mid) (hqsv_lo : sva.mid ≤ qsv) (hqsv_hi : qsv ≤ svb.mid)
    (hda_pos : 0 < da.mid) :
    let svm : B := sva.midPt svb;
    let dm : B := da.midPt db;
    ∀ (_hm_sv : sva.mid ≤ (sva.midPt svb).mid ∧ (sva.midPt svb).mid ≤ svb.mid),
    ∀ (_hm_d : da.mid ≤ (da.midPt db).mid ∧ (da.midPt db).mid ≤ db.mid),
    let va : B := sva.sq.lowerBall;
    let vb : B := svb.sq.upperBall;
    ∀ (gpPd : B),
    ∀ (gpP1d : B),
    ∀ (gpv : B),
    ∀ (svIv : B),
    ∀ (dIv : B),
    ∀ (dBigIv : B),
    ∀ (dg1Dsv : B),
    ∀ (dDDsv : B),
    ∀ (dSpDsv : B),
    ∀ (dshDsv : B),
    ∀ (spIv : B),
    ∀ (shIv : B),
    ∀ (sIv : B),
    ∀ (dtFac : B),
    ∀ (twoMuS2Sh : B),
    ∀ (dPDsv : B),
    ∀ (_hgpv_eq : GDerivSafe va vb = gpv),
    ∀ (_hsvIv_eq : sva.hull svb = svIv),
    ∀ (_hdIv_eq : da.hull db = dIv),
    ∀ (_hdg1_eq : (B.four.mul (B.one.sub (svIv.div (B.one.sub svIv.sq).sqrt))).sub
        ((B.two.mul svIv).mul gpv) =
      dg1Dsv),
    ∀ (_hdDDsv_eq : (svIv.neg.mul ((dIv.mul gpPd).add ((B.one.sub dIv).mul gpP1d))).sub
        (dg1Dsv.div B.two) =
      dDDsv),
    ∀ (_hdSpv_eq : b.al.toB.mul dg1Dsv = dSpDsv),
    ∀ (_hdshv_eq : (B.two.neg.mul svIv).sub (dg1Dsv.div fourL) = dshDsv),
    ∀ (_hdtFac_eq : spIv.add ((B.two.mul b.lam.toB).mul dBigIv) = dtFac),
    ∀ (_h2ms_eq : (B.two.mul b.mu.toB).mul (sIv.sq.mul shIv) = twoMuS2Sh),
    ∀ (_hdPDsv_eq : ((dtFac.mul dDDsv).add (dBigIv.mul dSpDsv)).sub (twoMuS2Sh.mul dshDsv) =
      dPDsv),
    let p0a_val : ℝ := s0a.sq.lbOf;
    let p0b_val : ℝ := s0b.sq.ubOf;
    let va_val : ℝ := sva.sq.lbOf;
    let vb_val : ℝ := svb.sq.ubOf;
    let p1a_val : ℝ := (B.one.sub vb).lbOf;
    ∀ (_hva_nn : 0 ≤ va_val),
    ∀ (_hmem_va : Bmem va va_val),
    ∀ (_hmem_vb : Bmem vb vb_val),
    let p1b_val : ℝ := 1 - va_val;
    ∀ (_hs0b2_lt_1msvb2 : s0b.mid ^ 2 < 1 - svb.mid ^ 2),
    ∀ (_hvb_lt1 : vb_val < 1),
    ∀ (_hqs0_nn : 0 ≤ qs0),
    ∀ (_hqs0_sq_le : qs0 ^ 2 ≤ s0b.mid ^ 2),
    ∀ (_hbox_p0 : ∀ (x0 : ℝ),
      s0a.mid ≤ x0 → x0 ≤ s0b.mid → p0a_val ≤ x0 ^ 2 ∧ x0 ^ 2 ≤ p0b_val),
    ∀ (_hbox_v : ∀ (xv : ℝ),
      sva.mid ≤ xv → xv ≤ svb.mid → va_val ≤ xv ^ 2 ∧ xv ^ 2 ≤ vb_val),
    ∀ (_hbox_p1 : ∀ (xv : ℝ),
      sva.mid ≤ xv →
        xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val),
    ∀ (_hbox_dBig : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud → ud ≤ db.mid → Bmem dBigIv (D_twoPt u0 u1 ud)),
    ∀ (_hbox_sIv : ∀ (ud : ℝ), da.mid ≤ ud → ud ≤ db.mid → Bmem sIv (s_real ud)),
    ∀ (_hbox_spIv : ∀ (u0 u1 : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 → u1 ≤ p1b_val → Bmem spIv (Spair_twoPt b.alR u0 u1)),
    ∀ (_hbox_shIv : ∀ (u0 u1 : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 → u1 ≤ p1b_val → Bmem shIv (sh_twoPt u0 u1)),
    ∀ (_hbox_gpPd : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid → Bmem gpPd (G_deriv1 (u0 + ud * (u1 - u0)))),
    ∀ (_hbox_gpP1d : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid → Bmem gpP1d (G_deriv1 (u1 - ud * (u1 - u0)))),
    ∀ (Mv : ℝ),
    ∀ (_hMv_nn : 0 ≤ Mv),
    ∀ (_hMv_bd : ∀ (x : ℝ), Bmem dPDsv x → |x| ≤ Mv),
    ∀ (hsv_val : ℝ),
    ∀ (_hhsv_bd : |qsv - svm.mid| ≤ hsv_val),
    |P3_smooth b.alR b.muR b.lamR qs0 qsv dm.mid -
          P3_smooth b.alR b.muR b.lamR qs0 svm.mid dm.mid| ≤
      Mv * hsv_val := by
  intro svm dm hm_sv hm_d va vb gpPd gpP1d gpv svIv dIv dBigIv dg1Dsv dDDsv dSpDsv dshDsv spIv
    shIv sIv dtFac twoMuS2Sh dPDsv hgpv_eq hsvIv_eq hdIv_eq hdg1_eq hdDDsv_eq hdSpv_eq hdshv_eq
    hdtFac_eq h2ms_eq hdPDsv_eq p0a_val p0b_val va_val vb_val p1a_val hva_nn hmem_va hmem_vb
    p1b_val hs0b2_lt_1msvb2 hvb_lt1 hqs0_nn hqs0_sq_le hbox_p0 hbox_v hbox_p1 hbox_dBig hbox_sIv
    hbox_spIv hbox_shIv hbox_gpPd hbox_gpP1d Mv hMv_nn hMv_bd hsv_val hhsv_bd
  have h2d := P3_mvt_sv (al := b.alR) (mu := b.muR) (lam := b.lamR)
    hqs0_nn hsva_nn (by linarith only [hsvb_hi])
    (by linarith only [hqs0_sq_le, hs0b2_lt_1msvb2])
    (lt_of_lt_of_le hda_pos hm_d.1)
    (lt_of_le_of_lt hm_d.2 (hdb_lt16.trans (by norm_num)))
    hMv_nn hm_sv ⟨hqsv_lo, hqsv_hi⟩
    (fun y hy => by
      apply hMv_bd; rw [← hdPDsv_eq]
      obtain ⟨hp0qa, hp0qb⟩ := hbox_p0 qs0 hqs0_lo hqs0_hi
      obtain ⟨hy2a, hy2b⟩ := hbox_v y hy.1.le hy.2.le
      obtain ⟨hp1ya, hp1yb⟩ := hbox_p1 y hy.1.le hy.2.le
      have hm_y : Bmem svIv y := by
        rw [← hsvIv_eq]
        exact Bmem_hull hSub.ex_x1.bmem_mid hSub.ex_y1.bmem_mid
          ⟨(min_le_left _ _).trans hy.1.le, hy.2.le.trans (le_max_right _ _)⟩
      have hm_dm : Bmem dIv dm.mid := by
        rw [← hdIv_eq]
        exact Bmem_hull hSub.ex_x2.bmem_mid hSub.ex_y2.bmem_mid
          ⟨(min_le_left _ _).trans hm_d.1, hm_d.2.trans (le_max_right _ _)⟩
      have hm_gpv : Bmem gpv (G_deriv1 (y ^ 2)) := by
        rw [← hgpv_eq]; exact Bmem_GDerivSafe hmem_va hmem_vb hva_nn hvb_lt1 ⟨hy2a, hy2b⟩
      set dg1 := 4 * (1 - y / Real.sqrt (1 - y ^ 2)) - (2 * y) * G_deriv1 (y ^ 2)
      have hm_dg1 : Bmem dg1Dsv dg1 := by
        rw [← hdg1_eq]; dsimp only [dg1]
        exact Bmem_sub
          (Bmem_mul Bmem_four (Bmem_sub Bmem_one
            (Bmem_div hm_y (Bmem_sqrt (Bmem_sub Bmem_one (Bmem_sq hm_y))))))
          (Bmem_mul (Bmem_mul Bmem_two hm_y) hm_gpv)
      have hm_dDDsv : Bmem dDDsv
          ((-y) * (dm.mid * G_deriv1 (qs0 ^ 2 + dm.mid * (1 - y ^ 2 - qs0 ^ 2)) +
                   (1 - dm.mid) * G_deriv1 (1 - y ^ 2 - dm.mid * (1 - y ^ 2 - qs0 ^ 2))) -
           dg1 / 2) := by
        rw [← hdDDsv_eq]
        exact Bmem_sub
          (Bmem_mul (Bmem_neg hm_y)
            (Bmem_add
              (Bmem_mul hm_dm
                (hbox_gpPd (qs0 ^ 2) (1 - y ^ 2) dm.mid hp0qa hp0qb hp1ya hp1yb hm_d.1
                  hm_d.2))
              (Bmem_mul (Bmem_sub Bmem_one hm_dm)
                (hbox_gpP1d (qs0 ^ 2) (1 - y ^ 2) dm.mid hp0qa hp0qb hp1ya hp1yb hm_d.1
                  hm_d.2))))
          (Bmem_div hm_dg1 Bmem_two)
      have hm_dSpv : Bmem dSpDsv (b.alR * dg1) := by
        rw [← hdSpv_eq]; exact Bmem_mul (Bmem_RatPair_toB b.al) hm_dg1
      have hm_dshv : Bmem dshDsv ((-2 * y) - dg1 / (4 * cL_real)) := by
        rw [← hdshv_eq]
        have hneg2 : (-2 : ℝ) = -(2 : ℝ) := by norm_num
        rw [hneg2]
        exact Bmem_sub (Bmem_mul (Bmem_neg Bmem_two) hm_y)
          (Bmem_div hm_dg1 (Bmem_mul Bmem_four Bmem_cL))
      have hm_D := hbox_dBig (qs0 ^ 2) (1 - y ^ 2) dm.mid hp0qa hp0qb hp1ya hp1yb hm_d.1
        hm_d.2
      have hm_dt : Bmem dtFac
          (Spair_twoPt b.alR (qs0 ^ 2) (1 - y ^ 2) +
            2 * b.lamR * D_twoPt (qs0 ^ 2) (1 - y ^ 2) dm.mid) := by
        rw [← hdtFac_eq]
        exact Bmem_add (hbox_spIv (qs0 ^ 2) (1 - y ^ 2) hp0qa hp0qb hp1ya hp1yb)
          (Bmem_mul (Bmem_mul Bmem_two (Bmem_RatPair_toB b.lam)) hm_D)
      have hm_2ms : Bmem twoMuS2Sh
          (2 * b.muR * ((s_real dm.mid) ^ 2 * sh_twoPt (qs0 ^ 2) (1 - y ^ 2))) := by
        rw [← h2ms_eq]
        exact Bmem_mul (Bmem_mul Bmem_two (Bmem_RatPair_toB b.mu))
          (Bmem_mul (Bmem_sq (hbox_sIv dm.mid hm_d.1 hm_d.2))
            (hbox_shIv (qs0 ^ 2) (1 - y ^ 2) hp0qa hp0qb hp1ya hp1yb))
      exact Bmem_sub (Bmem_add (Bmem_mul hm_dt hm_dDDsv) (Bmem_mul hm_D hm_dSpv))
        (Bmem_mul hm_2ms hm_dshv))
  exact h2d.trans (mul_le_mul_of_nonneg_left hhsv_bd hMv_nn)

private theorem noiseCoordinateMeanValue (b : BandSpec) (s0a s0b sva svb da db : B)
    (qs0 qsv qd : ℝ)
    (hSub : ExactSubBox B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall
      b.dHi.toB.upperBall s0a s0b sva svb da db qs0 qsv qd) (hdb_lt16 : db.mid < 1 / 16)
    (hqs0_lo : s0a.mid ≤ qs0) (hqs0_hi : qs0 ≤ s0b.mid) (hqsv_lo : sva.mid ≤ qsv)
    (hqsv_hi : qsv ≤ svb.mid) (hqd_lo : da.mid ≤ qd) (hqd_hi : qd ≤ db.mid)
    (hda_pos : 0 < da.mid) :
    let dm : B := da.midPt db;
    ∀ (_hm_d : da.mid ≤ (da.midPt db).mid ∧ (da.midPt db).mid ≤ db.mid),
    let p0a : B := s0a.sq.lowerBall;
    let p0b : B := s0b.sq.upperBall;
    let va : B := sva.sq.lowerBall;
    let vb : B := svb.sq.upperBall;
    let p1a : B := (B.one.sub vb).lowerBall;
    let p1b : B := (B.one.sub va).upperBall;
    ∀ (pdLoIn : B),
    ∀ (pdHiIn : B),
    ∀ (p1dLoIn : B),
    ∀ (p1dHiIn : B),
    ∀ (gpPd : B),
    ∀ (gpP1d : B),
    ∀ (dIv : B),
    ∀ (dBigIv : B),
    ∀ (zIv : B),
    ∀ (dDDd : B),
    ∀ (spIv : B),
    ∀ (shIv : B),
    ∀ (sIv : B),
    ∀ (sPrimeIv : B),
    ∀ (dtFac : B),
    ∀ (dPDd : B),
    ∀ (_hdIv_eq : da.hull db = dIv),
    ∀ (_hzIv_eq : (p1a.sub p0b).hull (p1b.sub p0a) = zIv),
    ∀ (_hdDDd_eq : (zIv.mul (gpPd.sub gpP1d)).div B.two = dDDd),
    ∀ (_hsPr_eq : (B.one.div dIv.sqrt).sub (B.one.div (B.one.sub dIv).sqrt) = sPrimeIv),
    ∀ (_hdtFac_eq : spIv.add ((B.two.mul b.lam.toB).mul dBigIv) = dtFac),
    ∀ (_hdPDd_eq : (dtFac.mul dDDd).sub
        ((B.two.mul b.mu.toB).mul ((sIv.mul sPrimeIv).mul shIv.sq)) =
      dPDd),
    let p0a_val : ℝ := s0a.sq.lbOf;
    let p0b_val : ℝ := s0b.sq.ubOf;
    let va_val : ℝ := sva.sq.lbOf;
    let p1a_val : ℝ := (B.one.sub vb).lbOf;
    ∀ (_hmem_p0a : Bmem p0a p0a_val),
    ∀ (_hmem_p0b : Bmem p0b p0b_val),
    ∀ (_hmem_p1a : Bmem p1a p1a_val),
    let p1b_val : ℝ := 1 - va_val;
    ∀ (_hmem_p1b : Bmem p1b p1b_val),
    ∀ (_hqs0_nn : 0 ≤ qs0),
    ∀ (_hqsv_nn : 0 ≤ qsv),
    ∀ (_hqp01_lt : qs0 ^ 2 < 1 - qsv ^ 2),
    let pdLo_val : ℝ := pdLoIn.lbOf;
    let pdHi_val : ℝ := pdHiIn.ubOf;
    let p1dLo_val : ℝ := p1dLoIn.lbOf;
    let p1dHi_val : ℝ := p1dHiIn.ubOf;
    ∀ (_hpdLo_pos : 0 < pdLo_val),
    ∀ (_hp1dHi_lt1 : p1dHi_val < 1),
    ∀ (_hbox_p0 : ∀ (x0 : ℝ),
      s0a.mid ≤ x0 → x0 ≤ s0b.mid → p0a_val ≤ x0 ^ 2 ∧ x0 ^ 2 ≤ p0b_val),
    ∀ (_hbox_p1 : ∀ (xv : ℝ),
      sva.mid ≤ xv →
        xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val),
    ∀ (_hbox_q0 : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid →
                  pdLo_val ≤ u0 + ud * (u1 - u0) ∧
                    u0 + ud * (u1 - u0) ≤ pdHi_val),
    ∀ (_hbox_q1 : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid →
                  p1dLo_val ≤ u1 - ud * (u1 - u0) ∧
                    u1 - ud * (u1 - u0) ≤ p1dHi_val),
    ∀ (_hbox_dBig : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud → ud ≤ db.mid → Bmem dBigIv (D_twoPt u0 u1 ud)),
    ∀ (_hbox_sIv : ∀ (ud : ℝ), da.mid ≤ ud → ud ≤ db.mid → Bmem sIv (s_real ud)),
    ∀ (_hbox_spIv : ∀ (u0 u1 : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 → u1 ≤ p1b_val → Bmem spIv (Spair_twoPt b.alR u0 u1)),
    ∀ (_hbox_shIv : ∀ (u0 u1 : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 → u1 ≤ p1b_val → Bmem shIv (sh_twoPt u0 u1)),
    ∀ (_hbox_gpPd : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid → Bmem gpPd (G_deriv1 (u0 + ud * (u1 - u0)))),
    ∀ (_hbox_gpP1d : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid → Bmem gpP1d (G_deriv1 (u1 - ud * (u1 - u0)))),
    ∀ (Md : ℝ),
    ∀ (_hMd_nn : 0 ≤ Md),
    ∀ (_hMd_bd : ∀ (x : ℝ), Bmem dPDd x → |x| ≤ Md),
    ∀ (hd_val : ℝ),
    ∀ (_hhd_bd : |qd - dm.mid| ≤ hd_val),
    |P3_smooth b.alR b.muR b.lamR qs0 qsv qd -
          P3_smooth b.alR b.muR b.lamR qs0 qsv dm.mid| ≤
      Md * hd_val := by
  intro dm hm_d p0a p0b va vb p1a p1b pdLoIn pdHiIn p1dLoIn p1dHiIn gpPd gpP1d dIv dBigIv zIv dDDd
    spIv shIv sIv sPrimeIv dtFac dPDd hdIv_eq hzIv_eq hdDDd_eq hsPr_eq hdtFac_eq hdPDd_eq p0a_val
    p0b_val va_val p1a_val hmem_p0a hmem_p0b hmem_p1a p1b_val hmem_p1b hqs0_nn hqsv_nn hqp01_lt
    pdLo_val pdHi_val p1dLo_val p1dHi_val hpdLo_pos hp1dHi_lt1 hbox_p0 hbox_p1 hbox_q0 hbox_q1
    hbox_dBig hbox_sIv hbox_spIv hbox_shIv hbox_gpPd hbox_gpP1d Md hMd_nn hMd_bd hd_val hhd_bd
  obtain ⟨hp0qa, hp0qb⟩ := hbox_p0 qs0 hqs0_lo hqs0_hi
  obtain ⟨hp1qa, hp1qb⟩ := hbox_p1 qsv hqsv_lo hqsv_hi
  have h3d := P3_mvt_d (al := b.alR) (mu := b.muR) (lam := b.lamR)
    hqs0_nn hqsv_nn hqp01_lt hda_pos (by linarith only [hdb_lt16])
    (fun w hw => lt_of_lt_of_le hpdLo_pos
      (hbox_q0 (qs0 ^ 2) (1 - qsv ^ 2) w hp0qa hp0qb hp1qa hp1qb hw.1.le hw.2.le).1)
    (fun w hw => lt_of_le_of_lt
      (hbox_q1 (qs0 ^ 2) (1 - qsv ^ 2) w hp0qa hp0qb hp1qa hp1qb hw.1.le hw.2.le).2
        hp1dHi_lt1)
    hMd_nn hm_d ⟨hqd_lo, hqd_hi⟩
    (fun w hw => by
      apply hMd_bd; rw [← hdPDd_eq]
      have hm_w : Bmem dIv w := by
        rw [← hdIv_eq]
        exact Bmem_hull hSub.ex_x2.bmem_mid hSub.ex_y2.bmem_mid
          ⟨(min_le_left _ _).trans hw.1.le, hw.2.le.trans (le_max_right _ _)⟩
      have hm_z : Bmem zIv (1 - qsv ^ 2 - qs0 ^ 2) := by
        rw [← hzIv_eq]
        exact Bmem_hull (Bmem_sub hmem_p1a hmem_p0b) (Bmem_sub hmem_p1b hmem_p0a)
          ⟨(min_le_left _ _).trans (by linarith only [hp0qb, hp1qa]),
           le_trans (by linarith only [hp0qa, hp1qb]) (le_max_right _ _)⟩
      have hm_dDDd : Bmem dDDd
          (((1 - qsv ^ 2 - qs0 ^ 2) *
            (G_deriv1 (qs0 ^ 2 + w * (1 - qsv ^ 2 - qs0 ^ 2)) -
             G_deriv1 (1 - qsv ^ 2 - w * (1 - qsv ^ 2 - qs0 ^ 2)))) / 2) := by
        rw [← hdDDd_eq]
        exact Bmem_div
          (Bmem_mul hm_z
            (Bmem_sub
              (hbox_gpPd (qs0 ^ 2) (1 - qsv ^ 2) w hp0qa hp0qb hp1qa hp1qb hw.1.le hw.2.le)
              (hbox_gpP1d (qs0 ^ 2) (1 - qsv ^ 2) w hp0qa hp0qb hp1qa hp1qb hw.1.le hw.2.le)))
          Bmem_two
      have hm_sPr : Bmem sPrimeIv (1 / Real.sqrt w - 1 / Real.sqrt (1 - w)) := by
        rw [← hsPr_eq]
        exact Bmem_sub (Bmem_div Bmem_one (Bmem_sqrt hm_w))
          (Bmem_div Bmem_one (Bmem_sqrt (Bmem_sub Bmem_one hm_w)))
      have hm_D := hbox_dBig (qs0 ^ 2) (1 - qsv ^ 2) w hp0qa hp0qb hp1qa hp1qb hw.1.le hw.2.le
      have hm_dt : Bmem dtFac
          (Spair_twoPt b.alR (qs0 ^ 2) (1 - qsv ^ 2) +
            2 * b.lamR * D_twoPt (qs0 ^ 2) (1 - qsv ^ 2) w) := by
        rw [← hdtFac_eq]
        exact Bmem_add (hbox_spIv (qs0 ^ 2) (1 - qsv ^ 2) hp0qa hp0qb hp1qa hp1qb)
          (Bmem_mul (Bmem_mul Bmem_two (Bmem_RatPair_toB b.lam)) hm_D)
      exact Bmem_sub (Bmem_mul hm_dt hm_dDDd)
        (Bmem_mul (Bmem_mul Bmem_two (Bmem_RatPair_toB b.mu))
          (Bmem_mul (Bmem_mul (hbox_sIv w hw.1.le hw.2.le) hm_sPr)
            (Bmem_sq (hbox_shIv (qs0 ^ 2) (1 - qsv ^ 2) hp0qa hp0qb hp1qa hp1qb)))))
  exact h3d.trans (mul_le_mul_of_nonneg_left hhd_bd hMd_nn)

private theorem smoothLeafCenteredEstimate (b : BandSpec) (s0a s0b sva svb da db : B)
    (qs0 qsv qd : ℝ)
    (hSub : ExactSubBox B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall
      b.dHi.toB.upperBall s0a s0b sva svb da db qs0 qsv qd) (hs0a_nn : 0 ≤ s0a.mid)
    (hsva_nn : 0 ≤ sva.mid) (hsvb_hi : svb.mid ≤ 1 / 16) (hdb_lt16 : db.mid < 1 / 16)
    (hqs0_lo : s0a.mid ≤ qs0) (hqs0_hi : qs0 ≤ s0b.mid) (hqsv_lo : sva.mid ≤ qsv)
    (hqsv_hi : qsv ≤ svb.mid) (hqd_lo : da.mid ≤ qd) (hqd_hi : qd ≤ db.mid)
    (hda_pos : 0 < da.mid) (hdb_half : db.mid ≤ 1 / 2)
    (hm_s0 : s0a.mid ≤ (s0a.midPt s0b).mid ∧ (s0a.midPt s0b).mid ≤ s0b.mid)
    (hm_sv : sva.mid ≤ (sva.midPt svb).mid ∧ (sva.midPt svb).mid ≤ svb.mid)
    (hm_d : da.mid ≤ (da.midPt db).mid ∧ (da.midPt db).mid ≤ db.mid)
    (hs0 hsv hdB pmVal pdLoIn pdHiIn p1dLoIn p1dHiIn gpPd gpP1d gp0 gpv s0Iv svIv dIv dBigIv
      dg0Ds0 dg1Dsv dDDs0 dDDsv zIv dDDd dSpDs0 dSpDsv dshDs0 dshDsv spIv shIv sIv sPrimeIv dtFac
      twoMuS2Sh dPDs0 dPDsv dPDd rad : B) (hLeaf : (pmVal.lowerBall.sub rad).pos = true)
    (hpmPosB : pmVal.pos = true) (hs0Iv_eq : s0a.hull s0b = s0Iv)
    (hsvIv_eq : sva.hull svb = svIv) (hdIv_eq : da.hull db = dIv)
    (hdg0_eq : (B.two.mul s0Iv).mul gp0 = dg0Ds0)
    (hdg1_eq : (B.four.mul (B.one.sub (svIv.div (B.one.sub svIv.sq).sqrt))).sub
        ((B.two.mul svIv).mul gpv) =
      dg1Dsv)
    (hdDDs0_eq : s0Iv.mul ((((B.one.sub dIv).mul gpPd).add (dIv.mul gpP1d)).sub gp0) =
      dDDs0)
    (hdDDsv_eq : (svIv.neg.mul ((dIv.mul gpPd).add ((B.one.sub dIv).mul gpP1d))).sub
        (dg1Dsv.div B.two) =
      dDDsv) (hdDDd_eq : (zIv.mul (gpPd.sub gpP1d)).div B.two = dDDd)
    (hdSp0_eq : (B.one.sub b.al.toB).mul dg0Ds0 = dSpDs0)
    (hdSpv_eq : b.al.toB.mul dg1Dsv = dSpDsv)
    (hdsh0_eq : (B.two.neg.mul s0Iv).mul (B.one.sub (gp0.div fourL)) = dshDs0)
    (hdshv_eq : (B.two.neg.mul svIv).sub (dg1Dsv.div fourL) = dshDsv)
    (hsPr_eq : (B.one.div dIv.sqrt).sub (B.one.div (B.one.sub dIv).sqrt) = sPrimeIv)
    (hdtFac_eq : spIv.add ((B.two.mul b.lam.toB).mul dBigIv) = dtFac)
    (h2ms_eq : (B.two.mul b.mu.toB).mul (sIv.sq.mul shIv) = twoMuS2Sh)
    (hdPDs0_eq : ((dtFac.mul dDDs0).add (dBigIv.mul dSpDs0)).sub (twoMuS2Sh.mul dshDs0) =
      dPDs0)
    (hdPDsv_eq : ((dtFac.mul dDDsv).add (dBigIv.mul dSpDsv)).sub (twoMuS2Sh.mul dshDsv) =
      dPDsv)
    (hdPDd_eq : (dtFac.mul dDDd).sub
        ((B.two.mul b.mu.toB).mul ((sIv.mul sPrimeIv).mul shIv.sq)) =
      dPDd)
    (hrad_eq : (dPDs0.absMax.mul hs0).add
        ((dPDsv.absMax.mul hsv).add (dPDd.absMax.mul hdB)) =
      rad) (hdPDs0_ok : dPDs0.ok = true) (hdPDsv_ok : dPDsv.ok = true)
    (hdPDd_ok : dPDd.ok = true) (hs0b2_lt_1msvb2 : s0b.mid ^ 2 < 1 - svb.mid ^ 2)
    (hqs0_nn : 0 ≤ qs0) (hqsv_nn : 0 ≤ qsv) (hqs0_sq_le : qs0 ^ 2 ≤ s0b.mid ^ 2)
    (hqp01_lt : qs0 ^ 2 < 1 - qsv ^ 2) :
    let s0m : B := s0a.midPt s0b;
    let svm : B := sva.midPt svb;
    let dm : B := da.midPt db;
    let p0a : B := s0a.sq.lowerBall;
    let p0b : B := s0b.sq.upperBall;
    let va : B := sva.sq.lowerBall;
    let vb : B := svb.sq.upperBall;
    let p1a : B := (B.one.sub vb).lowerBall;
    let p1b : B := (B.one.sub va).upperBall;
    let p0a_val : ℝ := s0a.sq.lbOf;
    let p0b_val : ℝ := s0b.sq.ubOf;
    let va_val : ℝ := sva.sq.lbOf;
    let vb_val : ℝ := svb.sq.ubOf;
    let p1a_val : ℝ := (B.one.sub vb).lbOf;
    let p1b_val : ℝ := 1 - va_val;
    let pdLo_val : ℝ := pdLoIn.lbOf;
    let pdHi_val : ℝ := pdHiIn.ubOf;
    let p1dLo_val : ℝ := p1dLoIn.lbOf;
    let p1dHi_val : ℝ := p1dHiIn.ubOf;
    ∀ (_hex_s0m : BExact s0m),
    ∀ (_hex_svm : BExact svm),
    ∀ (_hex_dm : BExact dm),
    ∀ (_hhs0_eq : (s0b.sub s0m).upperBall.max (s0m.sub s0a).upperBall = hs0),
    ∀ (_hhsv_eq : (svb.sub svm).upperBall.max (svm.sub sva).upperBall = hsv),
    ∀ (_hhd_eq : (db.sub dm).upperBall.max (dm.sub da).upperBall = hdB),
    ∀ (_hpmVal_eq : ((((((GArb (s0m.sq.add (dm.mul ((B.one.sub svm.sq).sub s0m.sq)))).add
                            (GArb
                              ((B.one.sub svm.sq).sub
                                (dm.mul
                                  ((B.one.sub svm.sq).sub s0m.sq))))).sub
                        (GArb s0m.sq)).sub
                    (GArb (B.one.sub svm.sq))).div
                B.two).mul
            (((b.al.toB.mul (GArb (B.one.sub svm.sq))).add
                  ((B.one.sub b.al.toB).mul (GArb s0m.sq))).add
              (b.lam.toB.mul
                (((((GArb
                                  (s0m.sq.add
                                    (dm.mul
                                      ((B.one.sub svm.sq).sub s0m.sq)))).add
                              (GArb
                                ((B.one.sub svm.sq).sub
                                  (dm.mul
                                    ((B.one.sub svm.sq).sub s0m.sq))))).sub
                          (GArb s0m.sq)).sub
                      (GArb (B.one.sub svm.sq))).div
                  B.two)))).sub
        (b.mu.toB.mul
          ((sArb dm).sq.mul
            (((B.one.sub svm.sq).sub
                    ((GArb (B.one.sub svm.sq)).div fourL)).sub
                (s0m.sq.sub ((GArb s0m.sq).div fourL))).sq)) =
      pmVal),
    ∀ (_hgp0_eq : GDerivSafe p0a p0b = gp0),
    ∀ (_hgpv_eq : GDerivSafe va vb = gpv),
    ∀ (_hzIv_eq : (p1a.sub p0b).hull (p1b.sub p0a) = zIv),
    ∀ (_hp0a_nn : 0 ≤ p0a_val),
    ∀ (_hva_nn : 0 ≤ va_val),
    ∀ (_hmem_p0a : Bmem p0a p0a_val),
    ∀ (_hmem_p0b : Bmem p0b p0b_val),
    ∀ (_hmem_va : Bmem va va_val),
    ∀ (_hmem_vb : Bmem vb vb_val),
    ∀ (_hmem_p1a : Bmem p1a p1a_val),
    ∀ (_hp0b_lt_p1a : p0b_val < p1a_val),
    ∀ (_hmem_p1b : Bmem p1b p1b_val),
    ∀ (_hp1b_le1 : p1b_val ≤ 1),
    ∀ (_hp0b_nn : 0 ≤ p0b_val),
    ∀ (_hp0b_lt1 : p0b_val < 1),
    ∀ (_hvb_lt1 : vb_val < 1),
    ∀ (_hpdLo_pos : 0 < pdLo_val),
    ∀ (_hp1dHi_lt1 : p1dHi_val < 1),
    ∀ (_hpdHi_lt1 : pdHi_val < 1),
    ∀ (_hp1dLo_nn : 0 ≤ p1dLo_val),
    ∀ (_hbox_p0 : ∀ (x0 : ℝ),
      s0a.mid ≤ x0 → x0 ≤ s0b.mid → p0a_val ≤ x0 ^ 2 ∧ x0 ^ 2 ≤ p0b_val),
    ∀ (_hbox_v : ∀ (xv : ℝ),
      sva.mid ≤ xv → xv ≤ svb.mid → va_val ≤ xv ^ 2 ∧ xv ^ 2 ≤ vb_val),
    ∀ (_hbox_p1 : ∀ (xv : ℝ),
      sva.mid ≤ xv →
        xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val),
    ∀ (_hbox_q0 : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid →
                  pdLo_val ≤ u0 + ud * (u1 - u0) ∧
                    u0 + ud * (u1 - u0) ≤ pdHi_val),
    ∀ (_hbox_q1 : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid →
                  p1dLo_val ≤ u1 - ud * (u1 - u0) ∧
                    u1 - ud * (u1 - u0) ≤ p1dHi_val),
    ∀ (_hbox_dBig : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud → ud ≤ db.mid → Bmem dBigIv (D_twoPt u0 u1 ud)),
    ∀ (_hbox_sIv : ∀ (ud : ℝ), da.mid ≤ ud → ud ≤ db.mid → Bmem sIv (s_real ud)),
    ∀ (_hbox_spIv : ∀ (u0 u1 : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 → u1 ≤ p1b_val → Bmem spIv (Spair_twoPt b.alR u0 u1)),
    ∀ (_hbox_shIv : ∀ (u0 u1 : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 → u1 ≤ p1b_val → Bmem shIv (sh_twoPt u0 u1)),
    ∀ (_hbox_gpPd : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid → Bmem gpPd (G_deriv1 (u0 + ud * (u1 - u0)))),
    ∀ (_hbox_gpP1d : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 →
        u0 ≤ p0b_val →
          p1a_val ≤ u1 →
            u1 ≤ p1b_val →
              da.mid ≤ ud →
                ud ≤ db.mid → Bmem gpP1d (G_deriv1 (u1 - ud * (u1 - u0)))),
    b.muR * s_real qd ^ 2 * sh_twoPt (qs0 ^ 2) (1 - qsv ^ 2) ^ 2 ≤
      D_twoPt (qs0 ^ 2) (1 - qsv ^ 2) qd *
        (Spair_twoPt b.alR (qs0 ^ 2) (1 - qsv ^ 2) +
          b.lamR * D_twoPt (qs0 ^ 2) (1 - qsv ^ 2) qd) := by
  intro s0m svm dm p0a p0b va vb p1a p1b p0a_val p0b_val va_val vb_val p1a_val p1b_val pdLo_val
    pdHi_val p1dLo_val p1dHi_val hex_s0m hex_svm hex_dm hhs0_eq hhsv_eq hhd_eq hpmVal_eq hgp0_eq
    hgpv_eq hzIv_eq hp0a_nn hva_nn hmem_p0a hmem_p0b hmem_va hmem_vb hmem_p1a hp0b_lt_p1a hmem_p1b
    hp1b_le1 hp0b_nn hp0b_lt1 hvb_lt1 hpdLo_pos hp1dHi_lt1 hpdHi_lt1 hp1dLo_nn hbox_p0 hbox_v
    hbox_p1 hbox_q0 hbox_q1 hbox_dBig hbox_sIv hbox_spIv hbox_shIv hbox_gpPd hbox_gpP1d
  -- Extract opaque derivative-magnitude bounds `M0`, `Mv`, `Md` and halfwidths
  obtain ⟨M0, hmem_M0, hM0_nn, hM0_bd⟩ := exists_absMax_bound hdPDs0_ok
  obtain ⟨Mv, hmem_Mv, hMv_nn, hMv_bd⟩ := exists_absMax_bound hdPDsv_ok
  obtain ⟨Md, hmem_Md, hMd_nn, hMd_bd⟩ := exists_absMax_bound hdPDd_ok
  obtain ⟨hs0_val, hmem_hs0', hhs0_bd⟩ :=
    halfwidth_bound hSub.ex_x0 hex_s0m hSub.ex_y0 ⟨hqs0_lo, hqs0_hi⟩
  obtain ⟨hsv_val, hmem_hsv', hhsv_bd⟩ :=
    halfwidth_bound hSub.ex_x1 hex_svm hSub.ex_y1 ⟨hqsv_lo, hqsv_hi⟩
  obtain ⟨hd_val, hmem_hd', hhd_bd⟩ :=
    halfwidth_bound hSub.ex_x2 hex_dm hSub.ex_y2 ⟨hqd_lo, hqd_hi⟩
  rw [hhs0_eq] at hmem_hs0'
  rw [hhsv_eq] at hmem_hsv'
  rw [hhd_eq] at hmem_hd'
  -- Step 1: MVT along `s0` from `s0m.mid` to `qs0` at `(svm.mid, dm.mid)`
  have hstep1 : |P3_smooth b.alR b.muR b.lamR qs0 svm.mid dm.mid -
                 P3_smooth b.alR b.muR b.lamR s0m.mid svm.mid dm.mid| ≤ M0 * hs0_val := by
    exact firstCoordinateMeanValue b s0a s0b sva svb da db qs0 qsv qd hSub hs0a_nn hsva_nn
      hdb_lt16 hqs0_lo hqs0_hi hda_pos hm_s0 hm_sv hm_d gpPd gpP1d gp0 s0Iv dIv dBigIv dg0Ds0
      dDDs0 dSpDs0 dshDs0 spIv shIv sIv dtFac twoMuS2Sh dPDs0 hgp0_eq hs0Iv_eq hdIv_eq hdg0_eq
      hdDDs0_eq hdSp0_eq hdsh0_eq hdtFac_eq h2ms_eq hdPDs0_eq hp0a_nn hmem_p0a hmem_p0b
      hs0b2_lt_1msvb2 hp0b_lt1 hbox_p0 hbox_p1 hbox_dBig hbox_sIv hbox_spIv hbox_shIv hbox_gpPd
      hbox_gpP1d M0 hM0_nn hM0_bd hs0_val hhs0_bd
  -- Step 2: MVT along `sv` from `svm.mid` to `qsv` at `(qs0, dm.mid)`
  have hstep2 : |P3_smooth b.alR b.muR b.lamR qs0 qsv dm.mid -
                 P3_smooth b.alR b.muR b.lamR qs0 svm.mid dm.mid| ≤ Mv * hsv_val := by
    exact secondCoordinateMeanValue b s0a s0b sva svb da db qs0 qsv qd hSub hsva_nn hsvb_hi
      hdb_lt16 hqs0_lo hqs0_hi hqsv_lo hqsv_hi hda_pos hm_sv hm_d gpPd gpP1d gpv svIv dIv
      dBigIv dg1Dsv dDDsv dSpDsv dshDsv spIv shIv sIv dtFac twoMuS2Sh dPDsv hgpv_eq hsvIv_eq
      hdIv_eq hdg1_eq hdDDsv_eq hdSpv_eq hdshv_eq hdtFac_eq h2ms_eq hdPDsv_eq hva_nn hmem_va
      hmem_vb hs0b2_lt_1msvb2 hvb_lt1 hqs0_nn hqs0_sq_le hbox_p0 hbox_v hbox_p1 hbox_dBig
      hbox_sIv hbox_spIv hbox_shIv hbox_gpPd hbox_gpP1d Mv hMv_nn hMv_bd hsv_val hhsv_bd
  -- Step 3: MVT along `d` from `dm.mid` to `qd` at `(qs0, qsv)`
  have hstep3 : |P3_smooth b.alR b.muR b.lamR qs0 qsv qd -
                 P3_smooth b.alR b.muR b.lamR qs0 qsv dm.mid| ≤ Md * hd_val := by
    exact noiseCoordinateMeanValue b s0a s0b sva svb da db qs0 qsv qd hSub hdb_lt16 hqs0_lo
      hqs0_hi hqsv_lo hqsv_hi hqd_lo hqd_hi hda_pos hm_d pdLoIn pdHiIn p1dLoIn p1dHiIn gpPd
      gpP1d dIv dBigIv zIv dDDd spIv shIv sIv sPrimeIv dtFac dPDd hdIv_eq hzIv_eq hdDDd_eq
      hsPr_eq hdtFac_eq hdPDd_eq hmem_p0a hmem_p0b hmem_p1a hmem_p1b hqs0_nn hqsv_nn hqp01_lt
      hpdLo_pos hp1dHi_lt1 hbox_p0 hbox_p1 hbox_q0 hbox_q1 hbox_dBig hbox_sIv hbox_spIv
      hbox_shIv hbox_gpPd hbox_gpP1d Md hMd_nn hMd_bd hd_val hhd_bd
  -- Center value `pmVal` enclosure and final combination with `B.pos pLo`
  have hmem_pmVal : Bmem pmVal (P3_smooth b.alR b.muR b.lamR s0m.mid svm.mid dm.mid) := by
    rw [← hpmVal_eq]; unfold P3_smooth D_twoPt Spair_twoPt sh_twoPt fSh_real; rw [mul_assoc
      b.muR]
    obtain ⟨hp0ma, hp0mb⟩ := hbox_p0 s0m.mid hm_s0.1 hm_s0.2
    obtain ⟨hp1ma, hp1mb⟩ := hbox_p1 svm.mid hm_sv.1 hm_sv.2
    have hq0m := hbox_q0 (s0m.mid ^ 2) (1 - svm.mid ^ 2) dm.mid hp0ma hp0mb hp1ma hp1mb hm_d.1
      hm_d.2
    have hq1m := hbox_q1 (s0m.mid ^ 2) (1 - svm.mid ^ 2) dm.mid hp0ma hp0mb hp1ma hp1mb hm_d.1
      hm_d.2
    have hm_p0m : Bmem (B.sq s0m) (s0m.mid ^ 2) := Bmem_sq hex_s0m.bmem_mid
    have hm_p1m : Bmem (B.sub B.one (B.sq svm)) (1 - svm.mid ^ 2) :=
      Bmem_sub Bmem_one (Bmem_sq hex_svm.bmem_mid)
    have hm_zm : Bmem (B.sub (B.sub B.one (B.sq svm)) (B.sq s0m))
        (1 - svm.mid ^ 2 - s0m.mid ^ 2) := Bmem_sub hm_p1m hm_p0m
    have hm_g0m : Bmem (GArb (B.sq s0m)) (G_kern (s0m.mid ^ 2)) :=
      Bmem_GArb hm_p0m (sq_nonneg _) (hp0mb.trans hp0b_lt1.le)
    have hm_g1m : Bmem (GArb (B.sub B.one (B.sq svm))) (G_kern (1 - svm.mid ^ 2)) :=
      Bmem_GArb hm_p1m ((hp0b_nn.trans hp0b_lt_p1a.le).trans hp1ma) (hp1mb.trans hp1b_le1)
    have hm_dmVal := Bmem_div
      (Bmem_sub (Bmem_sub (Bmem_add
        (Bmem_GArb (Bmem_add hm_p0m (Bmem_mul hex_dm.bmem_mid hm_zm))
          (hpdLo_pos.le.trans hq0m.1) (hq0m.2.trans hpdHi_lt1.le))
        (Bmem_GArb (Bmem_sub hm_p1m (Bmem_mul hex_dm.bmem_mid hm_zm))
          (hp1dLo_nn.trans hq1m.1) (hq1m.2.trans hp1dHi_lt1.le)))
        hm_g0m) hm_g1m)
      Bmem_two
    have hm_spm := Bmem_add (Bmem_mul (Bmem_RatPair_toB b.al) hm_g1m)
      (Bmem_mul (Bmem_sub Bmem_one (Bmem_RatPair_toB b.al)) hm_g0m)
    have hm_shm := Bmem_sub
      (Bmem_sub hm_p1m (Bmem_div hm_g1m (Bmem_mul Bmem_four Bmem_cL)))
      (Bmem_sub hm_p0m (Bmem_div hm_g0m (Bmem_mul Bmem_four Bmem_cL)))
    have hm_sm := Bmem_sArb hex_dm.bmem_mid (hda_pos.le.trans hm_d.1) (hm_d.2.trans hdb_half)
    exact Bmem_sub (Bmem_mul hm_dmVal (Bmem_add hm_spm (Bmem_mul (Bmem_RatPair_toB b.lam)
      hm_dmVal)))
      (Bmem_mul (Bmem_RatPair_toB b.mu) (Bmem_mul (Bmem_sq hm_sm) (Bmem_sq hm_shm)))
  have hpm_lb : pmVal.lbOf ≤ P3_smooth b.alR b.muR b.lamR s0m.mid svm.mid dm.mid :=
    ((Bin_iff_Icc _ _).mp (hmem_pmVal (B.ok_pos hpmPosB))).1
  set rad_val := M0 * hs0_val + (Mv * hsv_val + Md * hd_val)
  have hmem_rad : Bmem rad rad_val := by
    rw [← hrad_eq]; dsimp only [rad_val]
    exact Bmem_add (Bmem_mul hmem_M0 hmem_hs0')
      (Bmem_add (Bmem_mul hmem_Mv hmem_hsv') (Bmem_mul hmem_Md hmem_hd'))
  have hpLo_pos : 0 < pmVal.lbOf - rad_val :=
    B.pos_sound hLeaf (Bmem_sub (Bmem_lowerBall_lbOf pmVal) hmem_rad)
  have hl1 := (abs_le.mp hstep1).1
  have hl2 := (abs_le.mp hstep2).1
  have hl3 := (abs_le.mp hstep3).1
  have hP_pos : 0 < P3_smooth b.alR b.muR b.lamR qs0 qsv qd := by
    dsimp only [rad_val] at hpLo_pos
    linarith only [hpLo_pos, hpm_lb, hl1, hl2, hl3]
  unfold P3_smooth at hP_pos
  linarith only [hP_pos]

private theorem smoothLeafDerivativeComparison
    (b : BandSpec)
    (s0a : B)
    (s0b : B)
    (sva : B)
    (svb : B)
    (da : B)
    (db : B)
    (qs0 : ℝ)
    (qsv : ℝ)
    (qd : ℝ)
    (hSub : ExactSubBox B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall
      b.dHi.toB.upperBall s0a s0b sva svb da db qs0 qsv qd)
    (hs0a_nn : 0 ≤ s0a.mid)
    (hsva_nn : 0 ≤ sva.mid)
    (hsvb_hi : svb.mid ≤ 1 / 16)
    (hdb_lt16 : db.mid < 1 / 16)
    (hqs0_lo : s0a.mid ≤ qs0)
    (hqs0_hi : qs0 ≤ s0b.mid)
    (hqsv_lo : sva.mid ≤ qsv)
    (hqsv_hi : qsv ≤ svb.mid)
    (hqd_lo : da.mid ≤ qd)
    (hqd_hi : qd ≤ db.mid)
    (hda_pos : 0 < da.mid)
    (hdb_half : db.mid ≤ 1 / 2)
    (hex_s0m :
      let s0m : B := s0a.midPt s0b;
      BExact s0m)
    (hex_svm :
      let svm : B := sva.midPt svb;
      BExact svm)
    (hex_dm :
      let dm : B := da.midPt db;
      BExact dm)
    (hm_s0 : s0a.mid ≤ (s0a.midPt s0b).mid ∧ (s0a.midPt s0b).mid ≤ s0b.mid)
    (hm_sv : sva.mid ≤ (sva.midPt svb).mid ∧ (sva.midPt svb).mid ≤ svb.mid)
    (hm_d : da.mid ≤ (da.midPt db).mid ∧ (da.midPt db).mid ≤ db.mid)
    (hs0 : B)
    (hsv : B)
    (hdB : B)
    (pmVal : B)
    (dLoInner : B)
    (dHiInner : B)
    (pdLoIn : B)
    (pdHiIn : B)
    (p1dLoIn : B)
    (p1dHiIn : B)
    (gpPd : B)
    (gpP1d : B)
    (gp0 : B)
    (gpv : B)
    (s0Iv : B)
    (svIv : B)
    (dIv : B)
    (dBigIv : B)
    (dg0Ds0 : B)
    (dg1Dsv : B)
    (dDDs0 : B)
    (dDDsv : B)
    (zIv : B)
    (dDDd : B)
    (dSpDs0 : B)
    (dSpDsv : B)
    (dshDs0 : B)
    (dshDsv : B)
    (spIv : B)
    (shIv : B)
    (sIv : B)
    (sPrimeIv : B)
    (dtFac : B)
    (twoMuS2Sh : B)
    (dPDs0 : B)
    (dPDsv : B)
    (dPDd : B)
    (rad : B)
    (hLeaf : (pmVal.lowerBall.sub rad).pos = true)
    (hpmPosB : pmVal.pos = true)
    (hhs0_eq :
      let s0m : B := s0a.midPt s0b;
      (s0b.sub s0m).upperBall.max (s0m.sub s0a).upperBall = hs0)
    (hhsv_eq :
      let svm : B := sva.midPt svb;
      (svb.sub svm).upperBall.max (svm.sub sva).upperBall = hsv)
    (hhd_eq :
      let dm : B := da.midPt db;
      (db.sub dm).upperBall.max (dm.sub da).upperBall = hdB)
    (hpmVal_eq :
      let s0m : B := s0a.midPt s0b;
      let svm : B := sva.midPt svb;
      let dm : B := da.midPt db;
      ((((((GArb (s0m.sq.add (dm.mul ((B.one.sub svm.sq).sub s0m.sq)))).add
                              (GArb
                                ((B.one.sub svm.sq).sub
                                  (dm.mul
                                    ((B.one.sub svm.sq).sub s0m.sq))))).sub
                          (GArb s0m.sq)).sub
                      (GArb (B.one.sub svm.sq))).div
                  B.two).mul
              (((b.al.toB.mul (GArb (B.one.sub svm.sq))).add
                    ((B.one.sub b.al.toB).mul (GArb s0m.sq))).add
                (b.lam.toB.mul
                  (((((GArb
                                    (s0m.sq.add
                                      (dm.mul
                                        ((B.one.sub svm.sq).sub s0m.sq)))).add
                                (GArb
                                  ((B.one.sub svm.sq).sub
                                    (dm.mul
                                      ((B.one.sub svm.sq).sub s0m.sq))))).sub
                            (GArb s0m.sq)).sub
                        (GArb (B.one.sub svm.sq))).div
                    B.two)))).sub
          (b.mu.toB.mul
            ((sArb dm).sq.mul
              (((B.one.sub svm.sq).sub
                      ((GArb (B.one.sub svm.sq)).div fourL)).sub
                  (s0m.sq.sub ((GArb s0m.sq).div fourL))).sq)) =
        pmVal)
    (hdLoInner_eq :
      let p0b : B := s0b.sq.upperBall;
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      ((((GArb (p0b.add (da.mul (p1a.sub p0b)))).add
                      (GArb (p1a.sub (da.mul (p1a.sub p0b))))).sub
                  (GArb p0b)).sub
              (GArb p1a)).div
          B.two =
        dLoInner)
    (hdHiInner_eq :
      let p0a : B := s0a.sq.lowerBall;
      let va : B := sva.sq.lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      ((((GArb (p0a.add (db.mul (p1b.sub p0a)))).add
                      (GArb (p1b.sub (db.mul (p1b.sub p0a))))).sub
                  (GArb p0a)).sub
              (GArb p1b)).div
          B.two =
        dHiInner)
    (hgpPd_eq : GDerivSafe pdLoIn.lowerBall pdHiIn.upperBall = gpPd)
    (hgpP1d_eq : GDerivSafe p1dLoIn.lowerBall p1dHiIn.upperBall = gpP1d)
    (hgp0_eq :
      let p0a : B := s0a.sq.lowerBall;
      let p0b : B := s0b.sq.upperBall;
      GDerivSafe p0a p0b = gp0)
    (hgpv_eq :
      let va : B := sva.sq.lowerBall;
      let vb : B := svb.sq.upperBall;
      GDerivSafe va vb = gpv)
    (hs0Iv_eq : s0a.hull s0b = s0Iv)
    (hsvIv_eq : sva.hull svb = svIv)
    (hdIv_eq : da.hull db = dIv)
    (hdBig_eq : dLoInner.lowerBall.hull dHiInner.upperBall = dBigIv)
    (hdg0_eq : (B.two.mul s0Iv).mul gp0 = dg0Ds0)
    (hdg1_eq : (B.four.mul (B.one.sub (svIv.div (B.one.sub svIv.sq).sqrt))).sub
        ((B.two.mul svIv).mul gpv) =
      dg1Dsv)
    (hdDDs0_eq : s0Iv.mul ((((B.one.sub dIv).mul gpPd).add (dIv.mul gpP1d)).sub gp0) =
      dDDs0)
    (hdDDsv_eq : (svIv.neg.mul ((dIv.mul gpPd).add ((B.one.sub dIv).mul gpP1d))).sub
        (dg1Dsv.div B.two) =
      dDDsv)
    (hzIv_eq :
      let p0a : B := s0a.sq.lowerBall;
      let p0b : B := s0b.sq.upperBall;
      let va : B := sva.sq.lowerBall;
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      (p1a.sub p0b).hull (p1b.sub p0a) = zIv)
    (hdDDd_eq : (zIv.mul (gpPd.sub gpP1d)).div B.two = dDDd)
    (hdSp0_eq : (B.one.sub b.al.toB).mul dg0Ds0 = dSpDs0)
    (hdSpv_eq : b.al.toB.mul dg1Dsv = dSpDsv)
    (hdsh0_eq : (B.two.neg.mul s0Iv).mul (B.one.sub (gp0.div fourL)) = dshDs0)
    (hdshv_eq : (B.two.neg.mul svIv).sub (dg1Dsv.div fourL) = dshDsv)
    (hspIv_eq :
      let p0a : B := s0a.sq.lowerBall;
      let p0b : B := s0b.sq.upperBall;
      let va : B := sva.sq.lowerBall;
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      (b.al.toB.mul (GValEncl p1a p1b)).add
          ((B.one.sub b.al.toB).mul (GValEncl p0a p0b)) =
        spIv)
    (hshIv_eq :
      let p0a : B := s0a.sq.lowerBall;
      let p0b : B := s0b.sq.upperBall;
      let va : B := sva.sq.lowerBall;
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      shEnclNonneg p0a p0b p1a p1b = shIv)
    (hsIv_eq : (sArb da).lowerBall.hull (sArb db).upperBall = sIv)
    (hsPr_eq : (B.one.div dIv.sqrt).sub (B.one.div (B.one.sub dIv).sqrt) = sPrimeIv)
    (hdtFac_eq : spIv.add ((B.two.mul b.lam.toB).mul dBigIv) = dtFac)
    (h2ms_eq : (B.two.mul b.mu.toB).mul (sIv.sq.mul shIv) = twoMuS2Sh)
    (hdPDs0_eq : ((dtFac.mul dDDs0).add (dBigIv.mul dSpDs0)).sub (twoMuS2Sh.mul dshDs0) =
      dPDs0)
    (hdPDsv_eq : ((dtFac.mul dDDsv).add (dBigIv.mul dSpDsv)).sub (twoMuS2Sh.mul dshDsv) =
      dPDsv)
    (hdPDd_eq : (dtFac.mul dDDd).sub
        ((B.two.mul b.mu.toB).mul ((sIv.mul sPrimeIv).mul shIv.sq)) =
      dPDd)
    (hrad_eq : (dPDs0.absMax.mul hs0).add
        ((dPDsv.absMax.mul hsv).add (dPDd.absMax.mul hdB)) =
      rad)
    (hdPDs0_ok : dPDs0.ok = true)
    (hdPDsv_ok : dPDsv.ok = true)
    (hdPDd_ok : dPDd.ok = true)
    (hsda_ok : (sArb da).ok = true)
    (hsdb_ok : (sArb db).ok = true)
    (hdLoIn_ok : dLoInner.ok = true)
    (hdHiIn_ok : dHiInner.ok = true)
    (hp0a_nn :
      let p0a_val : ℝ := s0a.sq.lbOf;
      0 ≤ p0a_val)
    (hva_nn :
      let va_val : ℝ := sva.sq.lbOf;
      0 ≤ va_val)
    (hp0a_le_sq :
      let p0a_val : ℝ := s0a.sq.lbOf;
      p0a_val ≤ s0a.mid ^ 2)
    (hp0b_ge_sq :
      let p0b_val : ℝ := s0b.sq.ubOf;
      s0b.mid ^ 2 ≤ p0b_val)
    (hmem_p0a :
      let p0a : B := s0a.sq.lowerBall;
      let p0a_val : ℝ := s0a.sq.lbOf;
      Bmem p0a p0a_val)
    (hmem_p0b :
      let p0b : B := s0b.sq.upperBall;
      let p0b_val : ℝ := s0b.sq.ubOf;
      Bmem p0b p0b_val)
    (hmem_va :
      let va : B := sva.sq.lowerBall;
      let va_val : ℝ := sva.sq.lbOf;
      Bmem va va_val)
    (hmem_vb :
      let vb : B := svb.sq.upperBall;
      let vb_val : ℝ := svb.sq.ubOf;
      Bmem vb vb_val)
    (hmem_p1a :
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      Bmem p1a p1a_val)
    (hp0b_lt_p1a :
      let vb : B := svb.sq.upperBall;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      p0b_val < p1a_val)
    (hmem_p1b :
      let va : B := sva.sq.lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      let va_val : ℝ := sva.sq.lbOf;
      let p1b_val : ℝ := 1 - va_val;
      Bmem p1b p1b_val)
    (hp1b_le1 :
      let va_val : ℝ := sva.sq.lbOf;
      let p1b_val : ℝ := 1 - va_val;
      p1b_val ≤ 1)
    (hs0b2_lt_1msvb2 : s0b.mid ^ 2 < 1 - svb.mid ^ 2)
    (hp0b_nn :
      let p0b_val : ℝ := s0b.sq.ubOf;
      0 ≤ p0b_val)
    (hp1a_le1 :
      let vb : B := svb.sq.upperBall;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      p1a_val ≤ 1)
    (hp0b_lt1 :
      let p0b_val : ℝ := s0b.sq.ubOf;
      p0b_val < 1)
    (hvb_lt1 :
      let vb_val : ℝ := svb.sq.ubOf;
      vb_val < 1)
    (hqs0_nn : 0 ≤ qs0)
    (hqsv_nn : 0 ≤ qsv)
    (hqs0_sq_le : qs0 ^ 2 ≤ s0b.mid ^ 2)
    (hqp01_lt : qs0 ^ 2 < 1 - qsv ^ 2)
    (hmem_pdLo :
      let pdLo_val : ℝ := pdLoIn.lbOf;
      Bmem pdLoIn.lowerBall pdLo_val)
    (hmem_pdHi :
      let pdHi_val : ℝ := pdHiIn.ubOf;
      Bmem pdHiIn.upperBall pdHi_val)
    (hmem_p1dLo :
      let p1dLo_val : ℝ := p1dLoIn.lbOf;
      Bmem p1dLoIn.lowerBall p1dLo_val)
    (hmem_p1dHi :
      let p1dHi_val : ℝ := p1dHiIn.ubOf;
      Bmem p1dHiIn.upperBall p1dHi_val)
    (hpdLo_pos :
      let pdLo_val : ℝ := pdLoIn.lbOf;
      0 < pdLo_val)
    (hp1dHi_lt1 :
      let p1dHi_val : ℝ := p1dHiIn.ubOf;
      p1dHi_val < 1)
    (hpdHi_lt1 :
      let pdHi_val : ℝ := pdHiIn.ubOf;
      pdHi_val < 1)
    (hp1dLo_nn :
      let p1dLo_val : ℝ := p1dLoIn.lbOf;
      0 ≤ p1dLo_val)
    (hbox_p0 :
      let p0a_val : ℝ := s0a.sq.lbOf;
      let p0b_val : ℝ := s0b.sq.ubOf;
      ∀ (x0 : ℝ),
        s0a.mid ≤ x0 → x0 ≤ s0b.mid → p0a_val ≤ x0 ^ 2 ∧ x0 ^ 2 ≤ p0b_val)
    (hbox_v :
      let va_val : ℝ := sva.sq.lbOf;
      let vb_val : ℝ := svb.sq.ubOf;
      ∀ (xv : ℝ),
        sva.mid ≤ xv → xv ≤ svb.mid → va_val ≤ xv ^ 2 ∧ xv ^ 2 ≤ vb_val)
    (hbox_p1 :
      let vb : B := svb.sq.upperBall;
      let va_val : ℝ := sva.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1b_val : ℝ := 1 - va_val;
      ∀ (xv : ℝ),
        sva.mid ≤ xv →
          xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val)
    (hbox_q0 :
      let vb : B := svb.sq.upperBall;
      let p0a_val : ℝ := s0a.sq.lbOf;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let va_val : ℝ := sva.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1b_val : ℝ := 1 - va_val;
      let pdLo_val : ℝ := pdLoIn.lbOf;
      let pdHi_val : ℝ := pdHiIn.ubOf;
      ∀ (u0 u1 ud : ℝ),
        p0a_val ≤ u0 →
          u0 ≤ p0b_val →
            p1a_val ≤ u1 →
              u1 ≤ p1b_val →
                da.mid ≤ ud →
                  ud ≤ db.mid →
                    pdLo_val ≤ u0 + ud * (u1 - u0) ∧
                      u0 + ud * (u1 - u0) ≤ pdHi_val)
    (hbox_q1 :
      let vb : B := svb.sq.upperBall;
      let p0a_val : ℝ := s0a.sq.lbOf;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let va_val : ℝ := sva.sq.lbOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      let p1b_val : ℝ := 1 - va_val;
      let p1dLo_val : ℝ := p1dLoIn.lbOf;
      let p1dHi_val : ℝ := p1dHiIn.ubOf;
      ∀ (u0 u1 ud : ℝ),
        p0a_val ≤ u0 →
          u0 ≤ p0b_val →
            p1a_val ≤ u1 →
              u1 ≤ p1b_val →
                da.mid ≤ ud →
                  ud ≤ db.mid →
                    p1dLo_val ≤ u1 - ud * (u1 - u0) ∧
                      u1 - ud * (u1 - u0) ≤ p1dHi_val) :
    b.muR * s_real qd ^ 2 * sh_twoPt (qs0 ^ 2) (1 - qsv ^ 2) ^ 2 ≤
      D_twoPt (qs0 ^ 2) (1 - qsv ^ 2) qd *
        (Spair_twoPt b.alR (qs0 ^ 2) (1 - qsv ^ 2) +
          b.lamR * D_twoPt (qs0 ^ 2) (1 - qsv ^ 2) qd) := by
  let s0m : B := s0a.midPt s0b
  let svm : B := sva.midPt svb
  let dm : B := da.midPt db
  let p0a : B := s0a.sq.lowerBall
  let p0b : B := s0b.sq.upperBall
  let va : B := sva.sq.lowerBall
  let vb : B := svb.sq.upperBall
  let p1a : B := (B.one.sub vb).lowerBall
  let p1b : B := (B.one.sub va).upperBall
  let p0a_val : ℝ := s0a.sq.lbOf
  let p0b_val : ℝ := s0b.sq.ubOf
  let va_val : ℝ := sva.sq.lbOf
  let vb_val : ℝ := svb.sq.ubOf
  let p1a_val : ℝ := (B.one.sub vb).lbOf
  let p1b_val : ℝ := 1 - va_val
  let pdLo_val : ℝ := pdLoIn.lbOf
  let pdHi_val : ℝ := pdHiIn.ubOf
  let p1dLo_val : ℝ := p1dLoIn.lbOf
  let p1dHi_val : ℝ := p1dHiIn.ubOf
  change (s0b.sub s0m).upperBall.max (s0m.sub s0a).upperBall = hs0 at hhs0_eq
  change (svb.sub svm).upperBall.max (svm.sub sva).upperBall = hsv at hhsv_eq
  change (db.sub dm).upperBall.max (dm.sub da).upperBall = hdB at hhd_eq
  change ((((GArb (p0b.add (da.mul (p1a.sub p0b)))).add
                  (GArb (p1a.sub (da.mul (p1a.sub p0b))))).sub
              (GArb p0b)).sub
          (GArb p1a)).div
      B.two =
    dLoInner at hdLoInner_eq
  change ((((GArb (p0a.add (db.mul (p1b.sub p0a)))).add
                  (GArb (p1b.sub (db.mul (p1b.sub p0a))))).sub
              (GArb p0a)).sub
          (GArb p1b)).div
      B.two =
    dHiInner at hdHiInner_eq
  change GDerivSafe p0a p0b = gp0 at hgp0_eq
  change GDerivSafe va vb = gpv at hgpv_eq
  change (p1a.sub p0b).hull (p1b.sub p0a) = zIv at hzIv_eq
  change (b.al.toB.mul (GValEncl p1a p1b)).add
      ((B.one.sub b.al.toB).mul (GValEncl p0a p0b)) =
    spIv at hspIv_eq
  change shEnclNonneg p0a p0b p1a p1b = shIv at hshIv_eq
  change 0 ≤ p0a_val at hp0a_nn
  change 0 ≤ va_val at hva_nn
  change p0a_val ≤ s0a.mid ^ 2 at hp0a_le_sq
  change s0b.mid ^ 2 ≤ p0b_val at hp0b_ge_sq
  change p0b_val < p1a_val at hp0b_lt_p1a
  change p1b_val ≤ 1 at hp1b_le1
  change 0 ≤ p0b_val at hp0b_nn
  change p1a_val ≤ 1 at hp1a_le1
  change p0b_val < 1 at hp0b_lt1
  change vb_val < 1 at hvb_lt1
  change 0 < pdLo_val at hpdLo_pos
  change p1dHi_val < 1 at hp1dHi_lt1
  change pdHi_val < 1 at hpdHi_lt1
  change 0 ≤ p1dLo_val at hp1dLo_nn
  change ∀ (x0 : ℝ),
    s0a.mid ≤ x0 → x0 ≤ s0b.mid → p0a_val ≤ x0 ^ 2 ∧ x0 ^ 2 ≤ p0b_val at hbox_p0
  change ∀ (xv : ℝ),
    sva.mid ≤ xv → xv ≤ svb.mid → va_val ≤ xv ^ 2 ∧ xv ^ 2 ≤ vb_val at hbox_v
  change ∀ (xv : ℝ),
    sva.mid ≤ xv →
      xv ≤ svb.mid → p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val at hbox_p1
  change ∀ (u0 u1 ud : ℝ),
    p0a_val ≤ u0 →
      u0 ≤ p0b_val →
        p1a_val ≤ u1 →
          u1 ≤ p1b_val →
            da.mid ≤ ud →
              ud ≤ db.mid →
                pdLo_val ≤ u0 + ud * (u1 - u0) ∧
                  u0 + ud * (u1 - u0) ≤ pdHi_val at hbox_q0
  change ∀ (u0 u1 ud : ℝ),
    p0a_val ≤ u0 →
      u0 ≤ p0b_val →
        p1a_val ≤ u1 →
          u1 ≤ p1b_val →
            da.mid ≤ ud →
              ud ≤ db.mid →
                p1dLo_val ≤ u1 - ud * (u1 - u0) ∧
                  u1 - ud * (u1 - u0) ≤ p1dHi_val at hbox_q1
  -- `dBigIv` and `sIv` enclosures over the sub-box
  have hmem_dLoIn : Bmem dLoInner (D_twoPt p0b_val p1a_val da.mid) := by
    exact differenceLowerCornerEnclosure b s0a s0b sva svb da db qs0 qsv qd hSub hs0a_nn
      hqs0_lo hqs0_hi hqsv_lo hqsv_hi hqd_lo hqd_hi dLoInner pdLoIn pdHiIn p1dLoIn p1dHiIn
      hdLoInner_eq hp0a_le_sq hp0b_ge_sq hmem_p0b hmem_p1a hp0b_lt_p1a hp0b_nn hp1a_le1
      hp0b_lt1 hpdLo_pos hp1dHi_lt1 hpdHi_lt1 hp1dLo_nn hbox_p1 hbox_q0 hbox_q1
  have hmem_dHiIn : Bmem dHiInner (D_twoPt p0a_val p1b_val db.mid) := by
    exact differenceUpperCornerEnclosure b s0a s0b sva svb da db qs0 qsv qd hSub hs0a_nn
      hqs0_lo hqs0_hi hqsv_lo hqsv_hi hqd_lo hqd_hi dHiInner pdLoIn pdHiIn p1dLoIn p1dHiIn
      hdHiInner_eq hp0a_nn hp0a_le_sq hp0b_ge_sq hmem_p0a hp0b_lt_p1a hmem_p1b hp1b_le1 hp0b_nn
      hp0b_lt1 hpdLo_pos hp1dHi_lt1 hpdHi_lt1 hp1dLo_nn hbox_p1 hbox_q0 hbox_q1
  have hdLo_le_D : dLoInner.lbOf ≤ D_twoPt p0b_val p1a_val da.mid :=
    ((Bin_iff_Icc _ _).mp (hmem_dLoIn hdLoIn_ok)).1
  have hdHi_ge_D : D_twoPt p0a_val p1b_val db.mid ≤ dHiInner.ubOf :=
    ((Bin_iff_Icc _ _).mp (hmem_dHiIn hdHiIn_ok)).2
  have hbox_dBig : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 → u0 ≤ p0b_val → p1a_val ≤ u1 → u1 ≤ p1b_val →
      da.mid ≤ ud → ud ≤ db.mid →
      Bmem dBigIv (D_twoPt u0 u1 ud) := by
    intro u0 u1 ud hu0a hu0b hu1a hu1b huda hudb
    rw [← hdBig_eq]
    have hu0_nn : 0 ≤ u0 := hp0a_nn.trans hu0a
    have hud_pos : 0 < ud := lt_of_lt_of_le hda_pos huda
    have hud_half : ud ≤ 1 / 2 := hudb.trans hdb_half
    have hlo_D : D_twoPt p0b_val p1a_val da.mid ≤ D_twoPt u0 u1 ud :=
      (D_twoPt_anti_p0 hu0_nn hu0b hp0b_lt_p1a.le hp1a_le1 hda_pos (hqd_lo.trans hqd_hi
        |>.trans hdb_half)).trans
        ((D_twoPt_mono_p1 hu0_nn (hu0b.trans hp0b_lt_p1a.le) hu1a (hu1b.trans hp1b_le1)
          hda_pos (hqd_lo.trans hqd_hi |>.trans hdb_half)).trans
          (D_twoPt_mono_d hu0_nn (hu0b.trans (hp0b_lt_p1a.le.trans hu1a)) (hu1b.trans hp1b_le1)
            hda_pos.le huda hud_half))
    have hhi_D : D_twoPt u0 u1 ud ≤ D_twoPt p0a_val p1b_val db.mid :=
      (D_twoPt_mono_d hu0_nn (hu0b.trans (hp0b_lt_p1a.le.trans hu1a)) (hu1b.trans hp1b_le1)
        hud_pos.le hudb hdb_half).trans
        ((D_twoPt_mono_p1 hu0_nn (hu0b.trans (hp0b_lt_p1a.le.trans hu1a)) hu1b hp1b_le1
          (lt_of_lt_of_le hud_pos hudb) hdb_half).trans
          (D_twoPt_anti_p0 hp0a_nn hu0a ((hu0b.trans (hp0b_lt_p1a.le.trans hu1a)).trans hu1b)
            hp1b_le1
            (lt_of_lt_of_le hud_pos hudb) hdb_half))
    exact Bmem_hull (Bmem_lowerBall_lbOf dLoInner) (Bmem_upperBall_ubOf dHiInner)
      ⟨(min_le_left _ _).trans (hdLo_le_D.trans hlo_D),
       (hhi_D.trans hdHi_ge_D).trans (le_max_right _ _)⟩
  have hbox_sIv : ∀ ud : ℝ, da.mid ≤ ud → ud ≤ db.mid → Bmem sIv (s_real ud) := by
    intro ud huda hudb
    rw [← hsIv_eq]
    have hm_da : Bmem (sArb da) (s_real da.mid) :=
      Bmem_sArb hSub.ex_x2.bmem_mid hda_pos.le ((hqd_lo.trans hqd_hi).trans hdb_half)
    have hm_db : Bmem (sArb db) (s_real db.mid) :=
      Bmem_sArb hSub.ex_y2.bmem_mid (hda_pos.le.trans (hqd_lo.trans hqd_hi)) hdb_half
    have hsa_lb : (sArb da).lbOf ≤ s_real da.mid := ((Bin_iff_Icc _ _).mp (hm_da hsda_ok)).1
    have hsdb_ub : s_real db.mid ≤ (sArb db).ubOf := ((Bin_iff_Icc _ _).mp (hm_db hsdb_ok)).2
    have hmono := s_real_strictMonoOn.monotoneOn
    have hs_lo : s_real da.mid ≤ s_real ud :=
      hmono ⟨hda_pos.le, (hqd_lo.trans hqd_hi).trans hdb_half⟩
        ⟨hda_pos.le.trans huda, hudb.trans hdb_half⟩ huda
    have hs_hi : s_real ud ≤ s_real db.mid :=
      hmono ⟨hda_pos.le.trans huda, hudb.trans hdb_half⟩
        ⟨hda_pos.le.trans (hqd_lo.trans hqd_hi), hdb_half⟩ hudb
    exact Bmem_hull (Bmem_lowerBall_lbOf (sArb da)) (Bmem_upperBall_ubOf (sArb db))
      ⟨(min_le_left _ _).trans (hsa_lb.trans hs_lo),
       (hs_hi.trans hsdb_ub).trans (le_max_right _ _)⟩
  have hbox_spIv : ∀ (u0 u1 : ℝ),
      p0a_val ≤ u0 → u0 ≤ p0b_val → p1a_val ≤ u1 → u1 ≤ p1b_val →
      Bmem spIv (Spair_twoPt b.alR u0 u1) := by
    intro u0 u1 hu0a hu0b hu1a hu1b
    rw [← hspIv_eq]; unfold Spair_twoPt
    exact Bmem_add
      (Bmem_mul (Bmem_RatPair_toB b.al)
        (Bmem_GValEncl hmem_p1a hmem_p1b (hp0b_nn.trans hp0b_lt_p1a.le) hp1b_le1 ⟨hu1a, hu1b⟩))
      (Bmem_mul (Bmem_sub Bmem_one (Bmem_RatPair_toB b.al))
        (Bmem_GValEncl hmem_p0a hmem_p0b hp0a_nn hp0b_lt1.le ⟨hu0a, hu0b⟩))
  have hbox_shIv : ∀ (u0 u1 : ℝ),
      p0a_val ≤ u0 → u0 ≤ p0b_val → p1a_val ≤ u1 → u1 ≤ p1b_val →
      Bmem shIv (sh_twoPt u0 u1) := by
    intro u0 u1 hu0a hu0b hu1a hu1b
    rw [← hshIv_eq]
    exact Bmem_shEnclNonneg hmem_p0a hmem_p0b hmem_p1a hmem_p1b
      ⟨hp0a_nn, hp0b_lt1.le, hp0b_nn.trans hp0b_lt_p1a.le, hp1b_le1⟩
      ⟨hu0a, hu0b⟩ ⟨hu1a, hu1b⟩
  have hbox_gpPd : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 → u0 ≤ p0b_val → p1a_val ≤ u1 → u1 ≤ p1b_val →
      da.mid ≤ ud → ud ≤ db.mid →
      Bmem gpPd (G_deriv1 (u0 + ud * (u1 - u0))) := by
    intro u0 u1 ud hu0a hu0b hu1a hu1b huda hudb
    rw [← hgpPd_eq]
    exact Bmem_GDerivSafe hmem_pdLo hmem_pdHi hpdLo_pos.le hpdHi_lt1
      (hbox_q0 u0 u1 ud hu0a hu0b hu1a hu1b huda hudb)
  have hbox_gpP1d : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 → u0 ≤ p0b_val → p1a_val ≤ u1 → u1 ≤ p1b_val →
      da.mid ≤ ud → ud ≤ db.mid →
      Bmem gpP1d (G_deriv1 (u1 - ud * (u1 - u0))) := by
    intro u0 u1 ud hu0a hu0b hu1a hu1b huda hudb
    rw [← hgpP1d_eq]
    exact Bmem_GDerivSafe hmem_p1dLo hmem_p1dHi hp1dLo_nn hp1dHi_lt1
      (hbox_q1 u0 u1 ud hu0a hu0b hu1a hu1b huda hudb)
  exact smoothLeafCenteredEstimate b s0a s0b sva svb da db qs0 qsv qd hSub hs0a_nn hsva_nn hsvb_hi
    hdb_lt16 hqs0_lo hqs0_hi hqsv_lo hqsv_hi hqd_lo hqd_hi hda_pos hdb_half hm_s0 hm_sv hm_d hs0
    hsv hdB pmVal pdLoIn pdHiIn p1dLoIn p1dHiIn gpPd gpP1d gp0 gpv s0Iv svIv dIv dBigIv dg0Ds0
    dg1Dsv dDDs0 dDDsv zIv dDDd dSpDs0 dSpDsv dshDs0 dshDsv spIv shIv sIv sPrimeIv dtFac twoMuS2Sh
    dPDs0 dPDsv dPDd rad hLeaf hpmPosB hs0Iv_eq hsvIv_eq hdIv_eq hdg0_eq hdg1_eq hdDDs0_eq
    hdDDsv_eq hdDDd_eq hdSp0_eq hdSpv_eq hdsh0_eq hdshv_eq hsPr_eq hdtFac_eq h2ms_eq hdPDs0_eq
    hdPDsv_eq hdPDd_eq hrad_eq hdPDs0_ok hdPDsv_ok hdPDd_ok hs0b2_lt_1msvb2 hqs0_nn hqsv_nn
    hqs0_sq_le hqp01_lt hex_s0m hex_svm hex_dm hhs0_eq hhsv_eq hhd_eq hpmVal_eq hgp0_eq hgpv_eq
    hzIv_eq hp0a_nn hva_nn hmem_p0a hmem_p0b hmem_va hmem_vb hmem_p1a hp0b_lt_p1a hmem_p1b hp1b_le1
    hp0b_nn hp0b_lt1 hvb_lt1 hpdLo_pos hp1dHi_lt1 hpdHi_lt1 hp1dLo_nn hbox_p0 hbox_v hbox_p1
    hbox_q0 hbox_q1 hbox_dBig hbox_sIv hbox_spIv hbox_shIv hbox_gpPd hbox_gpP1d

private theorem smoothLeafEndpointComparison
    (b : BandSpec)
    (s0a : B)
    (s0b : B)
    (sva : B)
    (svb : B)
    (da : B)
    (db : B)
    (qs0 : ℝ)
    (qsv : ℝ)
    (qd : ℝ)
    (hSub : ExactSubBox B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall
      b.dHi.toB.upperBall s0a s0b sva svb da db qs0 qsv qd)
    (hs0a_nn : 0 ≤ s0a.mid)
    (hsva_nn : 0 ≤ sva.mid)
    (hsvb_hi : svb.mid ≤ 1 / 16)
    (hdb_lt16 : db.mid < 1 / 16)
    (hqs0_lo : s0a.mid ≤ qs0)
    (hqs0_hi : qs0 ≤ s0b.mid)
    (hqsv_lo : sva.mid ≤ qsv)
    (hqsv_hi : qsv ≤ svb.mid)
    (hqd_lo : da.mid ≤ qd)
    (hqd_hi : qd ≤ db.mid)
    (hda_pos : 0 < da.mid)
    (hdb_half : db.mid ≤ 1 / 2)
    (hex_s0m :
      let s0m : B := s0a.midPt s0b;
      BExact s0m)
    (hex_svm :
      let svm : B := sva.midPt svb;
      BExact svm)
    (hex_dm :
      let dm : B := da.midPt db;
      BExact dm)
    (hm_s0 : s0a.mid ≤ (s0a.midPt s0b).mid ∧ (s0a.midPt s0b).mid ≤ s0b.mid)
    (hm_sv : sva.mid ≤ (sva.midPt svb).mid ∧ (sva.midPt svb).mid ≤ svb.mid)
    (hm_d : da.mid ≤ (da.midPt db).mid ∧ (da.midPt db).mid ≤ db.mid)
    (hs0 : B)
    (hsv : B)
    (hdB : B)
    (pmVal : B)
    (dLoInner : B)
    (dHiInner : B)
    (pdLoIn : B)
    (pdHiIn : B)
    (p1dLoIn : B)
    (p1dHiIn : B)
    (gpPd : B)
    (gpP1d : B)
    (gp0 : B)
    (gpv : B)
    (s0Iv : B)
    (svIv : B)
    (dIv : B)
    (dBigIv : B)
    (dg0Ds0 : B)
    (dg1Dsv : B)
    (dDDs0 : B)
    (dDDsv : B)
    (zIv : B)
    (dDDd : B)
    (dSpDs0 : B)
    (dSpDsv : B)
    (dshDs0 : B)
    (dshDsv : B)
    (spIv : B)
    (shIv : B)
    (sIv : B)
    (sPrimeIv : B)
    (dtFac : B)
    (twoMuS2Sh : B)
    (dPDs0 : B)
    (dPDsv : B)
    (dPDd : B)
    (rad : B)
    (hLeaf : (pmVal.lowerBall.sub rad).pos = true)
    (hpmPosB : pmVal.pos = true)
    (hpdLoPosB : pdLoIn.lowerBall.pos = true)
    (hp1dHiLt1B : p1dHiIn.upperBall.lt B.one = true)
    (hhs0_eq :
      let s0m : B := s0a.midPt s0b;
      (s0b.sub s0m).upperBall.max (s0m.sub s0a).upperBall = hs0)
    (hhsv_eq :
      let svm : B := sva.midPt svb;
      (svb.sub svm).upperBall.max (svm.sub sva).upperBall = hsv)
    (hhd_eq :
      let dm : B := da.midPt db;
      (db.sub dm).upperBall.max (dm.sub da).upperBall = hdB)
    (hpmVal_eq :
      let s0m : B := s0a.midPt s0b;
      let svm : B := sva.midPt svb;
      let dm : B := da.midPt db;
      ((((((GArb (s0m.sq.add (dm.mul ((B.one.sub svm.sq).sub s0m.sq)))).add
                              (GArb
                                ((B.one.sub svm.sq).sub
                                  (dm.mul
                                    ((B.one.sub svm.sq).sub s0m.sq))))).sub
                          (GArb s0m.sq)).sub
                      (GArb (B.one.sub svm.sq))).div
                  B.two).mul
              (((b.al.toB.mul (GArb (B.one.sub svm.sq))).add
                    ((B.one.sub b.al.toB).mul (GArb s0m.sq))).add
                (b.lam.toB.mul
                  (((((GArb
                                    (s0m.sq.add
                                      (dm.mul
                                        ((B.one.sub svm.sq).sub s0m.sq)))).add
                                (GArb
                                  ((B.one.sub svm.sq).sub
                                    (dm.mul
                                      ((B.one.sub svm.sq).sub s0m.sq))))).sub
                            (GArb s0m.sq)).sub
                        (GArb (B.one.sub svm.sq))).div
                    B.two)))).sub
          (b.mu.toB.mul
            ((sArb dm).sq.mul
              (((B.one.sub svm.sq).sub
                      ((GArb (B.one.sub svm.sq)).div fourL)).sub
                  (s0m.sq.sub ((GArb s0m.sq).div fourL))).sq)) =
        pmVal)
    (hdLoInner_eq :
      let p0b : B := s0b.sq.upperBall;
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      ((((GArb (p0b.add (da.mul (p1a.sub p0b)))).add
                      (GArb (p1a.sub (da.mul (p1a.sub p0b))))).sub
                  (GArb p0b)).sub
              (GArb p1a)).div
          B.two =
        dLoInner)
    (hdHiInner_eq :
      let p0a : B := s0a.sq.lowerBall;
      let va : B := sva.sq.lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      ((((GArb (p0a.add (db.mul (p1b.sub p0a)))).add
                      (GArb (p1b.sub (db.mul (p1b.sub p0a))))).sub
                  (GArb p0a)).sub
              (GArb p1b)).div
          B.two =
        dHiInner)
    (hpdLoIn_eq :
      let p0a : B := s0a.sq.lowerBall;
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      ((B.one.sub da).mul p0a).add (da.mul p1a) = pdLoIn)
    (hpdHiIn_eq :
      let p0b : B := s0b.sq.upperBall;
      let va : B := sva.sq.lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      ((B.one.sub db).mul p0b).add (db.mul p1b) = pdHiIn)
    (hp1dLoIn_eq :
      let p0a : B := s0a.sq.lowerBall;
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      (db.mul p0a).add ((B.one.sub db).mul p1a) = p1dLoIn)
    (hp1dHiIn_eq :
      let p0b : B := s0b.sq.upperBall;
      let va : B := sva.sq.lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      (da.mul p0b).add ((B.one.sub da).mul p1b) = p1dHiIn)
    (hgpPd_eq : GDerivSafe pdLoIn.lowerBall pdHiIn.upperBall = gpPd)
    (hgpP1d_eq : GDerivSafe p1dLoIn.lowerBall p1dHiIn.upperBall = gpP1d)
    (hgp0_eq :
      let p0a : B := s0a.sq.lowerBall;
      let p0b : B := s0b.sq.upperBall;
      GDerivSafe p0a p0b = gp0)
    (hgpv_eq :
      let va : B := sva.sq.lowerBall;
      let vb : B := svb.sq.upperBall;
      GDerivSafe va vb = gpv)
    (hs0Iv_eq : s0a.hull s0b = s0Iv)
    (hsvIv_eq : sva.hull svb = svIv)
    (hdIv_eq : da.hull db = dIv)
    (hdBig_eq : dLoInner.lowerBall.hull dHiInner.upperBall = dBigIv)
    (hdg0_eq : (B.two.mul s0Iv).mul gp0 = dg0Ds0)
    (hdg1_eq : (B.four.mul (B.one.sub (svIv.div (B.one.sub svIv.sq).sqrt))).sub
        ((B.two.mul svIv).mul gpv) =
      dg1Dsv)
    (hdDDs0_eq : s0Iv.mul ((((B.one.sub dIv).mul gpPd).add (dIv.mul gpP1d)).sub gp0) =
      dDDs0)
    (hdDDsv_eq : (svIv.neg.mul ((dIv.mul gpPd).add ((B.one.sub dIv).mul gpP1d))).sub
        (dg1Dsv.div B.two) =
      dDDsv)
    (hzIv_eq :
      let p0a : B := s0a.sq.lowerBall;
      let p0b : B := s0b.sq.upperBall;
      let va : B := sva.sq.lowerBall;
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      (p1a.sub p0b).hull (p1b.sub p0a) = zIv)
    (hdDDd_eq : (zIv.mul (gpPd.sub gpP1d)).div B.two = dDDd)
    (hdSp0_eq : (B.one.sub b.al.toB).mul dg0Ds0 = dSpDs0)
    (hdSpv_eq : b.al.toB.mul dg1Dsv = dSpDsv)
    (hdsh0_eq : (B.two.neg.mul s0Iv).mul (B.one.sub (gp0.div fourL)) = dshDs0)
    (hdshv_eq : (B.two.neg.mul svIv).sub (dg1Dsv.div fourL) = dshDsv)
    (hspIv_eq :
      let p0a : B := s0a.sq.lowerBall;
      let p0b : B := s0b.sq.upperBall;
      let va : B := sva.sq.lowerBall;
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      (b.al.toB.mul (GValEncl p1a p1b)).add
          ((B.one.sub b.al.toB).mul (GValEncl p0a p0b)) =
        spIv)
    (hshIv_eq :
      let p0a : B := s0a.sq.lowerBall;
      let p0b : B := s0b.sq.upperBall;
      let va : B := sva.sq.lowerBall;
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      shEnclNonneg p0a p0b p1a p1b = shIv)
    (hsIv_eq : (sArb da).lowerBall.hull (sArb db).upperBall = sIv)
    (hsPr_eq : (B.one.div dIv.sqrt).sub (B.one.div (B.one.sub dIv).sqrt) = sPrimeIv)
    (hdtFac_eq : spIv.add ((B.two.mul b.lam.toB).mul dBigIv) = dtFac)
    (h2ms_eq : (B.two.mul b.mu.toB).mul (sIv.sq.mul shIv) = twoMuS2Sh)
    (hdPDs0_eq : ((dtFac.mul dDDs0).add (dBigIv.mul dSpDs0)).sub (twoMuS2Sh.mul dshDs0) =
      dPDs0)
    (hdPDsv_eq : ((dtFac.mul dDDsv).add (dBigIv.mul dSpDsv)).sub (twoMuS2Sh.mul dshDsv) =
      dPDsv)
    (hdPDd_eq : (dtFac.mul dDDd).sub
        ((B.two.mul b.mu.toB).mul ((sIv.mul sPrimeIv).mul shIv.sq)) =
      dPDd)
    (hrad_eq : (dPDs0.absMax.mul hs0).add
        ((dPDsv.absMax.mul hsv).add (dPDd.absMax.mul hdB)) =
      rad)
    (hdPDs0_ok : dPDs0.ok = true)
    (hdPDsv_ok : dPDsv.ok = true)
    (hdPDd_ok : dPDd.ok = true)
    (hsda_ok : (sArb da).ok = true)
    (hsdb_ok : (sArb db).ok = true)
    (hdLoIn_ok : dLoInner.ok = true)
    (hdHiIn_ok : dHiInner.ok = true)
    (hgpPd_ok : (GDerivSafe pdLoIn.lowerBall pdHiIn.upperBall).ok = true)
    (hok_sq_s0a : s0a.sq.ok = true)
    (hok_sq_s0b : s0b.sq.ok = true)
    (hok_1mvb :
      let vb : B := svb.sq.upperBall;
      (B.one.sub vb).ok = true)
    (hp0a_nn :
      let p0a_val : ℝ := s0a.sq.lbOf;
      0 ≤ p0a_val)
    (hva_nn :
      let va_val : ℝ := sva.sq.lbOf;
      0 ≤ va_val)
    (hp0a_le_sq :
      let p0a_val : ℝ := s0a.sq.lbOf;
      p0a_val ≤ s0a.mid ^ 2)
    (hp0b_ge_sq :
      let p0b_val : ℝ := s0b.sq.ubOf;
      s0b.mid ^ 2 ≤ p0b_val)
    (hva_le_sq :
      let va_val : ℝ := sva.sq.lbOf;
      va_val ≤ sva.mid ^ 2)
    (hvb_ge_sq :
      let vb_val : ℝ := svb.sq.ubOf;
      svb.mid ^ 2 ≤ vb_val)
    (hmem_p0a :
      let p0a : B := s0a.sq.lowerBall;
      let p0a_val : ℝ := s0a.sq.lbOf;
      Bmem p0a p0a_val)
    (hmem_p0b :
      let p0b : B := s0b.sq.upperBall;
      let p0b_val : ℝ := s0b.sq.ubOf;
      Bmem p0b p0b_val)
    (hmem_va :
      let va : B := sva.sq.lowerBall;
      let va_val : ℝ := sva.sq.lbOf;
      Bmem va va_val)
    (hmem_vb :
      let vb : B := svb.sq.upperBall;
      let vb_val : ℝ := svb.sq.ubOf;
      Bmem vb vb_val)
    (hmem_p1a :
      let vb : B := svb.sq.upperBall;
      let p1a : B := (B.one.sub vb).lowerBall;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      Bmem p1a p1a_val)
    (hp1a_le_1mvb :
      let vb : B := svb.sq.upperBall;
      let vb_val : ℝ := svb.sq.ubOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      p1a_val ≤ 1 - vb_val)
    (hp0b_lt_p1a :
      let vb : B := svb.sq.upperBall;
      let p0b_val : ℝ := s0b.sq.ubOf;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      p0b_val < p1a_val)
    (hex_va : BExact sva.sq.lowerBall)
    (hmem_p1b :
      let va : B := sva.sq.lowerBall;
      let p1b : B := (B.one.sub va).upperBall;
      let va_val : ℝ := sva.sq.lbOf;
      let p1b_val : ℝ := 1 - va_val;
      Bmem p1b p1b_val)
    (hp1b_le1 :
      let va_val : ℝ := sva.sq.lbOf;
      let p1b_val : ℝ := 1 - va_val;
      p1b_val ≤ 1)
    (hs0b2_lt_1msvb2 : s0b.mid ^ 2 < 1 - svb.mid ^ 2)
    (hp0b_nn :
      let p0b_val : ℝ := s0b.sq.ubOf;
      0 ≤ p0b_val)
    (hp1a_le1 :
      let vb : B := svb.sq.upperBall;
      let p1a_val : ℝ := (B.one.sub vb).lbOf;
      p1a_val ≤ 1)
    (hp0b_lt1 :
      let p0b_val : ℝ := s0b.sq.ubOf;
      p0b_val < 1)
    (hvb_lt1 :
      let vb_val : ℝ := svb.sq.ubOf;
      vb_val < 1)
    (hqs0_nn : 0 ≤ qs0)
    (hqsv_nn : 0 ≤ qsv)
    (hqs0_sq_le : qs0 ^ 2 ≤ s0b.mid ^ 2)
    (hqp01_lt : qs0 ^ 2 < 1 - qsv ^ 2) :
    b.muR * s_real qd ^ 2 * sh_twoPt (qs0 ^ 2) (1 - qsv ^ 2) ^ 2 ≤
      D_twoPt (qs0 ^ 2) (1 - qsv ^ 2) qd *
        (Spair_twoPt b.alR (qs0 ^ 2) (1 - qsv ^ 2) +
          b.lamR * D_twoPt (qs0 ^ 2) (1 - qsv ^ 2) qd) := by
  let s0m : B := s0a.midPt s0b
  let svm : B := sva.midPt svb
  let dm : B := da.midPt db
  let p0a : B := s0a.sq.lowerBall
  let p0b : B := s0b.sq.upperBall
  let va : B := sva.sq.lowerBall
  let vb : B := svb.sq.upperBall
  let p1a : B := (B.one.sub vb).lowerBall
  let p1b : B := (B.one.sub va).upperBall
  let p0a_val : ℝ := s0a.sq.lbOf
  let p0b_val : ℝ := s0b.sq.ubOf
  let va_val : ℝ := sva.sq.lbOf
  let vb_val : ℝ := svb.sq.ubOf
  let p1a_val : ℝ := (B.one.sub vb).lbOf
  let p1b_val : ℝ := 1 - va_val
  change BExact s0m at hex_s0m
  change BExact svm at hex_svm
  change BExact dm at hex_dm
  change (s0b.sub s0m).upperBall.max (s0m.sub s0a).upperBall = hs0 at hhs0_eq
  change (svb.sub svm).upperBall.max (svm.sub sva).upperBall = hsv at hhsv_eq
  change (db.sub dm).upperBall.max (dm.sub da).upperBall = hdB at hhd_eq
  change ((((((GArb (s0m.sq.add (dm.mul ((B.one.sub svm.sq).sub s0m.sq)))).add
                          (GArb
                            ((B.one.sub svm.sq).sub
                              (dm.mul
                                ((B.one.sub svm.sq).sub s0m.sq))))).sub
                      (GArb s0m.sq)).sub
                  (GArb (B.one.sub svm.sq))).div
              B.two).mul
          (((b.al.toB.mul (GArb (B.one.sub svm.sq))).add
                ((B.one.sub b.al.toB).mul (GArb s0m.sq))).add
            (b.lam.toB.mul
              (((((GArb
                                (s0m.sq.add
                                  (dm.mul
                                    ((B.one.sub svm.sq).sub s0m.sq)))).add
                            (GArb
                              ((B.one.sub svm.sq).sub
                                (dm.mul
                                  ((B.one.sub svm.sq).sub s0m.sq))))).sub
                        (GArb s0m.sq)).sub
                    (GArb (B.one.sub svm.sq))).div
                B.two)))).sub
      (b.mu.toB.mul
        ((sArb dm).sq.mul
          (((B.one.sub svm.sq).sub
                  ((GArb (B.one.sub svm.sq)).div fourL)).sub
              (s0m.sq.sub ((GArb s0m.sq).div fourL))).sq)) =
    pmVal at hpmVal_eq
  change ((((GArb (p0b.add (da.mul (p1a.sub p0b)))).add
                  (GArb (p1a.sub (da.mul (p1a.sub p0b))))).sub
              (GArb p0b)).sub
          (GArb p1a)).div
      B.two =
    dLoInner at hdLoInner_eq
  change ((((GArb (p0a.add (db.mul (p1b.sub p0a)))).add
                  (GArb (p1b.sub (db.mul (p1b.sub p0a))))).sub
              (GArb p0a)).sub
          (GArb p1b)).div
      B.two =
    dHiInner at hdHiInner_eq
  change ((B.one.sub da).mul p0a).add (da.mul p1a) = pdLoIn at hpdLoIn_eq
  change ((B.one.sub db).mul p0b).add (db.mul p1b) = pdHiIn at hpdHiIn_eq
  change (db.mul p0a).add ((B.one.sub db).mul p1a) = p1dLoIn at hp1dLoIn_eq
  change (da.mul p0b).add ((B.one.sub da).mul p1b) = p1dHiIn at hp1dHiIn_eq
  change GDerivSafe p0a p0b = gp0 at hgp0_eq
  change GDerivSafe va vb = gpv at hgpv_eq
  change (p1a.sub p0b).hull (p1b.sub p0a) = zIv at hzIv_eq
  change (b.al.toB.mul (GValEncl p1a p1b)).add
      ((B.one.sub b.al.toB).mul (GValEncl p0a p0b)) =
    spIv at hspIv_eq
  change shEnclNonneg p0a p0b p1a p1b = shIv at hshIv_eq
  change (B.one.sub vb).ok = true at hok_1mvb
  change 0 ≤ p0a_val at hp0a_nn
  change 0 ≤ va_val at hva_nn
  change p0a_val ≤ s0a.mid ^ 2 at hp0a_le_sq
  change s0b.mid ^ 2 ≤ p0b_val at hp0b_ge_sq
  change va_val ≤ sva.mid ^ 2 at hva_le_sq
  change svb.mid ^ 2 ≤ vb_val at hvb_ge_sq
  change Bmem p0a p0a_val at hmem_p0a
  change Bmem p0b p0b_val at hmem_p0b
  change Bmem va va_val at hmem_va
  change Bmem vb vb_val at hmem_vb
  change Bmem p1a p1a_val at hmem_p1a
  change p1a_val ≤ 1 - vb_val at hp1a_le_1mvb
  change p0b_val < p1a_val at hp0b_lt_p1a
  change Bmem p1b p1b_val at hmem_p1b
  change p1b_val ≤ 1 at hp1b_le1
  change 0 ≤ p0b_val at hp0b_nn
  change p1a_val ≤ 1 at hp1a_le1
  change p0b_val < 1 at hp0b_lt1
  change vb_val < 1 at hvb_lt1
  -- Endpoint enclosures `pdLo, pdHi, p1dLo, p1dHi`
  have hok_pdLoIn : pdLoIn.ok = true := by
    have h := B.ok_pos hpdLoPosB; rwa [B.ok_lowerBall] at h
  have hok_p1dHiIn : p1dHiIn.ok = true := by
    have h := (B.ok_lt hp1dHiLt1B).1; rwa [B.ok_upperBall] at h
  have hok_1mdb : (B.sub B.one db).ok = true := by rw [B.ok_sub, hSub.ex_y2.1]; rfl
  have hok_p0b : p0b.ok = true := (B.ok_upperBall _).trans hok_sq_s0b
  have hok_p1b : p1b.ok = true := by
    dsimp only [p1b]; rw [B.ok_upperBall, B.ok_sub, hex_va.1]; rfl
  have hok_p0a : p0a.ok = true := (B.ok_lowerBall _).trans hok_sq_s0a
  have hok_p1a : p1a.ok = true := (B.ok_lowerBall _).trans hok_1mvb
  have hok_pdHiIn : pdHiIn.ok = true := by
    rw [← hpdHiIn_eq, B.ok_add, B.ok_mul_eq, B.ok_mul_eq,
        hok_1mdb, hok_p0b, hSub.ex_y2.1, hok_p1b]
    rfl
  have hok_p1dLoIn : p1dLoIn.ok = true := by
    rw [← hp1dLoIn_eq, B.ok_add, B.ok_mul_eq, B.ok_mul_eq,
        hSub.ex_y2.1, hok_p0a, hok_1mdb, hok_p1a]
    rfl
  set pdLo_val := pdLoIn.lbOf
  set pdHi_val := pdHiIn.ubOf
  set p1dLo_val := p1dLoIn.lbOf
  set p1dHi_val := p1dHiIn.ubOf
  have hmem_pdLo : Bmem pdLoIn.lowerBall pdLo_val := Bmem_lowerBall_lbOf pdLoIn
  have hmem_pdHi : Bmem pdHiIn.upperBall pdHi_val := Bmem_upperBall_ubOf pdHiIn
  have hmem_p1dLo : Bmem p1dLoIn.lowerBall p1dLo_val := Bmem_lowerBall_lbOf p1dLoIn
  have hmem_p1dHi : Bmem p1dHiIn.upperBall p1dHi_val := Bmem_upperBall_ubOf p1dHiIn
  have hpdLo_pos : 0 < pdLo_val := B.pos_sound hpdLoPosB hmem_pdLo
  have hp1dHi_lt1 : p1dHi_val < 1 := B.lt_sound hp1dHiLt1B hmem_p1dHi Bmem_one
  have hpdHi_lt1 : pdHi_val < 1 := lt_one_of_GDerivSafe_ok hmem_pdHi hgpPd_ok
  have hp1dLo_nn : 0 ≤ p1dLo_val := by
    dsimp [p1dLo_val]; rw [← hp1dLoIn_eq]
    have hdb_lb : 0 ≤ db.lbOf := by
      rw [hSub.ex_y2.lbOf_eq]; linarith only [hda_pos, hqd_lo, hqd_hi]
    have hp0a_lb : 0 ≤ p0a.lbOf := by rw [(B.lowerBall_spec (B.sq s0a)).2.1]; exact hp0a_nn
    obtain ⟨hex_1mdb, hmid_1mdb⟩ :=
      BExact.one_sub_exact hSub.ex_y2 (by linarith only [hda_pos, hqd_lo, hqd_hi])
        (by linarith only [hdb_lt16])
    have h1mdb_lb : 0 ≤ (B.sub B.one db).lbOf := by
      rw [hex_1mdb.lbOf_eq, hmid_1mdb]; linarith only [hdb_lt16]
    have hp1a_lb : 0 ≤ p1a.lbOf := by
      rw [(B.lowerBall_spec (B.sub B.one vb)).2.1]; linarith only [hp0b_nn, hp0b_lt_p1a]
    exact B.add_lbOf_nonneg (B.mul_lbOf_nonneg hdb_lb hp0a_lb)
      (B.mul_lbOf_nonneg h1mdb_lb hp1a_lb)
  have hpdLo_le : pdLo_val ≤ (1 - da.mid) * p0a_val + da.mid * p1a_val := by
    have hm : Bmem pdLoIn ((1 - da.mid) * p0a_val + da.mid * p1a_val) := by
      rw [← hpdLoIn_eq]
      exact Bmem_add (Bmem_mul (Bmem_sub Bmem_one hSub.ex_x2.bmem_mid) hmem_p0a)
        (Bmem_mul hSub.ex_x2.bmem_mid hmem_p1a)
    exact ((Bin_iff_Icc _ _).mp (hm hok_pdLoIn)).1
  have hpdHi_ge : (1 - db.mid) * p0b_val + db.mid * p1b_val ≤ pdHi_val := by
    have hm : Bmem pdHiIn ((1 - db.mid) * p0b_val + db.mid * p1b_val) := by
      rw [← hpdHiIn_eq]
      exact Bmem_add (Bmem_mul (Bmem_sub Bmem_one hSub.ex_y2.bmem_mid) hmem_p0b)
        (Bmem_mul hSub.ex_y2.bmem_mid hmem_p1b)
    exact ((Bin_iff_Icc _ _).mp (hm hok_pdHiIn)).2
  have hp1dLo_le : p1dLo_val ≤ db.mid * p0a_val + (1 - db.mid) * p1a_val := by
    have hm : Bmem p1dLoIn (db.mid * p0a_val + (1 - db.mid) * p1a_val) := by
      rw [← hp1dLoIn_eq]
      exact Bmem_add (Bmem_mul hSub.ex_y2.bmem_mid hmem_p0a)
        (Bmem_mul (Bmem_sub Bmem_one hSub.ex_y2.bmem_mid) hmem_p1a)
    exact ((Bin_iff_Icc _ _).mp (hm hok_p1dLoIn)).1
  have hp1dHi_ge : da.mid * p0b_val + (1 - da.mid) * p1b_val ≤ p1dHi_val := by
    have hm : Bmem p1dHiIn (da.mid * p0b_val + (1 - da.mid) * p1b_val) := by
      rw [← hp1dHiIn_eq]
      exact Bmem_add (Bmem_mul hSub.ex_x2.bmem_mid hmem_p0b)
        (Bmem_mul (Bmem_sub Bmem_one hSub.ex_x2.bmem_mid) hmem_p1b)
    exact ((Bin_iff_Icc _ _).mp (hm hok_p1dHiIn)).2
  -- Uniform box membership lemmas for any `(x0, xv, xd) ∈ [s0a, s0b] × [sva, svb] × [da, db]`
  have hbox_p0 : ∀ x0 : ℝ, s0a.mid ≤ x0 → x0 ≤ s0b.mid →
      p0a_val ≤ x0 ^ 2 ∧ x0 ^ 2 ≤ p0b_val := fun x0 h1 h2 =>
    ⟨hp0a_le_sq.trans (pow_le_pow_left₀ hs0a_nn h1 2),
     (pow_le_pow_left₀ (hs0a_nn.trans h1) h2 2).trans hp0b_ge_sq⟩
  have hbox_v : ∀ xv : ℝ, sva.mid ≤ xv → xv ≤ svb.mid →
      va_val ≤ xv ^ 2 ∧ xv ^ 2 ≤ vb_val := fun xv h1 h2 =>
    ⟨hva_le_sq.trans (pow_le_pow_left₀ hsva_nn h1 2),
     (pow_le_pow_left₀ (hsva_nn.trans h1) h2 2).trans hvb_ge_sq⟩
  have hbox_p1 : ∀ xv : ℝ, sva.mid ≤ xv → xv ≤ svb.mid →
      p1a_val ≤ 1 - xv ^ 2 ∧ 1 - xv ^ 2 ≤ p1b_val := fun xv h1 h2 => by
    obtain ⟨hv1, hv2⟩ := hbox_v xv h1 h2
    exact ⟨by linarith only [hp1a_le_1mvb, hv2], by dsimp [p1b_val]; linarith only [hv1]⟩
  have hbox_q0 : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 → u0 ≤ p0b_val → p1a_val ≤ u1 → u1 ≤ p1b_val →
      da.mid ≤ ud → ud ≤ db.mid →
      pdLo_val ≤ u0 + ud * (u1 - u0) ∧ u0 + ud * (u1 - u0) ≤ pdHi_val := by
    exact firstNoisyEndpointEnclosure s0a s0b sva svb da db qs0 qsv hs0a_nn hdb_lt16 hqs0_lo
      hqs0_hi hqsv_lo hqsv_hi hda_pos pdLoIn pdHiIn hp0a_le_sq hp0b_ge_sq hp0b_lt_p1a hpdLo_le
      hpdHi_ge hbox_p1
  have hbox_q1 : ∀ (u0 u1 ud : ℝ),
      p0a_val ≤ u0 → u0 ≤ p0b_val → p1a_val ≤ u1 → u1 ≤ p1b_val →
      da.mid ≤ ud → ud ≤ db.mid →
      p1dLo_val ≤ u1 - ud * (u1 - u0) ∧ u1 - ud * (u1 - u0) ≤ p1dHi_val := by
    exact secondNoisyEndpointEnclosure s0a s0b sva svb da db qs0 qsv hs0a_nn hdb_lt16 hqs0_lo
      hqs0_hi hqsv_lo hqsv_hi hda_pos p1dLoIn p1dHiIn hp0a_le_sq hp0b_ge_sq hp0b_lt_p1a
      hp1dLo_le hp1dHi_ge hbox_p1
  exact smoothLeafDerivativeComparison b s0a s0b sva svb da db qs0 qsv qd hSub hs0a_nn hsva_nn
    hsvb_hi hdb_lt16 hqs0_lo hqs0_hi hqsv_lo hqsv_hi hqd_lo hqd_hi hda_pos hdb_half hex_s0m
    hex_svm hex_dm hm_s0 hm_sv hm_d hs0 hsv hdB pmVal dLoInner dHiInner pdLoIn pdHiIn p1dLoIn
    p1dHiIn gpPd gpP1d gp0 gpv s0Iv svIv dIv dBigIv dg0Ds0 dg1Dsv dDDs0 dDDsv zIv dDDd dSpDs0
    dSpDsv dshDs0 dshDsv spIv shIv sIv sPrimeIv dtFac twoMuS2Sh dPDs0 dPDsv dPDd rad hLeaf
    hpmPosB hhs0_eq hhsv_eq hhd_eq hpmVal_eq hdLoInner_eq hdHiInner_eq hgpPd_eq hgpP1d_eq
    hgp0_eq hgpv_eq hs0Iv_eq hsvIv_eq hdIv_eq hdBig_eq hdg0_eq hdg1_eq hdDDs0_eq hdDDsv_eq
    hzIv_eq hdDDd_eq hdSp0_eq hdSpv_eq hdsh0_eq hdshv_eq hspIv_eq hshIv_eq hsIv_eq hsPr_eq
    hdtFac_eq h2ms_eq hdPDs0_eq hdPDsv_eq hdPDd_eq hrad_eq hdPDs0_ok hdPDsv_ok hdPDd_ok hsda_ok
    hsdb_ok hdLoIn_ok hdHiIn_ok hp0a_nn hva_nn hp0a_le_sq hp0b_ge_sq hmem_p0a hmem_p0b hmem_va
    hmem_vb hmem_p1a hp0b_lt_p1a hmem_p1b hp1b_le1 hs0b2_lt_1msvb2 hp0b_nn hp1a_le1 hp0b_lt1
    hvb_lt1 hqs0_nn hqsv_nn hqs0_sq_le hqp01_lt hmem_pdLo hmem_pdHi hmem_p1dLo hmem_p1dHi
    hpdLo_pos hp1dHi_lt1 hpdHi_lt1 hp1dLo_nn hbox_p0 hbox_v hbox_p1 hbox_q0 hbox_q1

theorem reg3ab_smooth_sound_aux {b : BandSpec} (hb : b.Valid)
    (hdLo : 5 / 1000 ≤ b.dLoR)
    (h3 : C2Cover (checkReg3aSmoothLeaf b.al.toB b.mu.toB b.lam.toB)
      B.zero (B.ofRat 3 4) B.zero t1Corner b.dLo.toB.lowerBall b.dHi.toB.upperBall)
    {p0 p1 d : ℝ} (hd : 0 < d ∧ b.dLoR ≤ d ∧ d ≤ b.dHiR)
    (hp : 0 ≤ p0 ∧ p0 ≤ 1 / 2 ∧ 255 / 256 ≤ p1 ∧ p1 ≤ 1) :
    TwoPtIneqAux b.alR b.muR b.lamR p0 p1 d := by
  have hdE := BandSpec_dEndpoints hb
  have hdLo4 : 4 / 1000 ≤ b.dLo.toB.lowerBall.mid := BandSpec_dLo_pos_of_ge hb hdLo
  set s0_pt := Real.sqrt p0
  set sv_pt := Real.sqrt (1 - p1)
  have hs0_pt_nn : 0 ≤ s0_pt := Real.sqrt_nonneg p0
  have hs0_pt_sq : s0_pt ^ 2 = p0 := Real.sq_sqrt hp.1
  have hs0_pt_hi : s0_pt ≤ 3 / 4 := by
    have hle : Real.sqrt p0 ≤ Real.sqrt ((3 / 4 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith only [hp.2.1])
    rwa [Real.sqrt_sq (by norm_num)] at hle
  have hsv_pt_nn : 0 ≤ sv_pt := Real.sqrt_nonneg (1 - p1)
  have hsv_pt_sq : sv_pt ^ 2 = 1 - p1 := Real.sq_sqrt (by linarith only [hp.2.2.2])
  have hsv_pt_hi : sv_pt ≤ 1 / 16 := by
    have hle : Real.sqrt (1 - p1) ≤ Real.sqrt ((1 / 16 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith only [hp.2.2.1])
    rwa [Real.sqrt_sq (by norm_num)] at hle
  have hp1_eq : 1 - sv_pt ^ 2 = p1 := by linarith only [hsv_pt_sq]
  rw [← hs0_pt_sq, ← hp1_eq]
  refine C2Cover_sound_exact
    (P := fun qs0 qsv qd => TwoPtIneqAux b.alR b.muR b.lamR (qs0 ^ 2) (1 - qsv ^ 2) qd)
    h3 ⟨BExact_zero, BExact_threeFour, BExact_zero, BExact_t1Corner, hdE.1, hdE.2.1⟩
    ?_ s0_pt sv_pt d
    ⟨by rw [mid_zero]; exact hs0_pt_nn, by rw [mid_threeFour]; exact hs0_pt_hi⟩
    ⟨by rw [mid_zero]; exact hsv_pt_nn, by rw [mid_t1Corner]; exact hsv_pt_hi⟩
    ⟨hdE.2.2.1.trans hd.2.1, hd.2.2.trans hdE.2.2.2.1⟩
  intro s0a s0b sva svb da db tag qs0 qsv qd hLeaf0 hSub
  have hs0a_nn : 0 ≤ s0a.mid := by have := hSub.b0_lo; rwa [mid_zero] at this
  have hsva_nn : 0 ≤ sva.mid := by have := hSub.b1_lo; rwa [mid_zero] at this
  have hsvb_hi : svb.mid ≤ 1 / 16 := by have := hSub.b1_hi; rwa [mid_t1Corner] at this
  have hda_lo : 4 / 1000 ≤ da.mid := hdLo4.trans hSub.b2_lo
  have hdb_lt16 : db.mid < 1 / 16 := lt_of_le_of_lt hSub.b2_hi hdE.2.2.2.2.1
  have hqs0_lo : s0a.mid ≤ qs0 := hSub.u0_lo
  have hqs0_hi : qs0 ≤ s0b.mid := hSub.u0_hi
  have hqsv_lo : sva.mid ≤ qsv := hSub.u1_lo
  have hqsv_hi : qsv ≤ svb.mid := hSub.u1_hi
  have hqd_lo : da.mid ≤ qd := hSub.u2_lo
  have hqd_hi : qd ≤ db.mid := hSub.u2_hi
  have hda_pos : 0 < da.mid := by linarith only [hda_lo]
  have hqd_pos : 0 < qd := lt_of_lt_of_le hda_pos hqd_lo
  have hdb_half : db.mid ≤ 1 / 2 := hdb_lt16.le.trans (by norm_num)
  have hqd_half : qd ≤ 1 / 2 := hqd_hi.trans hdb_half
  -- Simplify exact `lowerBall`/`upperBall` on the 10-atom `smoothBody` call
  rw [checkReg3aSmoothLeaf_eq_body,
      hSub.ex_x0.lowerBall_eq, hSub.ex_y0.upperBall_eq,
      hSub.ex_x1.lowerBall_eq, hSub.ex_y1.upperBall_eq,
      hSub.ex_x2.lowerBall_eq, hSub.ex_y2.upperBall_eq] at hLeaf0
  set s0m := B.midPt s0a s0b
  set svm := B.midPt sva svb
  set dm := B.midPt da db
  have hex_s0m : BExact s0m := BExact.midPt hSub.ex_x0 hSub.ex_y0
  have hex_svm : BExact svm := BExact.midPt hSub.ex_x1 hSub.ex_y1
  have hex_dm : BExact dm := BExact.midPt hSub.ex_x2 hSub.ex_y2
  have hm_s0 := BExact.midPt_bounds (hqs0_lo.trans hqs0_hi)
  have hm_sv := BExact.midPt_bounds (hqsv_lo.trans hqsv_hi)
  have hm_d := BExact.midPt_bounds (hqd_lo.trans hqd_hi)
  set p0a := (B.sq s0a).lowerBall
  set p0b := (B.sq s0b).upperBall
  set va := (B.sq sva).lowerBall
  set vb := (B.sq svb).upperBall
  set p1a := (B.sub B.one vb).lowerBall
  set p1b := (B.sub B.one va).upperBall
  obtain ⟨hs0, hsv, hdB, pmVal, dLoInner, dHiInner,
      pdLoIn, pdHiIn, p1dLoIn, p1dHiIn,
      gpPd, gpP1d, gp0, gpv, s0Iv, svIv, dIv, dBigIv,
      dg0Ds0, dg1Dsv, dDDs0, dDDsv, zIv, dDDd,
      dSpDs0, dSpDsv, dshDs0, dshDsv, spIv, shIv, sIv, sPrimeIv,
      dtFac, twoMuS2Sh, dPDs0, dPDsv, dPDd, rad,
      hLeaf, hpmPosB, hdLoPosB, hp0bLtP1aB, hpdLoPosB, hp1dHiLt1B,
      hhs0_eq, hhsv_eq, hhd_eq, hpmVal_eq, hdLoInner_eq, hdHiInner_eq,
      hpdLoIn_eq, hpdHiIn_eq, hp1dLoIn_eq, hp1dHiIn_eq,
      hgpPd_eq, hgpP1d_eq, hgp0_eq, hgpv_eq,
      hs0Iv_eq, hsvIv_eq, hdIv_eq, hdBig_eq,
      hdg0_eq, hdg1_eq, hdDDs0_eq, hdDDsv_eq, hzIv_eq, hdDDd_eq,
      hdSp0_eq, hdSpv_eq, hdsh0_eq, hdshv_eq,
      hspIv_eq, hshIv_eq, hsIv_eq, hsPr_eq,
      hdtFac_eq, h2ms_eq, hdPDs0_eq, hdPDsv_eq, hdPDd_eq, hrad_eq⟩ :
    SmoothUnpack b.al.toB b.mu.toB b.lam.toB s0a s0b sva svb da db
      s0m svm dm p0a p0b va vb p1a p1b :=
    smoothBody_unpack b.al.toB b.mu.toB b.lam.toB s0a s0b sva svb da db hLeaf0
  exact (by
      -- `.ok = true` extractions from `hLeaf : B.pos (B.sub pmVal.lowerBall rad) = true`
      have hpLo_ok : (B.sub pmVal.lowerBall rad).ok = true := B.ok_pos hLeaf
      have hrad_ok : rad.ok = true := ok_of_sub_right hpLo_ok
      have hrad_ok' := hrad_ok; rw [← hrad_eq] at hrad_ok'
      have hdPDs0_ok : dPDs0.ok = true := by
        have h := (B.ok_mul (ok_of_add_left hrad_ok')).1
        rwa [B.ok_absMax] at h
      have hdPDsv_ok : dPDsv.ok = true := by
        have h := (B.ok_mul (ok_of_add_left (ok_of_add_right hrad_ok'))).1
        rwa [B.ok_absMax] at h
      have hdPDd_ok : dPDd.ok = true := by
        have h := (B.ok_mul (ok_of_add_right (ok_of_add_right hrad_ok'))).1
        rwa [B.ok_absMax] at h
      have hdPDs0_ok' := hdPDs0_ok; rw [← hdPDs0_eq] at hdPDs0_ok'
      have hdtFac_ok : dtFac.ok = true :=
        (B.ok_mul (ok_of_add_left (ok_of_sub_left hdPDs0_ok'))).1
      have hdDDs0_ok : dDDs0.ok = true :=
        (B.ok_mul (ok_of_add_left (ok_of_sub_left hdPDs0_ok'))).2
      have h2ms_ok : twoMuS2Sh.ok = true :=
        (B.ok_mul (ok_of_sub_right hdPDs0_ok')).1
      have hsIv_ok : sIv.ok = true := by
        have h := h2ms_ok; rw [← h2ms_eq] at h
        have h2 := (B.ok_mul (B.ok_mul h).2).1
        rwa [B.ok_sq] at h2
      have hsda_ok : (sArb da).ok = true := by
        have h := hsIv_ok; rw [← hsIv_eq, B.ok_hull, band_eq_true_iff] at h
        have h1 := h.1; rwa [B.ok_lowerBall] at h1
      have hsdb_ok : (sArb db).ok = true := by
        have h := hsIv_ok; rw [← hsIv_eq, B.ok_hull, band_eq_true_iff] at h
        have h2 := h.2; rwa [B.ok_upperBall] at h2
      have hdBig_ok : dBigIv.ok = true := by
        have h := hdtFac_ok; rw [← hdtFac_eq] at h
        exact (B.ok_mul (ok_of_add_right h)).2
      have hdLoIn_ok : dLoInner.ok = true := by
        have h := B.ok_pos hdLoPosB; rwa [B.ok_lowerBall] at h
      have hdHiIn_ok : dHiInner.ok = true := by
        have h := hdBig_ok; rw [← hdBig_eq, B.ok_hull, band_eq_true_iff] at h
        have h2 := h.2; rwa [B.ok_upperBall] at h2
      have hgpPd_ok : (GDerivSafe pdLoIn.lowerBall pdHiIn.upperBall).ok = true := by
        have h := hdDDs0_ok; rw [← hdDDs0_eq] at h
        have h2 := (B.ok_mul (ok_of_add_left (ok_of_sub_left (B.ok_mul h).2))).2
        rwa [hgpPd_eq]
      -- Sub-box `p0`, `v`, `p1` endpoint bounds
      set p0a_val := (B.sq s0a).lbOf
      set p0b_val := (B.sq s0b).ubOf
      set va_val := (B.sq sva).lbOf
      set vb_val := (B.sq svb).ubOf
      set p1a_val := (B.sub B.one vb).lbOf
      have hok_sq_s0a : (B.sq s0a).ok = true := (B.ok_sq s0a).trans hSub.ex_x0.1
      have hok_sq_s0b : (B.sq s0b).ok = true := (B.ok_sq s0b).trans hSub.ex_y0.1
      have hok_sq_sva : (B.sq sva).ok = true := (B.ok_sq sva).trans hSub.ex_x1.1
      have hok_sq_svb : (B.sq svb).ok = true := (B.ok_sq svb).trans hSub.ex_y1.1
      have hok_vb : vb.ok = true := (B.ok_upperBall _).trans hok_sq_svb
      have hok_1mvb : (B.sub B.one vb).ok = true := by rw [B.ok_sub, hok_vb]; rfl
      have hp0a_nn : 0 ≤ p0a_val := B.sq_lbOf_nonneg s0a
      have hva_nn : 0 ≤ va_val := B.sq_lbOf_nonneg sva
      have hp0a_le_sq : p0a_val ≤ s0a.mid ^ 2 :=
        ((Bin_iff_Icc _ _).mp ((Bmem_sq hSub.ex_x0.bmem_mid) hok_sq_s0a)).1
      have hp0b_ge_sq : s0b.mid ^ 2 ≤ p0b_val :=
        ((Bin_iff_Icc _ _).mp ((Bmem_sq hSub.ex_y0.bmem_mid) hok_sq_s0b)).2
      have hva_le_sq : va_val ≤ sva.mid ^ 2 :=
        ((Bin_iff_Icc _ _).mp ((Bmem_sq hSub.ex_x1.bmem_mid) hok_sq_sva)).1
      have hvb_ge_sq : svb.mid ^ 2 ≤ vb_val :=
        ((Bin_iff_Icc _ _).mp ((Bmem_sq hSub.ex_y1.bmem_mid) hok_sq_svb)).2
      have hmem_p0a : Bmem p0a p0a_val := Bmem_lowerBall_lbOf (B.sq s0a)
      have hmem_p0b : Bmem p0b p0b_val := Bmem_upperBall_ubOf (B.sq s0b)
      have hmem_va : Bmem va va_val := Bmem_lowerBall_lbOf (B.sq sva)
      have hmem_vb : Bmem vb vb_val := Bmem_upperBall_ubOf (B.sq svb)
      have hmem_p1a : Bmem p1a p1a_val := Bmem_lowerBall_lbOf (B.sub B.one vb)
      have hp1a_le_1mvb : p1a_val ≤ 1 - vb_val :=
        ((Bin_iff_Icc _ _).mp ((Bmem_sub Bmem_one hmem_vb) hok_1mvb)).1
      have hp0b_lt_p1a : p0b_val < p1a_val := B.lt_sound hp0bLtP1aB hmem_p0b hmem_p1a
      -- Exact `p1b = B.sub B.one va` with zero overshoot above `1`
      have hva_cO : (B.sq sva).R ≤ (B.sq sva).M := by
        have h := cO_add_R_le_of_lbOf_nonneg hva_nn; omega
      obtain ⟨hex_va, hmid_va⟩ := BExact.lowerBall_of_ge hok_sq_sva hva_cO
      have hva_le1 : va.mid ≤ 1 := by
        rw [hmid_va]
        have hsva_hi : sva.mid ≤ 1 / 16 := (hqsv_lo.trans hqsv_hi).trans hsvb_hi
        nlinarith only [hva_le_sq, hsva_nn, hsva_hi]
      obtain ⟨hex_1mva, hmid_1mva⟩ :=
        BExact.one_sub_exact hex_va (by rwa [hmid_va]) hva_le1
      set p1b_val := 1 - va_val
      have hp1b_eq : p1b = B.sub B.one va := hex_1mva.upperBall_eq
      have hmem_p1b : Bmem p1b p1b_val := by
        dsimp only [p1b_val, va_val]
        rw [hp1b_eq, ← hmid_va, ← hmid_1mva]
        exact hex_1mva.bmem_mid
      have hp1b_le1 : p1b_val ≤ 1 := by dsimp [p1b_val]; linarith only [hva_nn]
      -- Ordering chain `0 ≤ p0a_val ≤ s0^2 ≤ p0b_val < p1a_val ≤ 1 - sv^2 ≤ p1b_val ≤ 1`
      have hs0b2_lt_1msvb2 : s0b.mid ^ 2 < 1 - svb.mid ^ 2 := by
        linarith only [hp0b_ge_sq, hp0b_lt_p1a, hp1a_le_1mvb, hvb_ge_sq]
      have hp0b_nn : 0 ≤ p0b_val := le_trans (sq_nonneg _) hp0b_ge_sq
      have hp1a_le1 : p1a_val ≤ 1 := by
        have hvb_nn : 0 ≤ vb_val := le_trans (sq_nonneg _) hvb_ge_sq
        linarith only [hp1a_le_1mvb, hvb_nn]
      have hp0b_lt1 : p0b_val < 1 := lt_of_lt_of_le hp0b_lt_p1a hp1a_le1
      have hvb_lt1 : vb_val < 1 := by linarith only [hp0b_nn, hp0b_lt_p1a, hp1a_le_1mvb]
      -- `D_twoPt (qs0^2) (1 - qsv^2) qd ≥ 0`
      have hqs0_nn : 0 ≤ qs0 := hs0a_nn.trans hqs0_lo
      have hqsv_nn : 0 ≤ qsv := hsva_nn.trans hqsv_lo
      have hqs0_sq_le : qs0 ^ 2 ≤ s0b.mid ^ 2 := pow_le_pow_left₀ hqs0_nn hqs0_hi 2
      have hqsv_sq_le : qsv ^ 2 ≤ svb.mid ^ 2 := pow_le_pow_left₀ hqsv_nn hqsv_hi 2
      have hqp01_lt : qs0 ^ 2 < 1 - qsv ^ 2 := by
        linarith only [hqs0_sq_le, hs0b2_lt_1msvb2, hqsv_sq_le]
      have hD_nn : 0 ≤ D_twoPt (qs0 ^ 2) (1 - qsv ^ 2) qd :=
        D_twoPt_nonneg (sq_nonneg _) hqp01_lt.le (by nlinarith only [sq_nonneg qsv])
          hqd_pos.le (hqd_half.trans (by norm_num))
      refine ⟨hD_nn, ?_⟩
      exact smoothLeafEndpointComparison b s0a s0b sva svb da db qs0 qsv qd hSub hs0a_nn hsva_nn
        hsvb_hi hdb_lt16 hqs0_lo hqs0_hi hqsv_lo hqsv_hi hqd_lo hqd_hi hda_pos hdb_half hex_s0m
        hex_svm hex_dm hm_s0 hm_sv hm_d hs0 hsv hdB pmVal dLoInner dHiInner pdLoIn pdHiIn p1dLoIn
        p1dHiIn gpPd gpP1d gp0 gpv s0Iv svIv dIv dBigIv dg0Ds0 dg1Dsv dDDs0 dDDsv zIv dDDd dSpDs0
        dSpDsv dshDs0 dshDsv spIv shIv sIv sPrimeIv dtFac twoMuS2Sh dPDs0 dPDsv dPDd rad hLeaf
        hpmPosB hpdLoPosB hp1dHiLt1B hhs0_eq hhsv_eq hhd_eq hpmVal_eq hdLoInner_eq hdHiInner_eq
        hpdLoIn_eq hpdHiIn_eq hp1dLoIn_eq hp1dHiIn_eq hgpPd_eq hgpP1d_eq hgp0_eq hgpv_eq hs0Iv_eq
        hsvIv_eq hdIv_eq hdBig_eq hdg0_eq hdg1_eq hdDDs0_eq hdDDsv_eq hzIv_eq hdDDd_eq hdSp0_eq
        hdSpv_eq hdsh0_eq hdshv_eq hspIv_eq hshIv_eq hsIv_eq hsPr_eq hdtFac_eq h2ms_eq hdPDs0_eq
        hdPDsv_eq hdPDd_eq hrad_eq hdPDs0_ok hdPDsv_ok hdPDd_ok hsda_ok hsdb_ok hdLoIn_ok hdHiIn_ok
        hgpPd_ok hok_sq_s0a hok_sq_s0b hok_1mvb hp0a_nn hva_nn hp0a_le_sq hp0b_ge_sq hva_le_sq
        hvb_ge_sq hmem_p0a hmem_p0b hmem_va hmem_vb hmem_p1a hp1a_le_1mvb hp0b_lt_p1a hex_va
        hmem_p1b hp1b_le1 hs0b2_lt_1msvb2 hp0b_nn hp1a_le1 hp0b_lt1 hvb_lt1 hqs0_nn hqsv_nn
        hqs0_sq_le hqp01_lt
    )

end YuHalf.Check2
