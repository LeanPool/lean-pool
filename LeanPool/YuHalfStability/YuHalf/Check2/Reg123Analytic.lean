/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/
module

public import LeanPool.YuHalfStability.YuHalf.Kernel.Check0
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# `YuHalf.Check2.Reg123_Analytic`: Analytic Kernel, `D_twoPt`, and `Kd_real` Lemmas

Proves shared real-analytic identities and inequalities for Check 2 Regions 1–3c:
* `HasDerivAt` chains for `G_kern` and `fSh_real` on `(0, 1)`.
* Global nonnegativity of `D_twoPt`, `Spair_twoPt`, and `sh_twoPt`.
* Second-difference bounds on `D_twoPt` via convexity/concavity of quadratic and `x^{3/2}`
perturbations.
* Reflection identities (`D_twoPt_symm_kd_eq`, `D_twoPt_four_term_eq`) and `Kd_real`
monotonicity/homogeneity.
* Monotonicity of `D_twoPt` in `(p₀, p₁, d)` and `d ↦ D_twoPt p₀ p₁ d / d`.
-/

@[expose] public section

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Kernel

theorem cL_real_pos : 0 < cL_real := by unfold cL_real; norm_num
theorem four_cL_real_pos : 0 < 4 * cL_real := by unfold cL_real; norm_num

/-! ## Derivatives and Continuity on `(0, 1)` -/

theorem G_kern_hasDerivAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt G_kern (deriv G_kern p) p := by
  have hj := GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) hp0 hp1
  exact hj.deriv1.self_of_nhds

theorem G_kern_deriv_hasDerivAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (deriv G_kern) (deriv (deriv G_kern) p) p := by
  have hj := GTaylor2_sound (pB := ⟨0, 0, false⟩) (fun h => Bool.noConfusion h) hp0 hp1
  exact hj.deriv2

theorem G_deriv1_eq_deriv {p : ℝ} (hp0 : 0 < p) : G_deriv1 p = deriv G_kern p := by
  unfold G_deriv1; simp [hp0.ne']

theorem G_deriv1_zero : G_deriv1 0 = 4 * cL_real := by
  unfold G_deriv1; simp

theorem G_deriv1_le_fourL {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) : G_deriv1 p ≤ 4 * cL_real := by
  rcases hp0.eq_or_lt with rfl | hpos
  · rw [G_deriv1_zero]
  · rw [← G_deriv1_zero]
    exact (G_deriv1_strictAntiOn ⟨le_rfl, zero_lt_one⟩ ⟨hp0, hp1⟩ hpos).le

theorem fSh_real_continuousOn : ContinuousOn fSh_real (Set.Icc 0 1) := by
  unfold fSh_real
  exact continuousOn_id.sub (G_kern_continuousOn.div_const _)

theorem fSh_real_hasDerivAt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt fSh_real (1 - deriv G_kern p / (4 * cL_real)) p := by
  unfold fSh_real
  exact (hasDerivAt_id p).sub ((G_kern_hasDerivAt hp0 hp1).div_const (4 * cL_real))

/-! ## Elementary Mean Value Theorem Helpers -/

theorem mvt_hasDerivAt_Ioo {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hder : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Ioo a b, f b - f a = f' c * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hab hcont hder
    id (fun _ => 1) continuousOn_id (fun x _ => hasDerivAt_id x)
  refine ⟨c, hc, ?_⟩
  simp only [id_eq] at hslope
  linarith

theorem mvt_abs_sub_le {f f' : ℝ → ℝ} {lo hi a b M : ℝ}
    (_hM : 0 ≤ M) (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hcont : ContinuousOn f (Set.Icc lo hi))
    (hder : ∀ x ∈ Set.Ioo lo hi, HasDerivAt f (f' x) x ∧ |f' x| ≤ M) :
    |f b - f a| ≤ M * |b - a| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hsub : Set.Icc a b ⊆ Set.Icc lo hi := fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    have hsubO : Set.Ioo a b ⊆ Set.Ioo lo hi := fun x hx =>
      ⟨lt_of_le_of_lt ha.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩
    obtain ⟨c, hc, heq⟩ := mvt_hasDerivAt_Ioo hab (hcont.mono hsub)
      (fun x hx => (hder x (hsubO hx)).1)
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hder c (hsubO hc)).2 (abs_nonneg _)
  · simp
  · have hsub : Set.Icc b a ⊆ Set.Icc lo hi := fun x hx => ⟨hb.1.trans hx.1, hx.2.trans ha.2⟩
    have hsubO : Set.Ioo b a ⊆ Set.Ioo lo hi := fun x hx =>
      ⟨lt_of_le_of_lt hb.1 hx.1, lt_of_lt_of_le hx.2 ha.2⟩
    obtain ⟨c, hc, heq⟩ := mvt_hasDerivAt_Ioo hba (hcont.mono hsub)
      (fun x hx => (hder x (hsubO hx)).1)
    rw [abs_sub_comm, heq, abs_mul, abs_sub_comm (a := a)]
    exact mul_le_mul_of_nonneg_right (hder c (hsubO hc)).2 (abs_nonneg _)

/-! ## Global Nonnegativity of `D_twoPt`, `Spair_twoPt`, and `sh_twoPt` -/

theorem concaveOn_second_diff_nonneg {f : ℝ → ℝ} {a b d : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc a b) f) (hab : a ≤ b) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ (f (a + d * (b - a)) + f (b - d * (b - a)) - f a - f b) / 2 := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hd1' : 0 ≤ 1 - d := by linarith
  have hsum : (1 - d) + d = 1 := by ring
  have hsum' : d + (1 - d) = 1 := by ring
  have h1 := hf.2 ha_mem hb_mem hd1' hd0 hsum
  have h2 := hf.2 ha_mem hb_mem hd0 hd1' hsum'
  simp only [smul_eq_mul] at h1 h2
  have eq1 : (1 - d) * a + d * b = a + d * (b - a) := by ring
  have eq2 : d * a + (1 - d) * b = b - d * (b - a) := by ring
  rw [eq1] at h1; rw [eq2] at h2
  linarith

theorem convexOn_second_diff_nonpos {f : ℝ → ℝ} {a b d : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hab : a ≤ b) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (f (a + d * (b - a)) + f (b - d * (b - a)) - f a - f b) / 2 ≤ 0 := by
  have := concaveOn_second_diff_nonneg hf.neg hab hd0 hd1
  simp only [Pi.neg_apply] at this
  linarith

theorem D_twoPt_nonneg {p0 p1 d : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) : 0 ≤ D_twoPt p0 p1 d := by
  have hsub : Set.Icc p0 p1 ⊆ Set.Icc 0 1 := fun x hx => ⟨hp0.trans hx.1, hx.2.trans hp1⟩
  exact concaveOn_second_diff_nonneg
    (G_kern_strictConcaveOn.concaveOn.subset hsub (convex_Icc p0 p1)) hp01 hd0 hd1

theorem sh_twoPt_nonneg {p0 p1 : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1) :
    0 ≤ sh_twoPt p0 p1 := by
  unfold sh_twoPt
  have h := fSh_real_strictMonoOn.monotoneOn ⟨hp0, hp01.trans hp1⟩ ⟨hp0.trans hp01, hp1⟩ hp01
  linarith

theorem Spair_twoPt_nonneg {al p0 p1 : ℝ} (hal0 : 0 ≤ al) (hal1 : al ≤ 1)
    (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1) : 0 ≤ Spair_twoPt al p0 p1 := by
  unfold Spair_twoPt
  have hg0 := G_kern_nonneg hp0 (hp01.trans hp1)
  have hg1 := G_kern_nonneg (hp0.trans hp01) hp1
  have hal1' : 0 ≤ 1 - al := by linarith
  positivity

/-! ## Second-Difference Bounds on `D_twoPt` from `-G''` -/

theorem D_twoPt_ge_of_neg_d2_ge {a b d c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : ∀ w ∈ Set.Ioo a b, c ≤ -deriv (deriv G_kern) w) :
    (1 / 2) * d * (1 - d) * (b - a) ^ 2 * c ≤ D_twoPt a b d := by
  set R : ℝ → ℝ := fun x => G_kern x + (c / 2) * x ^ 2
  set R' : ℝ → ℝ := fun x => deriv G_kern x + c * x
  set R'' : ℝ → ℝ := fun x => deriv (deriv G_kern) x + c
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb1⟩
  have hcont : ContinuousOn R (Set.Icc a b) :=
    (G_kern_continuousOn.mono hsub).add (continuousOn_const.mul (continuousOn_pow 2))
  have hint : interior (Set.Icc a b) = Set.Ioo a b := interior_Icc
  have hconc : ConcaveOn ℝ (Set.Icc a b) R := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b) hcont (f' := R') (f'' := R'')
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hdq : HasDerivAt (fun y => (c / 2) * y ^ 2) (c * x) x :=
        ((hasDerivAt_pow 2 x).const_mul (c / 2)).congr_deriv (by push_cast; ring)
      exact ((G_kern_hasDerivAt hx0 hx1).add hdq).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hdl : HasDerivAt (fun y => c * y) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      exact ((G_kern_deriv_hasDerivAt hx0 hx1).add hdl).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have := hc x hx
      dsimp [R'']; linarith
  have hdiff := concaveOn_second_diff_nonneg hconc hab.le hd0 hd1
  dsimp [R] at hdiff
  unfold D_twoPt
  linarith [show ((a + d * (b - a)) ^ 2 + (b - d * (b - a)) ^ 2 - a ^ 2 - b ^ 2) =
    -2 * d * (1 - d) * (b - a) ^ 2 by ring]

theorem D_twoPt_le_of_neg_d2_le {a b d C : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hC : ∀ w ∈ Set.Ioo a b, -deriv (deriv G_kern) w ≤ C) :
    D_twoPt a b d ≤ (1 / 2) * d * (1 - d) * (b - a) ^ 2 * C := by
  set H : ℝ → ℝ := fun x => G_kern x + (C / 2) * x ^ 2
  set H' : ℝ → ℝ := fun x => deriv G_kern x + C * x
  set H'' : ℝ → ℝ := fun x => deriv (deriv G_kern) x + C
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb1⟩
  have hcont : ContinuousOn H (Set.Icc a b) :=
    (G_kern_continuousOn.mono hsub).add (continuousOn_const.mul (continuousOn_pow 2))
  have hint : interior (Set.Icc a b) = Set.Ioo a b := interior_Icc
  have hconv : ConvexOn ℝ (Set.Icc a b) H := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hcont (f' := H') (f'' := H'')
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hdq : HasDerivAt (fun y => (C / 2) * y ^ 2) (C * x) x :=
        ((hasDerivAt_pow 2 x).const_mul (C / 2)).congr_deriv (by push_cast; ring)
      exact ((G_kern_hasDerivAt hx0 hx1).add hdq).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hdl : HasDerivAt (fun y => C * y) C x := by
        simpa using (hasDerivAt_id x).const_mul C
      exact ((G_kern_deriv_hasDerivAt hx0 hx1).add hdl).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have := hC x hx
      dsimp [H'']; linarith
  have hdiff := convexOn_second_diff_nonpos hconv hab.le hd0 hd1
  dsimp [H] at hdiff
  unfold D_twoPt
  linarith [show ((a + d * (b - a)) ^ 2 + (b - d * (b - a)) ^ 2 - a ^ 2 - b ^ 2) =
    -2 * d * (1 - d) * (b - a) ^ 2 by ring]

theorem D_twoPt_le_of_neg_d2_le_div_sqrt {a b d M : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (hM0 : 0 ≤ M)
    (hM : ∀ w ∈ Set.Ioo a b, -deriv (deriv G_kern) w ≤ M / Real.sqrt w) :
    D_twoPt a b d ≤ M * d * (b - a) ^ 2 / (Real.sqrt b + Real.sqrt a) := by
  set ψ : ℝ → ℝ := fun x => (4 / 3 : ℝ) * x * Real.sqrt x
  set H : ℝ → ℝ := fun x => G_kern x + M * ψ x
  set H' : ℝ → ℝ := fun x => deriv G_kern x + M * (2 * Real.sqrt x)
  set H'' : ℝ → ℝ := fun x => deriv (deriv G_kern) x + M / Real.sqrt x
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb1⟩
  have hcont : ContinuousOn H (Set.Icc a b) :=
    (G_kern_continuousOn.mono hsub).add
      (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).mul
        Real.continuous_sqrt.continuousOn))
  have hint : interior (Set.Icc a b) = Set.Ioo a b := interior_Icc
  have hconv : ConvexOn ℝ (Set.Icc a b) H := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hcont (f' := H') (f'' := H'')
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hdψ : HasDerivAt ψ (2 * Real.sqrt x) x := by
        have h1 : HasDerivAt (fun y => (4 / 3 : ℝ) * y) (4 / 3) x := by
          simpa using (hasDerivAt_id x).const_mul (4 / 3 : ℝ)
        have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0.ne'
        refine (h1.mul h2).congr_deriv ?_
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
        field_simp; nlinarith
      exact ((G_kern_hasDerivAt hx0 hx1).add (hdψ.const_mul M)).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have hd2 : HasDerivAt (fun y => M * (2 * Real.sqrt y)) (M / Real.sqrt x) x := by
        refine (((Real.hasDerivAt_sqrt hx0.ne').const_mul 2).const_mul M).congr_deriv ?_
        field_simp
      exact ((G_kern_deriv_hasDerivAt hx0 hx1).add hd2).hasDerivWithinAt
    · intro x hx
      rw [hint] at hx
      have := hM x hx
      dsimp [H'']; linarith
  have hdiff := convexOn_second_diff_nonpos hconv hab.le hd0 (hd1.trans (by norm_num))
  dsimp [H, ψ] at hdiff
  set u := d * (b - a)
  have hu0 : 0 ≤ u := mul_nonneg hd0 (sub_nonneg.mpr hab.le)
  have hbu0 : 0 ≤ b - u := by dsimp [u]; nlinarith
  have hau0 : 0 ≤ a + u := by linarith
  have hb0 : 0 < b := lt_of_le_of_lt ha hab
  -- Algebraic bounds on `(2/3)(x√x - y√y)` via `s = √y, t = √x`
  have hub_ineq : (2 / 3 : ℝ) * (b * Real.sqrt b - (b - u) * Real.sqrt (b - u)) ≤ u * Real.sqrt b
    := by
    set s := Real.sqrt (b - u)
    set t := Real.sqrt b
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = b - u := Real.sq_sqrt hbu0
    have ht2 : t ^ 2 = b := Real.sq_sqrt hb0.le
    have hu_eq : u = t ^ 2 - s ^ 2 := by linarith
    have hbt : b * t = t ^ 3 := by rw [← ht2]; ring
    have hbs : (b - u) * s = s ^ 3 := by rw [← hs2]; ring
    change (2 / 3 : ℝ) * (b * t - (b - u) * s) ≤ u * t
    rw [hbt, hbs, hu_eq]
    have hnn : 0 ≤ (t - s) ^ 2 * (t + 2 * s) := by positivity
    linarith [show (t - s) ^ 2 * (t + 2 * s) = t ^ 3 - 3 * s ^ 2 * t + 2 * s ^ 3 by ring]
  have hua_ineq : u * Real.sqrt a ≤ (2 / 3 : ℝ) * ((a + u) * Real.sqrt (a + u) - a * Real.sqrt a)
    := by
    set s := Real.sqrt a
    set t := Real.sqrt (a + u)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = a := Real.sq_sqrt ha
    have ht2 : t ^ 2 = a + u := Real.sq_sqrt hau0
    have hu_eq : u = t ^ 2 - s ^ 2 := by linarith
    have hat : (a + u) * t = t ^ 3 := by rw [← ht2]; ring
    have has : a * s = s ^ 3 := by rw [← hs2]; ring
    change u * s ≤ (2 / 3 : ℝ) * ((a + u) * t - a * s)
    rw [hat, has, hu_eq]
    have hnn : 0 ≤ (t - s) ^ 2 * (2 * t + s) := by positivity
    linarith [show (t - s) ^ 2 * (2 * t + s) = 2 * t ^ 3 - 3 * t ^ 2 * s + s ^ 3 by ring]
  have hD_le1 : D_twoPt a b d ≤
      M * ((2 / 3 : ℝ) * (b * Real.sqrt b - (b - u) * Real.sqrt (b - u)) -
           (2 / 3 : ℝ) * ((a + u) * Real.sqrt (a + u) - a * Real.sqrt a)) := by
    unfold D_twoPt; dsimp [u] at *; linarith
  have hD_le2 : D_twoPt a b d ≤ M * (u * (Real.sqrt b - Real.sqrt a)) :=
    hD_le1.trans (mul_le_mul_of_nonneg_left (by linarith) hM0)
  have hden_pos : 0 < Real.sqrt b + Real.sqrt a := by
    have := Real.sqrt_pos.mpr hb0; have := Real.sqrt_nonneg a; linarith
  have hrat : u * (Real.sqrt b - Real.sqrt a) = d * (b - a) ^ 2 / (Real.sqrt b + Real.sqrt a) := by
    rw [eq_div_iff hden_pos.ne']
    have hdiff_sq : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) = b - a := by
      have h1 := Real.sq_sqrt hb0.le; have h2 := Real.sq_sqrt ha; nlinarith
    calc u * (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a)
        = u * ((Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a)) := by ring
      _ = d * (b - a) * (b - a) := by rw [hdiff_sq]
      _ = d * (b - a) ^ 2 := by ring
  rw [hrat, ← mul_div_assoc, ← mul_assoc] at hD_le2
  exact hD_le2

/-! ## `Kd_real` Properties and `D_twoPt` Reflection Identities -/

theorem Kd_real_pos {d a b : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b) : 0 < Kd_real d a b := by
  unfold Kd_real
  have hd1' : 0 < 1 - d := by linarith
  have hm_nn : 0 ≤ a * b + d * (1 - d) * (b - a) ^ 2 := by positivity
  have hm_pos : 0 < a * b + d * (1 - d) * (b - a) ^ 2 := by
    rcases ha.eq_or_lt with rfl | hapos
    · have hba : 0 < (b - 0) ^ 2 := by positivity
      positivity
    · have hab_pos : 0 < a * b := mul_pos hapos hb0
      linarith [show 0 ≤ d * (1 - d) * (b - a) ^ 2 by positivity]
  have hsm : 0 < Real.sqrt (a * b + d * (1 - d) * (b - a) ^ 2) := Real.sqrt_pos.mpr hm_pos
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hd1_pos : 0 < Real.sqrt (a * b + d * (1 - d) * (b - a) ^ 2) + Real.sqrt (a * b) := by
    linarith [Real.sqrt_nonneg (a * b)]
  have hd2_pos : 0 < Real.sqrt (a + b + 2 * Real.sqrt (a * b + d * (1 - d) * (b - a) ^ 2)) +
      Real.sqrt a + Real.sqrt b := by
    linarith [Real.sqrt_nonneg (a + b + 2 * Real.sqrt (a * b + d * (1 - d) * (b - a) ^ 2)),
              Real.sqrt_nonneg a]
  exact one_div_pos.mpr (mul_pos hd1_pos hd2_pos)

theorem Kd_real_anti_d {d1 d2 a b : ℝ} (hd1_0 : 0 < d1) (hd12 : d1 ≤ d2) (hd2_1 : d2 ≤ 1 / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b) :
    Kd_real d2 a b ≤ Kd_real d1 a b := by
  unfold Kd_real
  have hdd : d1 * (1 - d1) ≤ d2 * (1 - d2) := by nlinarith
  set m1 := a * b + d1 * (1 - d1) * (b - a) ^ 2
  set m2 := a * b + d2 * (1 - d2) * (b - a) ^ 2
  have hm12 : m1 ≤ m2 := by
    dsimp [m1, m2]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hdd (sq_nonneg _)) _
  have hsm12 : Real.sqrt m1 ≤ Real.sqrt m2 := Real.sqrt_le_sqrt hm12
  have hm1_pos : 0 < m1 := by
    have hd1' : 0 < 1 - d1 := by linarith
    rcases ha.eq_or_lt with rfl | hapos
    · dsimp [m1]; positivity
    · dsimp [m1]; linarith [mul_pos hapos hb0, show 0 ≤ d1 * (1 - d1) * (b - a) ^ 2 by positivity]
  have hf1_pos : 0 < Real.sqrt m1 + Real.sqrt (a * b) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hm1_pos) (Real.sqrt_nonneg _)
  have hf2_pos : 0 < Real.sqrt (a + b + 2 * Real.sqrt m1) + Real.sqrt a + Real.sqrt b := by
    linarith [Real.sqrt_nonneg (a + b + 2 * Real.sqrt m1), Real.sqrt_nonneg a, Real.sqrt_pos.mpr
      hb0]
  have hf1_le : Real.sqrt m1 + Real.sqrt (a * b) ≤ Real.sqrt m2 + Real.sqrt (a * b) := by linarith
  have hf2_le : Real.sqrt (a + b + 2 * Real.sqrt m1) + Real.sqrt a + Real.sqrt b ≤
      Real.sqrt (a + b + 2 * Real.sqrt m2) + Real.sqrt a + Real.sqrt b := by
    have := Real.sqrt_le_sqrt (by linarith : a + b + 2 * Real.sqrt m1 ≤ a + b + 2 * Real.sqrt m2)
    linarith
  exact one_div_le_one_div_of_le (mul_pos hf1_pos hf2_pos)
    (mul_le_mul hf1_le hf2_le hf2_pos.le (hf1_pos.le.trans hf1_le))

theorem Kd_real_homog {d r t0 : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 2) (_hr : 0 ≤ r) (ht0 : 0 < t0) :
    Kd_real d (r ^ 2 * t0 ^ 2) (t0 ^ 2) = Kd_real d (r ^ 2) 1 / t0 ^ 3 := by
  unfold Kd_real
  dsimp only
  have hd1' : 0 ≤ 1 - d := by linarith
  set m1 := r ^ 2 * 1 + d * (1 - d) * (1 - r ^ 2) ^ 2
  have hm1_nn : 0 ≤ m1 := by dsimp [m1]; positivity
  have hm_eq : (r ^ 2 * t0 ^ 2) * t0 ^ 2 + d * (1 - d) * (t0 ^ 2 - r ^ 2 * t0 ^ 2) ^ 2 =
      (t0 ^ 2) ^ 2 * m1 := by dsimp [m1]; ring
  have hsm_eq : Real.sqrt ((r ^ 2 * t0 ^ 2) * t0 ^ 2 + d * (1 - d) * (t0 ^ 2 - r ^ 2 * t0 ^ 2) ^ 2)
    =
      t0 ^ 2 * Real.sqrt m1 := by
    rw [hm_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hab_eq : Real.sqrt ((r ^ 2 * t0 ^ 2) * t0 ^ 2) = t0 ^ 2 * Real.sqrt (r ^ 2 * 1) := by
    have : (r ^ 2 * t0 ^ 2) * t0 ^ 2 = (t0 ^ 2) ^ 2 * (r ^ 2 * 1) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hinner_eq : Real.sqrt (r ^ 2 * t0 ^ 2 + t0 ^ 2 + 2 * (t0 ^ 2 * Real.sqrt m1)) =
      t0 * Real.sqrt (r ^ 2 + 1 + 2 * Real.sqrt m1) := by
    have : r ^ 2 * t0 ^ 2 + t0 ^ 2 + 2 * (t0 ^ 2 * Real.sqrt m1) =
        t0 ^ 2 * (r ^ 2 + 1 + 2 * Real.sqrt m1) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq ht0.le]
  have hsa_eq : Real.sqrt (r ^ 2 * t0 ^ 2) = t0 * Real.sqrt (r ^ 2) := by
    rw [mul_comm, Real.sqrt_mul (by positivity), Real.sqrt_sq ht0.le]
  have hsb_eq : Real.sqrt (t0 ^ 2) = t0 * Real.sqrt 1 := by
    rw [Real.sqrt_sq ht0.le, Real.sqrt_one, mul_one]
  rw [hsm_eq, hab_eq, hinner_eq, hsa_eq, hsb_eq]
  set D1 := Real.sqrt m1 + Real.sqrt (r ^ 2 * 1)
  set D2 := Real.sqrt (r ^ 2 + 1 + 2 * Real.sqrt m1) + Real.sqrt (r ^ 2) + Real.sqrt 1
  have hprod : (t0 ^ 2 * D1) * (t0 * D2) = t0 ^ 3 * (D1 * D2) := by ring
  have hlin1 : t0 ^ 2 * Real.sqrt m1 + t0 ^ 2 * Real.sqrt (r ^ 2 * 1) = t0 ^ 2 * D1 := by
    dsimp [D1]
    ring
  have hlin2 : t0 * Real.sqrt (r ^ 2 + 1 + 2 * Real.sqrt m1) + t0 * Real.sqrt (r ^ 2) +
      t0 * Real.sqrt 1 = t0 * D2 := by dsimp [D2]; ring
  rw [hlin1, hlin2, hprod, div_div, mul_comm]

theorem G_kern_one_sub (w : ℝ) : G_kern (1 - w) = 2 * b_kern w - G_kern w := by
  linarith [G_kern_add_symm w]

theorem D_twoPt_four_term_eq {p0 p1 d : ℝ} :
    let v := 1 - p1
    let z := p1 - p0
    D_twoPt p0 p1 d =
      2 * (Real.sqrt (v + d * z) - Real.sqrt v) -
      2 * (Real.sqrt p1 - Real.sqrt (p1 - d * z)) -
      (G_kern (v + d * z) - G_kern v) / 2 +
      (G_kern (p0 + d * z) - G_kern p0) / 2 := by
  intro v z
  have hp1 : p1 = 1 - v := by ring
  have hp1d : p1 - d * z = 1 - (v + d * z) := by ring
  have hg1 : G_kern p1 = 2 * b_kern v - G_kern v := by rw [hp1, G_kern_one_sub]
  have hg1d : G_kern (p1 - d * z) = 2 * b_kern (v + d * z) - G_kern (v + d * z) := by
    rw [hp1d, G_kern_one_sub]
  unfold D_twoPt
  change (G_kern (p0 + d * z) + G_kern (p1 - d * z) - G_kern p0 - G_kern p1) / 2 = _
  rw [hg1, hg1d]
  unfold b_kern
  have h1mv : 1 - v = p1 := by ring
  have h1mvd : 1 - (v + d * z) = p1 - d * z := by ring
  rw [h1mv, h1mvd]
  ring

theorem D_twoPt_symm_kd_eq {p0 p1 d : ℝ}
    (hp0 : 0 ≤ p0) (hp01 : p0 < p1) (hp1 : p1 ≤ 1) (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    let u := 1 - p0
    let v := 1 - p1
    let z := p1 - p0
    D_twoPt p0 p1 d =
      4 * d * (1 - d) * z ^ 2 * (Kd_real d v u + Kd_real d p0 p1) - D_twoPt v u d := by
  intro u v z
  have hp0_eq : p0 = 1 - u := by ring
  have hp1_eq : p1 = 1 - v := by ring
  have hq0_eq : p0 + d * z = 1 - (u - d * (u - v)) := by ring
  have hq1_eq : p1 - d * z = 1 - (v + d * (u - v)) := by ring
  have hg0 : G_kern p0 = 2 * b_kern u - G_kern u := by rw [hp0_eq, G_kern_one_sub]
  have hg1 : G_kern p1 = 2 * b_kern v - G_kern v := by rw [hp1_eq, G_kern_one_sub]
  have hgq0 : G_kern (p0 + d * z) = 2 * b_kern (u - d * (u - v)) - G_kern (u - d * (u - v)) := by
    rw [hq0_eq, G_kern_one_sub]
  have hgq1 : G_kern (p1 - d * z) = 2 * b_kern (v + d * (u - v)) - G_kern (v + d * (u - v)) := by
    rw [hq1_eq, G_kern_one_sub]
  have hD_rel : D_twoPt p0 p1 d =
      (b_kern (v + d * (u - v)) + b_kern (u - d * (u - v)) - b_kern v - b_kern u) - D_twoPt v u d
        := by
    unfold D_twoPt
    change (G_kern (p0 + d * z) + G_kern (p1 - d * z) - G_kern p0 - G_kern p1) / 2 = _
    rw [hg0, hg1, hgq0, hgq1]
    ring
  rw [hD_rel]
  have hs1 := sqrt_second_diff_eq (a := v) (b := u) hd0.le hd1 (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hs2 := sqrt_second_diff_eq (a := p0) (b := p1) hd0.le hd1 hp0 hp01.le hp1
    (lt_of_le_of_lt hp0 hp01) (by linarith)
  have hb_eq : b_kern (v + d * (u - v)) + b_kern (u - d * (u - v)) - b_kern v - b_kern u =
      2 * (Real.sqrt (v + d * (u - v)) + Real.sqrt (u - d * (u - v)) - Real.sqrt v - Real.sqrt u) +
      2 * (Real.sqrt (p0 + d * (p1 - p0)) + Real.sqrt (p1 - d * (p1 - p0)) - Real.sqrt p0 -
        Real.sqrt p1) := by
    unfold b_kern
    have e1 : 1 - (v + d * (u - v)) = p1 - d * (p1 - p0) := by ring
    have e2 : 1 - (u - d * (u - v)) = p0 + d * (p1 - p0) := by ring
    have e3 : 1 - v = p1 := by ring
    have e4 : 1 - u = p0 := by ring
    rw [e1, e2, e3, e4]; ring
  rw [hb_eq, hs1, hs2]
  have huv : u - v = z := by ring
  have hp10 : p1 - p0 = z := rfl
  rw [huv, hp10]; ring

/-! ## Monotonicity of `D_twoPt` in `(p₀, p₁, d)` and `D_twoPt / d` -/

theorem D_twoPt_mono_d {p0 p1 d1 d2 : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd1_0 : 0 ≤ d1) (hd12 : d1 ≤ d2) (hd2_1 : d2 ≤ 1 / 2) :
    D_twoPt p0 p1 d1 ≤ D_twoPt p0 p1 d2 := by
  rcases eq_or_lt_of_le (by linarith : d1 ≤ 1 / 2) with rfl | hd1_lt
  · have : d2 = 1 / 2 := le_antisymm hd2_1 hd12
    rw [this]
  · set q0 := p0 + d1 * (p1 - p0)
    set q1 := p1 - d1 * (p1 - p0)
    have hq01 : q0 ≤ q1 := by dsimp [q0, q1]; nlinarith
    have hsub : Set.Icc q0 q1 ⊆ Set.Icc 0 1 := fun x hx =>
      ⟨by have := hx.1; have := hx.2; dsimp [q0, q1] at *; nlinarith,
       by have := hx.1; have := hx.2; dsimp [q0, q1] at *; nlinarith⟩
    have hconc := G_kern_strictConcaveOn.concaveOn.subset hsub (convex_Icc q0 q1)
    set t := (d2 - d1) / (1 - 2 * d1)
    have hden : 0 < 1 - 2 * d1 := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden two_pos]; linarith
    have hd_diff := concaveOn_second_diff_nonneg hconc hq01 ht0 (ht1.trans (by norm_num))
    have eq_a : q0 + t * (q1 - q0) = p0 + d2 * (p1 - p0) := by
      dsimp [q0, q1, t]
      rw [div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ hden.ne', div_eq_iff hden.ne']
      ring
    have eq_b : q1 - t * (q1 - q0) = p1 - d2 * (p1 - p0) := by
      dsimp [q0, q1, t]
      rw [div_mul_eq_mul_div, sub_div' hden.ne', div_eq_iff hden.ne']
      ring
    rw [eq_a, eq_b] at hd_diff
    unfold D_twoPt; dsimp [q0, q1] at hd_diff; linarith

theorem D_twoPt_div_d_anti {p0 p1 d1 d2 : ℝ} (hp0 : 0 ≤ p0) (hp01 : p0 ≤ p1) (hp1 : p1 ≤ 1)
    (hd1_0 : 0 < d1) (hd12 : d1 ≤ d2) (hd2_1 : d2 ≤ 1 / 2) :
    D_twoPt p0 p1 d2 / d2 ≤ D_twoPt p0 p1 d1 / d1 := by
  have hd2_0 : 0 < d2 := lt_of_lt_of_le hd1_0 hd12
  set t := d1 / d2
  have ht0 : 0 ≤ t := div_nonneg hd1_0.le hd2_0.le
  have ht1 : t ≤ 1 := (div_le_one hd2_0).mpr hd12
  have ht1' : 0 ≤ 1 - t := by linarith
  have hconc := G_kern_strictConcaveOn.concaveOn
  have hp0_m : p0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp01.trans hp1⟩
  have hp1_m : p1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.trans hp01, hp1⟩
  have hq0_m : p0 + d2 * (p1 - p0) ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hq1_m : p1 - d2 * (p1 - p0) ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have h1 := hconc.2 hp0_m hq0_m ht1' ht0 (by ring)
  have h2 := hconc.2 hp1_m hq1_m ht1' ht0 (by ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : (1 - t) * p0 + t * (p0 + d2 * (p1 - p0)) = p0 + d1 * (p1 - p0) := by
    calc (1 - t) * p0 + t * (p0 + d2 * (p1 - p0))
        = p0 + (t * d2) * (p1 - p0) := by ring
      _ = p0 + d1 * (p1 - p0) := by dsimp [t]; rw [div_mul_cancel₀ _ hd2_0.ne']
  have e2 : (1 - t) * p1 + t * (p1 - d2 * (p1 - p0)) = p1 - d1 * (p1 - p0) := by
    calc (1 - t) * p1 + t * (p1 - d2 * (p1 - p0))
        = p1 - (t * d2) * (p1 - p0) := by ring
      _ = p1 - d1 * (p1 - p0) := by dsimp [t]; rw [div_mul_cancel₀ _ hd2_0.ne']
  rw [e1] at h1; rw [e2] at h2
  have hsum : t * D_twoPt p0 p1 d2 ≤ D_twoPt p0 p1 d1 := by unfold D_twoPt; linarith
  rw [div_le_div_iff₀ hd2_0 hd1_0]
  dsimp [t] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum hd2_0.le
  have hcancel : d1 / d2 * D_twoPt p0 p1 d2 * d2 = D_twoPt p0 p1 d2 * d1 := by
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hd2_0.ne']; ring
  linarith

theorem D_twoPt_anti_p0 {a b p1 d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbp1 : b ≤ p1) (hp1 : p1 ≤ 1)
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    D_twoPt b p1 d ≤ D_twoPt a p1 d := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · set f : ℝ → ℝ := fun x => D_twoPt x p1 d
    have hcont : ContinuousOn f (Set.Icc a b) := by
      unfold f D_twoPt
      have c1 : ContinuousOn (fun x => G_kern (x + d * (p1 - x))) (Set.Icc a b) :=
        G_kern_continuousOn.comp (continuousOn_id.add (continuousOn_const.mul
          (continuousOn_const.sub continuousOn_id)))
          (fun x hx => ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩)
      have c2 : ContinuousOn (fun x => G_kern (p1 - d * (p1 - x))) (Set.Icc a b) :=
        G_kern_continuousOn.comp (continuousOn_const.sub (continuousOn_const.mul
          (continuousOn_const.sub continuousOn_id)))
          (fun x hx => ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩)
      have c3 : ContinuousOn G_kern (Set.Icc a b) :=
        G_kern_continuousOn.mono (fun x hx => ⟨ha.trans hx.1, hx.2.trans (hbp1.trans hp1)⟩)
      exact (((c1.add c2).sub c3).sub continuousOn_const).div_const 2
    obtain ⟨x, hx, heq⟩ := mvt_hasDerivAt_Ioo hlt hcont
      (f' := fun x => ((1 - d) * deriv G_kern (x + d * (p1 - x)) +
                        d * deriv G_kern (p1 - d * (p1 - x)) - deriv G_kern x) / 2)
      (fun x hx => by
        have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
        have hxp1 : x < p1 := lt_of_lt_of_le hx.2 hbp1
        have hq0_0 : 0 < x + d * (p1 - x) := by nlinarith
        have hq0_1 : x + d * (p1 - x) < 1 := by nlinarith
        have hq1_0 : 0 < p1 - d * (p1 - x) := by nlinarith
        have hq1_1 : p1 - d * (p1 - x) < 1 := by nlinarith
        have hd_q0 : HasDerivAt (fun y => G_kern (y + d * (p1 - y)))
            ((1 - d) * deriv G_kern (x + d * (p1 - x))) x := by
          have hl : HasDerivAt (fun y => y + d * (p1 - y)) (1 - d) x := by
            have h0 := (hasDerivAt_id x).add (((hasDerivAt_const x p1).sub (hasDerivAt_id
              x)).const_mul d)
            exact h0.congr_deriv (by ring)
          have hc := HasDerivAt.comp x (G_kern_hasDerivAt hq0_0 hq0_1) hl
          exact hc.congr_deriv (by ring)
        have hd_q1 : HasDerivAt (fun y => G_kern (p1 - d * (p1 - y)))
            (d * deriv G_kern (p1 - d * (p1 - x))) x := by
          have hl : HasDerivAt (fun y => p1 - d * (p1 - y)) d x := by
            have h0 := (hasDerivAt_const x p1).sub (((hasDerivAt_const x p1).sub (hasDerivAt_id
              x)).const_mul d)
            exact h0.congr_deriv (by ring)
          have hc := HasDerivAt.comp x (G_kern_hasDerivAt hq1_0 hq1_1) hl
          exact hc.congr_deriv (by ring)
        have htot := (((hd_q0.add hd_q1).sub (G_kern_hasDerivAt hx0 (lt_of_lt_of_le hxp1 hp1))).sub
          (hasDerivAt_const x (G_kern p1))).div_const 2
        exact htot.congr_deriv (by ring))
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    have hxp1 : x < p1 := lt_of_lt_of_le hx.2 hbp1
    have hlt1 : deriv G_kern (x + d * (p1 - x)) < deriv G_kern x := by
      rw [← G_deriv1_eq_deriv (by nlinarith), ← G_deriv1_eq_deriv hx0]
      exact G_deriv1_strictAntiOn ⟨hx0.le, lt_of_lt_of_le hxp1 hp1⟩ ⟨by nlinarith, by nlinarith⟩
        (by nlinarith)
    have hlt2 : deriv G_kern (p1 - d * (p1 - x)) < deriv G_kern x := by
      rw [← G_deriv1_eq_deriv (by nlinarith), ← G_deriv1_eq_deriv hx0]
      exact G_deriv1_strictAntiOn ⟨hx0.le, lt_of_lt_of_le hxp1 hp1⟩ ⟨by nlinarith, by nlinarith⟩
        (by nlinarith)
    have hneg : ((1 - d) * deriv G_kern (x + d * (p1 - x)) +
        d * deriv G_kern (p1 - d * (p1 - x)) - deriv G_kern x) / 2 < 0 := by nlinarith
    have hba : 0 < b - a := sub_pos.mpr hlt
    have : f b - f a < 0 := by rw [heq]; exact mul_neg_of_neg_of_pos hneg hba
    linarith

theorem D_twoPt_mono_p1 {p0 a b d : ℝ} (hp0 : 0 ≤ p0) (hp0a : p0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    D_twoPt p0 a d ≤ D_twoPt p0 b d := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · set f : ℝ → ℝ := fun y => D_twoPt p0 y d
    have hcont : ContinuousOn f (Set.Icc a b) := by
      unfold f D_twoPt
      have c1 : ContinuousOn (fun y => G_kern (p0 + d * (y - p0))) (Set.Icc a b) :=
        G_kern_continuousOn.comp (continuousOn_const.add (continuousOn_const.mul
          (continuousOn_id.sub continuousOn_const)))
          (fun y hy => ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩)
      have c2 : ContinuousOn (fun y => G_kern (y - d * (y - p0))) (Set.Icc a b) :=
        G_kern_continuousOn.comp (continuousOn_id.sub (continuousOn_const.mul (continuousOn_id.sub
          continuousOn_const)))
          (fun y hy => ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩)
      have c3 : ContinuousOn G_kern (Set.Icc a b) :=
        G_kern_continuousOn.mono (fun y hy => ⟨(hp0.trans hp0a).trans hy.1, hy.2.trans hb1⟩)
      exact (((c1.add c2).sub continuousOn_const).sub c3).div_const 2
    obtain ⟨y, hy, heq⟩ := mvt_hasDerivAt_Ioo hlt hcont
      (f' := fun y => (d * deriv G_kern (p0 + d * (y - p0)) +
                        (1 - d) * deriv G_kern (y - d * (y - p0)) - deriv G_kern y) / 2)
      (fun y hy => by
        have hp0y : p0 < y := lt_of_le_of_lt hp0a hy.1
        have hy1 : y < 1 := lt_of_lt_of_le hy.2 hb1
        have hy0 : 0 < y := lt_of_le_of_lt hp0 hp0y
        have hq0_0 : 0 < p0 + d * (y - p0) := by nlinarith
        have hq0_1 : p0 + d * (y - p0) < 1 := by nlinarith
        have hq1_0 : 0 < y - d * (y - p0) := by nlinarith
        have hq1_1 : y - d * (y - p0) < 1 := by nlinarith
        have hd_q0 : HasDerivAt (fun w => G_kern (p0 + d * (w - p0)))
            (d * deriv G_kern (p0 + d * (y - p0))) y := by
          have hl : HasDerivAt (fun w => p0 + d * (w - p0)) d y := by
            have h0 := (hasDerivAt_const y p0).add (((hasDerivAt_id y).sub (hasDerivAt_const y
              p0)).const_mul d)
            exact h0.congr_deriv (by ring)
          have hc := HasDerivAt.comp y (G_kern_hasDerivAt hq0_0 hq0_1) hl
          exact hc.congr_deriv (by ring)
        have hd_q1 : HasDerivAt (fun w => G_kern (w - d * (w - p0)))
            ((1 - d) * deriv G_kern (y - d * (y - p0))) y := by
          have hl : HasDerivAt (fun w => w - d * (w - p0)) (1 - d) y := by
            have h0 := (hasDerivAt_id y).sub (((hasDerivAt_id y).sub (hasDerivAt_const y
              p0)).const_mul d)
            exact h0.congr_deriv (by ring)
          have hc := HasDerivAt.comp y (G_kern_hasDerivAt hq1_0 hq1_1) hl
          exact hc.congr_deriv (by ring)
        have htot := (((hd_q0.add hd_q1).sub (hasDerivAt_const y (G_kern p0))).sub
          (G_kern_hasDerivAt hy0 hy1)).div_const 2
        exact htot.congr_deriv (by ring))
    have hp0y : p0 < y := lt_of_le_of_lt hp0a hy.1
    have hy1 : y < 1 := lt_of_lt_of_le hy.2 hb1
    have hy0 : 0 < y := lt_of_le_of_lt hp0 hp0y
    have hgt1 : deriv G_kern y < deriv G_kern (p0 + d * (y - p0)) := by
      rw [← G_deriv1_eq_deriv hy0, ← G_deriv1_eq_deriv (by nlinarith)]
      exact G_deriv1_strictAntiOn ⟨by nlinarith, by nlinarith⟩ ⟨hy0.le, hy1⟩ (by nlinarith)
    have hgt2 : deriv G_kern y < deriv G_kern (y - d * (y - p0)) := by
      rw [← G_deriv1_eq_deriv hy0, ← G_deriv1_eq_deriv (by nlinarith)]
      exact G_deriv1_strictAntiOn ⟨by nlinarith, by nlinarith⟩ ⟨hy0.le, hy1⟩ (by nlinarith)
    have hpos : 0 < (d * deriv G_kern (p0 + d * (y - p0)) +
        (1 - d) * deriv G_kern (y - d * (y - p0)) - deriv G_kern y) / 2 := by nlinarith
    have hba : 0 < b - a := sub_pos.mpr hlt
    have : 0 < f b - f a := by rw [heq]; exact mul_pos hpos hba
    linarith

end YuHalf.Check2
