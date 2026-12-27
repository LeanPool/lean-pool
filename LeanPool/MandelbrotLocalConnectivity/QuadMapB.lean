/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import LeanPool.MandelbrotLocalConnectivity.QuadMapA

/-! # The boundary values of the elliptic integral (see `MLC/QuadMap.lean`) -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

noncomputable section
namespace MLC.QuadMap
open MLC.Funnel

variable {c : ℝ} {z : ℂ}

/-! ## 4. The derivative on the upper line -/

/-- the restriction of `F` to the upper line -/
def u (c x : ℝ) : ℂ := F c (x + π * I)

lemma closure_S {y : ℂ} (hy : y ∈ closure (S π)) : y ∈ Cl := closure_minimal S_sub_Cl Cl_closed hy

lemma top_mem (x : ℝ) : (x + π * I : ℂ) ∈ closure (S π) :=
  by
  have h : Tendsto (fun y : ℝ => (x + y * I : ℂ)) (𝓝[<] π) (𝓝 (x + π * I)) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with y hy
  exact ⟨by rw [(pt x y).2]; exact hy.1, by rw [(pt x y).2]; exact hy.2⟩

lemma u_cont (hc : 0 < c) : Continuous (u c) :=
  (F_cont hc).comp_continuous (by fun_prop) fun _ => pt_Cl ⟨Real.pi_pos.le, le_rfl⟩

/-- the two factors on the upper line are imaginary -/
lemma x_top (c x : ℝ) :
    (x₁ c (x + π * I)).re = 0 ∧
      (x₁ c (x + π * I)).im = Real.sinh ((x + c) / 2) ∧
        (x₂ c (x + π * I)).re = 0 ∧ (x₂ c (x + π * I)).im = Real.sinh ((x - c) / 2) :=
  by
  obtain ⟨e1, e2, e3, e4⟩ := w_im c (x + π * I)
  rw [(pt x π).2] at e1 e2
  rw [(pt x π).1] at e3 e4
  simp only [x₁, x₂, cosh_re', cosh_im', e1, e2, e3, e4, Real.cos_pi_div_two,
    Real.sin_pi_div_two, mul_zero, mul_one, and_self]

lemma sinh_ne {t : ℝ} (h : t ≠ 0) : Real.sinh t ≠ 0 := fun h' => h (Real.sinh_eq_zero.1 h')

lemma fd_in {y : ℂ} (hy : y ∈ S π) : HasFDerivAt (F c) (G c y • ContinuousLinearMap.id ℝ ℂ) y := by
  have h := (F_deriv (c := c) (S_sub_Dd hy)).hasFDerivAt.restrictScalars ℝ
  refine h.congr_fderiv ?_
  ext; simp [mul_comm]

lemma fd_top (hc : 0 < c) {p : ℂ} (hG : ContinuousAt (G c) p) :
    HasFDerivWithinAt (F c) (G c p • ContinuousLinearMap.id ℝ ℂ) (closure (S π)) p :=
  by
  have hd : DifferentiableOn ℝ (F c) (S π) := fun y hy =>
    (fd_in hy).differentiableAt.differentiableWithinAt
  have hv : Convex ℝ (S π) := (convex_Ioo 0 π).linear_preimage imLm
  have hk : ∀ y ∈ closure (S π), ContinuousWithinAt (F c) (S π) y := fun y hy =>
    (F_cont hc y (closure_S hy)).mono S_sub_Cl
  have ht :
    Tendsto (fun y => fderiv ℝ (F c) y) (𝓝[S π] p)
      (𝓝 (G c p • ContinuousLinearMap.id ℝ ℂ)) :=
    by
    have h1 :
      Tendsto (fun y => G c y • ContinuousLinearMap.id ℝ ℂ) (𝓝[S π] p)
        (𝓝 (G c p • ContinuousLinearMap.id ℝ ℂ)) :=
      (hG.tendsto.mono_left nhdsWithin_le_nhds).smul_const _
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (fd_in hy).fderiv.symm
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv hd hv (isOpen_S π) hk ht

lemma G_top {x : ℝ} (h1 : x ≠ c) (h2 : x ≠ -c) : ContinuousAt (G c) (x + π * I) := by
  obtain ⟨-, i1, -, i2⟩ := x_top c x
  have n1 : (x + c) / 2 ≠ 0 := fun h => h2 (by linarith)
  have n2 : (x - c) / 2 ≠ 0 := fun h => h1 (by linarith)
  exact G_contAt (.inr (by rw [i1]; exact sinh_ne n1)) (.inr (by rw [i2]; exact sinh_ne n2))

lemma line_deriv (x : ℝ) : HasDerivAt (fun x : ℝ => (x + π * I : ℂ)) 1 x :=
  (hasDerivAt_id (x : ℂ)).comp_ofReal.add_const (π * I : ℂ)

lemma comp_line {f : ℂ → ℂ} {s : Set ℂ} {γ : ℝ → ℂ} {x : ℝ} {g : ℂ}
    (h : HasFDerivWithinAt f (g • ContinuousLinearMap.id ℝ ℂ) s (γ x))
    (hγ : HasDerivAt γ 1 x) (hm : ∀ x, γ x ∈ s) : HasDerivAt (fun x => f (γ x)) g x :=
  by
  have h5 := h.comp_hasDerivWithinAt x (hγ.hasDerivWithinAt (s := univ)) fun x _ => hm x
  rw [hasDerivWithinAt_univ] at h5
  refine h5.congr_deriv ?_
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

/-- the derivative of `F` on the upper line, off the two marked points -/
lemma tline (hc : 0 < c) {x : ℝ} (h1 : x ≠ c) (h2 : x ≠ -c) :
    HasDerivAt (u c) (G c (x + π * I)) x :=
  comp_line (f := F c) (γ := fun x : ℝ => (x + π * I : ℂ)) (fd_top hc (G_top h1 h2))
    (line_deriv x) top_mem

lemma arg_top {w : ℂ} (h : w.re = 0) : (0 < w.im → arg w = π / 2) ∧ (w.im < 0 → arg w = -(π / 2)) :=
  ⟨fun h' => arg_eq_pi_div_two_iff.2 ⟨h, h'⟩, fun h' => arg_eq_neg_pi_div_two_iff.2 ⟨h, h'⟩⟩

lemma G_mid {x : ℝ} (hx : x ∈ Ioo (-c) c) :
    0 < (G c (x + π * I)).re ∧ (G c (x + π * I)).im = 0 :=
  by
  obtain ⟨r1, i1, r2, i2⟩ := x_top c x
  have a1 := (arg_top r1).1 (by rw [i1]; exact Real.sinh_pos_iff.2 (by linarith [hx.1]))
  have a2 := (arg_top r2).2 (by rw [i2]; exact Real.sinh_neg_iff.2 (by linarith [hx.2]))
  obtain ⟨e1, e2⟩ := G_re_im c (x + π * I)
  rw [e1, e2, a1, a2, add_neg_cancel, zero_div, Real.cos_zero, Real.sin_zero]
  exact ⟨by positivity, by ring⟩

lemma G_right (hc : 0 < c) {x : ℝ} (hx : c < x) :
    (G c (x + π * I)).re = 0 ∧ (G c (x + π * I)).im < 0 :=
  by
  obtain ⟨r1, i1, r2, i2⟩ := x_top c x
  have a1 := (arg_top r1).1 (by rw [i1]; exact Real.sinh_pos_iff.2 (by linarith))
  have a2 := (arg_top r2).1 (by rw [i2]; exact Real.sinh_pos_iff.2 (by linarith))
  obtain ⟨e1, e2⟩ := G_re_im c (x + π * I)
  rw [e1, e2, a1, a2, show (π / 2 + π / 2) / 2 = π / 2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  exact ⟨by ring, by rw [mul_one, neg_lt_zero]; positivity⟩

lemma G_real (c x : ℝ) : (G c x).im = 0 := by
  obtain ⟨e1, e2, e3, e4⟩ := w_im c x
  have h0 := re_pos (c := c) (z := x) ⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩
  have a1 : arg (x₁ c x) = 0 := arg_eq_zero_iff.2 ⟨h0.1.le, by rw [x₁, cosh_im', e1]; simp⟩
  have a2 : arg (x₂ c x) = 0 := arg_eq_zero_iff.2 ⟨h0.2.le, by rw [x₂, cosh_im', e2]; simp⟩
  rw [(G_re_im c x).2, a1, a2]; simp

/-! ## 5. The boundary values -/

lemma const_of {f : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D) (hf : ContinuousOn f D)
    (h : ∀ x ∈ interior D, HasDerivAt f 0 x) : ∀ x ∈ D, ∀ y ∈ D, f x = f y :=
  by
  have hd : DifferentiableOn ℝ f (interior D) := fun x hx =>
    (h x hx).differentiableAt.differentiableWithinAt
  have h1 := monotoneOn_of_deriv_nonneg hD hf hd fun x hx => (h x hx).deriv.ge
  have h2 := antitoneOn_of_deriv_nonpos hD hf hd fun x hx => (h x hx).deriv.le
  intro x hx y hy
  rcases le_total x y with hxy | hxy
  · exact le_antisymm (h1 hx hy hxy) (h2 hx hy hxy)
  · exact le_antisymm (h2 hy hx hxy) (h1 hy hx hxy)

lemma F_zero (c : ℝ) : F c 0 = 0 := by simp [F]

lemma F_real (c x : ℝ) : (F c x).im = 0 :=
  by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (F c x).im) 0 x := fun x =>
    by
    have h :=
      hasDeriv_im
        ((F_deriv (c := c) (z := x)
            ⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩).comp_ofReal)
    rwa [G_real] at h
  have h2 :=
    const_of convex_univ (fun x _ => (h1 x).continuousAt.continuousWithinAt)
      (fun x _ => h1 x) x trivial 0 trivial
  simpa [F_zero] using h2

lemma re_mono0 (c : ℝ) : StrictMono fun x : ℝ => (F c x).re := by
  have := re_mono c (y := 0) ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  simpa using this

lemma exists_L (hc : 0 < c) : ∃ L, 0 < L ∧ Tendsto (fun x : ℝ => (F c x).re) atTop (𝓝 L) :=
  by
  have hm := re_mono0 c
  have hD : ∀ x : ℝ, (x : ℂ) ∈ Dd := fun x => ⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩
  have hbd : BddAbove (range fun x : ℝ => (F c x).re) :=
    by
    have hd :
      ∀ x : ℝ,
        HasDerivAt (fun x : ℝ => (F c x).re + 4 * Real.exp (-x / 2))
          ((G c x).re + 4 * (Real.exp (-x / 2) * (-1 / 2))) x :=
      fun x =>
      (hasDeriv_re ((F_deriv (hD x)).comp_ofReal)).add
        ((((hasDerivAt_neg x).div_const 2).exp).const_mul 4)
    have ha : AntitoneOn (fun x : ℝ => (F c x).re + 4 * Real.exp (-x / 2)) (Ici (c + 2)) :=
      by
      refine
        antitoneOn_of_deriv_nonpos (convex_Ici _)
          (fun x _ => (hd x).continuousAt.continuousWithinAt)
          (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      have hx' : c + 2 < x := hx
      have hx0 : 0 < x := by linarith
      have h1 :=
        (abs_re_le_norm _).trans
          (G_far (c := c) (z := x) hc (by rw [ofReal_re, abs_of_pos hx0]; exact hx'.le))
      rw [ofReal_re, abs_of_pos hx0] at h1
      rw [(hd x).deriv]
      linarith [le_abs_self (G c x).re]
    refine ⟨(F c ((c + 2 : ℝ) : ℂ)).re + 4 * Real.exp (-(c + 2) / 2), ?_⟩
    rintro _ ⟨x, rfl⟩
    rcases le_total x (c + 2) with h | h
    · have := hm.monotone h
      dsimp only at this ⊢
      linarith [Real.exp_pos (-(c + 2) / 2)]
    · have := ha (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
      dsimp only at this ⊢
      linarith [Real.exp_pos (-x / 2)]
  have ht := tendsto_atTop_ciSup hm.monotone hbd
  refine ⟨_, ?_, ht⟩
  have h1 := hm (zero_lt_one' ℝ)
  have h2 := hm.monotone.ge_of_tendsto ht 1
  simp only [ofReal_zero, F_zero, zero_re] at h1
  exact h1.trans_le h2

/-- near the ends `F` is close to its values on the real line -/
lemma F_far (hc : 0 < c) (hz : z ∈ Cl) (h : c + 2 ≤ |z.re|) :
    ‖F c z - F c z.re‖ ≤ 2 * Real.exp (-|z.re| / 2) * π :=
  by
  have h1 :=
    norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun y : ℝ => F c (z.re + y * I))
      (f' := fun y => I * G c (z.re + y * I)) (a := 0) (b := π) (C :=
      2 * Real.exp (-|z.re| / 2)) ((F_cont hc).comp (by fun_prop) fun y hy => pt_Cl hy)
      (fun y hy =>
        (vline c (pt_Dd ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩)).hasDerivWithinAt)
      (fun y _ => by
        rw [norm_mul, norm_I, one_mul]
        have := G_far (c := c) (z := z.re + y * I) hc (by rw [(pt _ _).1]; exact h)
        rwa [(pt _ _).1] at this)
      z.im hz
  simp only [re_add_im, ofReal_zero, zero_mul, add_zero, sub_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hz.2 (by positivity))

lemma rf_mem {z : ℂ} : (rf z).re = -z.re ∧ (rf z).im = z.im := by simp [rf]

/-- `F` tends to `±L` at the ends of the strip -/
lemma F_ends (hc : 0 < c) {L : ℝ} (hL : Tendsto (fun x : ℝ => (F c x).re) atTop (𝓝 L)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ X, ∀ z ∈ Cl, (X ≤ z.re → ‖F c z - L‖ < ε) ∧ (z.re ≤ -X → ‖F c z + L‖ < ε) := by
  have h1 : Tendsto (fun x : ℝ => 2 * Real.exp (-x / 2) * π) atTop (𝓝 (2 * 0 * π)) := by
    refine ((Real.tendsto_exp_atBot.comp ?_).const_mul 2).mul_const π
    exact (tendsto_neg_atTop_atBot).atBot_div_const two_pos
  rw [mul_zero, zero_mul] at h1
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((h1.eventually (gt_mem_nhds (half_pos hε))).and
      ((Metric.tendsto_nhds.1 hL (ε / 2) (half_pos hε)).and (eventually_ge_atTop (c + 2))))
  have key : ∀ z ∈ Cl, X ≤ z.re → ‖F c z - L‖ < ε := fun z hz hx => by
    obtain ⟨a1, a2, a3⟩ := hX z.re hx
    have hp : 0 < z.re := by linarith
    have a4 := F_far hc hz (by rw [abs_of_pos hp]; exact a3)
    rw [abs_of_pos hp] at a4
    have a5 : F c z.re - L = (((F c z.re).re - L : ℝ) : ℂ) := by apply Complex.ext <;> simp [F_real]
    have a6 : ‖F c z.re - L‖ < ε / 2 := by rw [a5, norm_real]; exact a2
    calc ‖F c z - L‖ = ‖(F c z - F c z.re) + (F c z.re - L)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith
  refine ⟨X, fun z hz => ⟨key z hz, fun hx => ?_⟩⟩
  obtain ⟨q1, q2⟩ := rf_mem (z := z)
  have h2 := key (rf z) ⟨q2 ▸ hz.1, q2 ▸ hz.2⟩ (by rw [q1]; linarith)
  have h4 : F c (rf z) = rf (F c z) := F_rf ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩
  have h3 : rf (F c z) - L = -(starRingEnd ℂ) (F c z + L) := by rw [rf, map_add, conj_ofReal]; ring
  rw [h4, h3, norm_neg, norm_conj] at h2
  exact h2

/-- All boundary values. -/
structure Bd (c L T : ℝ) : Prop where
  L_pos : 0 < L
  T_pos : 0 < T
  lim : Tendsto (fun x : ℝ => (F c x).re) atTop (𝓝 L)
  re_lt : ∀ x : ℝ, -L < (F c x).re ∧ (F c x).re < L
  mid : ∀ x ∈ Icc (-c) c, (u c x).im = T
  mono : StrictMonoOn (fun x => (u c x).re) (Icc (-c) c)
  uc : (u c c).re = L
  uc' : (u c (-c)).re = -L
  right : ∀ x, c ≤ x → (u c x).re = L ∧ 0 < (u c x).im ∧ (u c x).im ≤ T
  left : ∀ x, x ≤ -c → (u c x).re = -L ∧ 0 < (u c x).im ∧ (u c x).im ≤ T

lemma u_neg (c x : ℝ) : (u c (-x)).re = -(u c x).re ∧ (u c (-x)).im = (u c x).im := by
  have h1 : (((-x : ℝ) : ℂ) + π * I) = rf (x + π * I) := by
    have := rf_mem (z := x + π * I)
    rw [(pt x π).1, (pt x π).2] at this
    apply Complex.ext
    · rw [(pt _ _).1, this.1]
    · rw [(pt _ _).2, this.2]
  rw [u, h1, F_rf ⟨by rw [(pt x π).2]; linarith [Real.pi_pos], by rw [(pt x π).2]⟩]
  exact rf_mem

theorem exists_bd (hc : 0 < c) : ∃ L T, Bd c L T := by
  obtain ⟨L, L0, hL⟩ := exists_L hc
  have hcont := u_cont hc
  have hre : Continuous fun x => (u c x).re := continuous_re.comp hcont
  have him : Continuous fun x => (u c x).im := continuous_im.comp hcont
  -- the middle
  have m1 : ∀ x ∈ Icc (-c) c, (u c x).im = (u c c).im := fun x hx => const_of (convex_Icc _ _)
      him.continuousOn (fun y hy => by
    rw [interior_Icc] at hy
    have := hasDeriv_im (tline hc hy.2.ne hy.1.ne')
    rwa [(G_mid hy).2] at this) x hx c ⟨by linarith, le_rfl⟩
  have m2 : StrictMonoOn (fun x => (u c x).re) (Icc (-c) c) := strictMonoOn_of_deriv_pos
      (convex_Icc _ _) hre.continuousOn fun y hy => by
    rw [interior_Icc] at hy
    rw [(hasDeriv_re (tline hc hy.2.ne hy.1.ne')).deriv]; exact (G_mid hy).1
  -- the right side
  have r0 : ∀ x ∈ interior (Ici c), x ≠ c ∧ x ≠ -c ∧ c < x := fun x hx => by
    rw [interior_Ici] at hx; have hx' : c < x := hx; exact ⟨hx'.ne', by intro h; linarith, hx'⟩
  have r1 : ∀ x, c ≤ x → (u c x).re = (u c c).re := fun x hx => const_of (convex_Ici c)
      hre.continuousOn (fun y hy => by
    have := hasDeriv_re (tline hc (r0 y hy).1 (r0 y hy).2.1)
    rwa [(G_right hc (r0 y hy).2.2).1] at this) x hx c (mem_Ici.2 le_rfl)
  have r2 : StrictAntiOn (fun x => (u c x).im) (Ici c) := strictAntiOn_of_deriv_neg (convex_Ici c)
      him.continuousOn fun y hy => by
    rw [(hasDeriv_im (tline hc (r0 y hy).1 (r0 y hy).2.1)).deriv]; exact (G_right hc (r0 y
        hy).2.2).2
  have r3 : ∀ ε > 0, ∃ X, ∀ x, X ≤ x → ‖u c x - L‖ < ε := fun ε hε => by
    obtain ⟨X, hX⟩ := F_ends hc hL hε
    exact ⟨X, fun x hx => (hX (x + π * I) (pt_Cl ⟨Real.pi_pos.le, le_rfl⟩)).1 (by
        rw [(pt _ _).1]; exact hx)⟩
  have r4 : (u c c).re = L := by
    by_contra hne
    obtain ⟨X, hX⟩ := r3 _ (abs_pos.2 (sub_ne_zero.2 hne))
    have h1 := (abs_re_le_norm _).trans_lt (hX (max X c) (le_max_left _ _))
    rw [sub_re, ofReal_re, r1 _ (le_max_right _ _)] at h1
    exact lt_irrefl _ h1
  have r5 : ∀ x, c ≤ x → 0 < (u c x).im := fun x hx => by
    by_contra! hle
    have h1 : (u c (x + 1)).im < (u c x).im := r2 (mem_Ici.2 hx) (mem_Ici.2 (by linarith))
        (by linarith)
    obtain ⟨X, hX⟩ := r3 (-(u c (x + 1)).im) (by linarith)
    have h2 := (abs_im_le_norm _).trans_lt (hX (max X (x + 1)) (le_max_left _ _))
    rw [sub_im, ofReal_im, sub_zero] at h2
    have h3 : (u c (max X (x + 1))).im ≤ (u c (x + 1)).im := r2.antitoneOn (mem_Ici.2 (by
        linarith)) (mem_Ici.2 (by linarith [le_max_right X (x + 1)])) (le_max_right _ _)
    linarith [neg_abs_le (u c (max X (x + 1))).im]
  have R : ∀ x, c ≤ x → (u c x).re = L ∧ 0 < (u c x).im ∧ (u c x).im ≤ (u c c).im :=
      fun x hx => ⟨(r1 x hx).trans r4, r5 x hx, r2.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx⟩
  refine ⟨L, (u c c).im, L0, r5 c le_rfl, hL, fun x => ?_, m1, m2, r4, by rw [(u_neg c c).1, r4],
      R, fun x hx => ?_⟩
  · have hlt : ∀ x : ℝ, (F c x).re < L := fun x => (re_mono0 c (lt_add_one x)).trans_le ((re_mono0
      c).monotone.ge_of_tendsto hL (x + 1))
    have h1 := hlt (-x)
    have h2 : (F c ((-x : ℝ) : ℂ)).re = -(F c x).re := by
      have h3 : ((-x : ℝ) : ℂ) = rf x := by simp [rf]
      rw [h3, F_rf ⟨by simp [Real.pi_pos.le], by simp [Real.pi_pos.le]⟩, rf_mem.1]
    exact ⟨by rw [h2] at h1; linarith, hlt x⟩
  · obtain ⟨h1, h2, h3⟩ := R (-x) (by linarith)
    obtain ⟨h4, h5⟩ := u_neg c (-x)
    rw [neg_neg] at h4 h5
    exact ⟨by rw [h4, h1], by rw [h5]; exact h2, by rw [h5]; exact h3⟩

/-- `F` maps the strip into the rectangle -/
lemma Bd.inside {L T : ℝ} (B : Bd c L T) (hc : 0 < c) (hz : z ∈ S π) : F c z ∈ Ioo (-L)
    L ×ℂ Ioo 0 T := by
  have hp := Real.pi_pos
  have hy : -π < z.im ∧ z.im < π := ⟨by linarith [hz.1], hz.2⟩
  have hm := re_mono c hy
  -- the limits on the horizontal line
  have hlt : ∀ w : ℂ, w ∈ S π → (F c w).re < L := fun w hw => by
    have hm := re_mono c (y := w.im) ⟨by linarith [hw.1], hw.2⟩
    by_contra! hle
    have h1 := hm (lt_add_one w.re)
    simp only [re_add_im] at h1
    obtain ⟨X, hX⟩ := F_ends hc B.lim (ε := (F c ((w.re + 1 : ℝ) + w.im * I)).re - L) (by linarith)
    have h2 := (abs_re_le_norm _).trans_lt ((hX ((max X (w.re + 1) : ℝ) + w.im * I)
        (pt_Cl ⟨hw.1.le, hw.2.le⟩)).1 (by rw [(pt _ _).1]; exact le_max_left _ _))
    rw [sub_re, ofReal_re] at h2
    have h3 : (F c ((w.re + 1 : ℝ) + w.im * I)).re ≤ (F c ((max X (w.re + 1) : ℝ)
        + w.im * I)).re := hm.monotone (le_max_right X (w.re + 1))
    linarith [le_abs_self ((F c ((max X (w.re + 1) : ℝ) + w.im * I)).re - L)]
  have h1 := hlt (rf z) ⟨by rw [rf_mem.2]; exact hz.1, by rw [rf_mem.2]; exact hz.2⟩
  rw [F_rf ⟨by linarith [hz.1], hz.2.le⟩, rf_mem.1] at h1
  have v := im_mono hc z.re
  have v1 := v (left_mem_Icc.2 hp.le) ⟨hz.1.le, hz.2.le⟩ hz.1
  have v2 := v ⟨hz.1.le, hz.2.le⟩ (right_mem_Icc.2 hp.le) hz.2
  simp only [re_add_im, ofReal_zero, zero_mul, add_zero, F_real] at v1
  simp only [re_add_im] at v2
  have v3 : (u c z.re).im ≤ T := by
    rcases le_total z.re (-c) with h | h
    · exact (B.left _ h).2.2
    · rcases le_total c z.re with h' | h'
      · exact (B.right _ h').2.2
      · exact (B.mid _ ⟨h, h'⟩).le
  exact ⟨⟨by linarith, hlt z hz⟩, v1, v2.trans_le v3⟩

end MLC.QuadMap
