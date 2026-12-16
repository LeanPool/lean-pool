/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Convex.SupportLines
import LeanPool.FigureEight.Soundness.ForceDerivative
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Planar convexity of a lobe: rays, interior, frontier

Planar convexity of a lobe: rays, interior, frontier.
-/

@[expose] public section

namespace Fig8Cvx

open ComplexConjugate Set Complex Filter Topology

variable {x v a : ℝ → ℂ} {L : ℝ}

lemma contOn_x (H : LobeHyp x v a L) : ContinuousOn x (Icc 0 L) := fun s hs =>
  (H.dx s hs).continuousAt.continuousWithinAt

lemma polar (H : LobeHyp x v a L) {s1 s2 : ℝ} (h1 : s1 ∈ Ioo 0 L) (h2 : s2 ∈ Ioo 0 L) (h : s1 < s2)
    :
    cr (x s1) (x s2) < 0 := by
  set σ : ℝ → ℝ := fun t => (x t).im / (x t).re
  have hσ : ∀ t ∈ Ioo 0 L, HasDerivAt σ (((v t).im * (x t).re - (x t).im * (v t).re) / (x t).re ^ 2)
      t := by
    intro t ht
    exact (Figure8.hasDerivAt_im (H.dx t (Ioo_subset_Icc_self ht))).div
      (Figure8.hasDerivAt_re (H.dx t (Ioo_subset_Icc_self ht))) (H.re t ht).ne'
  have hanti : StrictAntiOn σ (Ioo 0 L) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 L)
    · exact fun t ht => (hσ t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hσ t ht).deriv]
      have := H.ang t ht
      rw [cr_eq] at this
      apply div_neg_of_neg_of_pos _ (by have := H.re t ht; positivity)
      linarith
  have hlt := hanti h1 h2 h
  have r1 := H.re s1 h1
  have r2 := H.re s2 h2
  simp only [σ] at hlt
  rw [div_lt_div_iff₀ r2 r1] at hlt
  rw [cr_eq]
  linarith

/-- every nonzero point of the hull lies on a ray through a lobe point, inside it -/
lemma ray (H : LobeHyp x v a L) {w : ℂ} (hw : w ∈ Kl x L) (hne : w ≠ 0) :
    ∃ t ∈ Ioo 0 L, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ w = (r : ℂ) * x t := by
  obtain ⟨a0, aL, hre⟩ := hull_props H hw hne
  have hL := H.hL
  set g : ℝ → ℝ := fun s => cr (x s) w
  have hg : ∀ s ∈ Icc 0 L, HasDerivAt g (cr (v s) w) s := fun s hs => hasDerivAt_cr' w (H.dx s hs)
  have hgc : ContinuousOn g (Icc 0 L) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hvc : ∀ s ∈ Icc 0 L, ContinuousAt (fun s => cr (v s) w) s := fun s hs => by
    have : (fun s => cr (v s) w) = fun s => (v s).re * w.im - (v s).im * w.re := by
      funext s; exact cr_eq _ _
    rw [this]
    have hv := (H.dv s hs).continuousAt
    exact ((Complex.continuous_re.continuousAt.comp hv).mul continuousAt_const).sub
      ((Complex.continuous_im.continuousAt.comp hv).mul continuousAt_const)
  -- near 0
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1
    ((hvc 0 ⟨le_rfl, hL.le⟩).eventually (gt_mem_nhds a0))
  obtain ⟨ε', hε2, hε2'⟩ := Metric.eventually_nhds_iff.1
    ((hvc L ⟨hL.le, le_rfl⟩).eventually (gt_mem_nhds aL))
  set s1 := min (ε / 2) (L / 2)
  set s2 := max (L - ε' / 2) (L / 2)
  have hs1 : 0 < s1 := lt_min (by linarith) (by linarith)
  have hs1L : s1 ≤ L / 2 := min_le_right _ _
  have hs2L : L / 2 ≤ s2 := le_max_right _ _
  have hs2 : s2 < L := max_lt (by linarith) (by linarith)
  have g0 : g 0 = 0 := by simp [g, H.x0, cr_eq]
  have gL : g L = 0 := by simp [g, H.xL, cr_eq]
  have hneg1 : g s1 < 0 := by
    have : StrictAntiOn g (Icc 0 s1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hgc.mono (Icc_subset_Icc le_rfl
          (by linarith)))
      intro u hu
      rw [interior_Icc] at hu
      rw [(hg u ⟨hu.1.le, by linarith [hu.2]⟩).deriv]
      apply hε'
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      linarith [hu.2, min_le_left (ε / 2) (L / 2)]
    have := this (left_mem_Icc.2 hs1.le) (right_mem_Icc.2 hs1.le) hs1
    linarith
  have hpos2 : 0 < g s2 := by
    have : StrictAntiOn g (Icc s2 L) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hgc.mono (Icc_subset_Icc (by linarith)
          le_rfl))
      intro u hu
      rw [interior_Icc] at hu
      rw [(hg u ⟨by linarith [hu.1], hu.2.le⟩).deriv]
      apply hε2'
      rw [Real.dist_eq, abs_of_neg (by linarith [hu.2])]
      linarith [hu.1, le_max_left (L - ε' / 2) (L / 2)]
    have := this (left_mem_Icc.2 hs2.le) (right_mem_Icc.2 hs2.le) hs2
    linarith
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by linarith : s1 ≤ s2)
    (hgc.mono (Icc_subset_Icc hs1.le hs2.le)) ⟨hneg1.le, hpos2.le⟩
  have ht' : t ∈ Ioo 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hxr := H.re t ht'
  refine ⟨t, ht', w.re / (x t).re, div_pos hre hxr, ?_, ?_⟩
  · -- r ≤ 1 from the supporting line at t
    have hH := hull_sub_H H (Ioo_subset_Icc_self ht') hw
    simp only [mem_ofPred_eq] at hH
    have hw' : w = ((w.re / (x t).re : ℝ) : ℂ) * x t := by
      apply Complex.ext
      · simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; field_simp
      · simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        have : g t = 0 := hgt
        simp only [g, cr_eq] at this
        field_simp
        linarith
    rw [hw', show ((w.re / (x t).re : ℝ) : ℂ) * x t - x t = (((w.re / (x t).re) - 1 : ℝ) : ℂ) * x t
        by
      push_cast; ring, cr_ofReal_mul] at hH
    have hc : 0 < cr (v t) (x t) := by rw [cr_swap]; linarith [H.ang t ht']
    by_contra hc'
    push Not at hc'
    have := mul_pos (by linarith : (0 : ℝ) < w.re / (x t).re - 1) hc
    linarith
  · apply Complex.ext
    · simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; field_simp
    · simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      have : g t = 0 := hgt
      simp only [g, cr_eq] at this
      field_simp
      linarith

lemma combo_mem {K : Set ℂ} (hK : Convex ℝ K) (h0 : (0 : ℂ) ∈ K) {X B : ℂ} (hX : X ∈ K) (hB : B ∈ K)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h1 : α + β ≤ 1) : (α : ℂ) * X + (β : ℂ) * B ∈ K := by
  rcases eq_or_lt_of_le (add_nonneg hα hβ) with e | e
  · have ha : α = 0 := by linarith
    have hb : β = 0 := by linarith
    simp [ha, hb, h0]
  have hP := hK hX hB (div_nonneg hα e.le) (div_nonneg hβ e.le) (by field_simp)
  have hQ := hK hP h0 e.le (by linarith : (0 : ℝ) ≤ 1 - (α + β)) (by ring)
  convert hQ using 1
  simp only [Complex.real_smul, smul_zero, add_zero]
  push_cast
  have hne : (α : ℂ) + β ≠ 0 := by exact_mod_cast e.ne'
  field_simp

lemma mem_hull {s : ℝ} (hs : s ∈ Icc 0 L) : x s ∈ Kl x L :=
  subset_convexHull ℝ _ ⟨s, hs, rfl⟩

lemma zero_mem_hull (H : LobeHyp x v a L) : (0 : ℂ) ∈ Kl x L := by
  have := mem_hull (x := x) ⟨le_rfl, H.hL.le⟩; rwa [H.x0] at this

/-- points strictly inside a ray are interior -/
lemma interior_ray (H : LobeHyp x v a L) {t r : ℝ} (ht : t ∈ Ioo 0 L) (hr0 : 0 < r) (hr1 : r < 1) :
    (r : ℂ) * x t ∈ interior (Kl x L) := by
  have hK : Convex ℝ (Kl x L) := convex_convexHull ℝ _
  have h0 := zero_mem_hull H
  set X := x t
  set B := x ((t + L) / 2)
  set C := x (t / 2)
  have hXK : X ∈ Kl x L := mem_hull (Ioo_subset_Icc_self ht)
  have hBK : B ∈ Kl x L := mem_hull ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hCK : C ∈ Kl x L := mem_hull ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have cB : cr X B < 0 := polar H ht ⟨by linarith [ht.1, ht.2],
      by linarith [ht.1, ht.2]⟩ (by linarith [ht.1, ht.2])
  have cC : 0 < cr X C := by
    have hC' : t / 2 ∈ Ioo 0 L := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
    have := polar H hC' ht (by linarith [ht.1])
    rw [cr_swap]; linarith
  -- coordinates
  have decomp : ∀ (Y w : ℂ), cr X Y ≠ 0 →
      w = ((-cr Y w / cr X Y : ℝ) : ℂ) * X + ((cr X w / cr X Y : ℝ) : ℂ) * Y := by
    intro Y w hY
    rw [cr_eq] at hY
    have hinv : (X.re * Y.im - X.im * Y.re) * (X.re * Y.im - X.im * Y.re)⁻¹ = 1 :=
        mul_inv_cancel₀ hY
    apply Complex.ext
    · simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, cr_eq, div_eq_mul_inv]
      linear_combination (-w.re) * hinv
    · simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, cr_eq, div_eq_mul_inv]
      linear_combination (-w.im) * hinv
  set w0 := (r : ℂ) * X
  have hcont : ∀ Y : ℂ, Continuous fun w => (-cr Y w / cr X Y) := fun Y =>
    ((continuous_cr Y).neg).div_const _
  have hcont2 : ∀ Y : ℂ, Continuous fun w => (-cr Y w / cr X Y) + cr X w / cr X Y := fun Y =>
    (hcont Y).add ((continuous_cr X).div_const _)
  have val1 : ∀ Y : ℂ, cr X Y ≠ 0 → -cr Y w0 / cr X Y = r := by
    intro Y hY
    change -cr Y ((r : ℂ) * X) / cr X Y = r
    rw [cr_ofReal_mul, cr_swap Y X]; field_simp
  have val2 : ∀ Y : ℂ, cr X Y ≠ 0 → -cr Y w0 / cr X Y + cr X w0 / cr X Y = r := by
    intro Y hY
    rw [val1 Y hY]
    change r + cr X ((r : ℂ) * X) / cr X Y = r
    have : cr X X = 0 := by rw [cr_eq]; ring
    rw [cr_ofReal_mul, this]; simp
  have e1 : ∀ Y : ℂ, cr X Y ≠ 0 → ∀ᶠ w in 𝓝 w0, 0 < -cr Y w / cr X Y := fun Y hY =>
    (hcont Y).continuousAt.eventually (lt_mem_nhds
        (by change (0 : ℝ) < -cr Y w0 / cr X Y; rw [val1 Y hY]; exact hr0))
  have e2 : ∀ Y : ℂ, cr X Y ≠ 0 → ∀ᶠ w in 𝓝 w0, -cr Y w / cr X Y + cr X w / cr X Y < 1 :=
    fun Y hY => (hcont2 Y).continuousAt.eventually (gt_mem_nhds
        (by change -cr Y w0 / cr X Y + cr X w0 / cr X Y < 1; rw [val2 Y hY]; exact hr1))
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [e1 B cB.ne, e2 B cB.ne, e1 C cC.ne', e2 C cC.ne'] with w hb1 hb2 hc1 hc2
  rcases le_total (cr X w) 0 with hs | hs
  · rw [decomp B w cB.ne]
    exact combo_mem hK h0 hXK hBK hb1.le (div_nonneg_of_nonpos hs cB.le) hb2.le
  · rw [decomp C w cC.ne']
    exact combo_mem hK h0 hXK hCK hc1.le (div_nonneg hs cC.le) hc2.le

lemma hull_closed (H : LobeHyp x v a L) : IsClosed (Kl x L) := by
  have hstar : Kl x L = (fun p : ℝ × ℝ => (p.1 : ℂ) * x p.2) '' (Icc 0 1 ×ˢ Icc 0 L) := by
    ext w
    constructor
    · intro hw
      by_cases hne : w = 0
      · exact ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, H.hL.le⟩⟩,
          by simp only [ofReal_zero, zero_mul]; exact hne.symm⟩
      obtain ⟨t, ht, r, hr0, hr1, rfl⟩ := ray H hw hne
      exact ⟨(r, t), ⟨⟨hr0.le, hr1⟩, Ioo_subset_Icc_self ht⟩, rfl⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
      have hx := mem_hull (x := x) ht
      have := combo_mem (convex_convexHull ℝ _) (zero_mem_hull H) hx hx
        hr.1 le_rfl (by linarith [hr.2])
      simp only [ofReal_zero, zero_mul, add_zero] at this
      exact this
  rw [hstar]
  apply (IsCompact.image_of_continuousOn (isCompact_Icc.prod isCompact_Icc) _).isClosed
  intro p hp
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp continuous_fst.continuousAt)
  exact ((H.dx p.2 hp.2).continuousAt).comp continuous_snd.continuousAt

lemma not_interior (H : LobeHyp x v a L) {t : ℝ} (ht : t ∈ Icc 0 L) : x t ∉ interior (Kl x L) := by
  intro hint
  rw [mem_interior_iff_mem_nhds] at hint
  have hc : Continuous fun ε : ℝ => x t + (ε : ℂ) * (I * v t) := by fun_prop
  have h0 : (fun ε : ℝ => x t + (ε : ℂ) * (I * v t)) 0 = x t := by simp
  have := hc.continuousAt.preimage_mem_nhds (h0 ▸ hint)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 this
  have hm : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have hK := hull_sub_H H ht (hball hm)
  simp only [mem_ofPred_eq, add_sub_cancel_left, cr_ofReal_mul, cr_I_self] at hK
  have := norm_pos_iff.2 (v_ne H ht)
  have : 0 < δ / 2 * ‖v t‖ ^ 2 := by positivity
  linarith

/-- **Abstract lobe theorem.** -/
theorem lobe_convex (H : LobeHyp x v a L) :
    ∃ K : Set ℂ, Convex ℝ K ∧ (interior K).Nonempty ∧ frontier K = x '' Icc 0 L := by
  refine ⟨Kl x L, convex_convexHull ℝ _, ⟨_, interior_ray H (t := L / 2) ⟨by linarith [H.hL],
    by linarith [H.hL]⟩ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)⟩, ?_⟩
  rw [frontier, (hull_closed H).closure_eq]
  ext w
  constructor
  · rintro ⟨hw, hni⟩
    by_cases hne : w = 0
    · exact ⟨0, ⟨le_rfl, H.hL.le⟩, by rw [H.x0, hne]⟩
    obtain ⟨t, ht, r, hr0, hr1, rfl⟩ := ray H hw hne
    rcases eq_or_lt_of_le hr1 with e | e
    · exact ⟨t, Ioo_subset_Icc_self ht, by rw [e]; simp⟩
    · exact absurd (interior_ray H ht hr0 e) hni
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mem_hull ht, not_interior H ht⟩

end Fig8Cvx
