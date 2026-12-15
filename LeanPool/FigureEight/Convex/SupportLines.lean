/-
Copyright (c) 2026 Xuanji. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji
-/
module

public import LeanPool.FigureEight.Convex.TangentAngle
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Planar convexity of a lobe: tangent lines are supporting lines; the convex hull

Planar convexity of a lobe: tangent lines are supporting lines; the convex hull.
-/

@[expose] public section

open ComplexConjugate

namespace Fig8Cvx

open ComplexConjugate Set Complex Filter Topology

variable {x v a : ℝ → ℂ} {L : ℝ}

lemma cr_sub_right (p q w : ℂ) : cr p (q - w) = cr p q - cr p w :=
    by simp only [cr_eq, sub_re, sub_im]; ring
lemma cr_add_right (p q w : ℂ) : cr p (q + w) = cr p q + cr p w :=
    by simp only [cr_eq, add_re, add_im]; ring
lemma cr_neg_right (p q : ℂ) : cr p (-q) = -cr p q := by simp only [cr_eq, neg_re, neg_im]; ring
lemma cr_swap (p q : ℂ) : cr p q = -cr q p := by simp only [cr_eq]; ring
lemma cr_zero_right (p : ℂ) : cr p 0 = 0 := by simp [cr_eq]
lemma cr_ofReal_mul (p q : ℂ) (r : ℝ) : cr p ((r : ℂ) * q) = r * cr p q := by
  simp only [cr_eq, mul_re, mul_im, ofReal_re, ofReal_im]; ring
lemma cr_ofReal_mul_left (p q : ℂ) (r : ℝ) : cr ((r : ℂ) * p) q = r * cr p q := by
  simp only [cr_eq, mul_re, mul_im, ofReal_re, ofReal_im]; ring
lemma cr_I_self (p : ℂ) : cr p (I * p) = ‖p‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; simp only [cr_eq, mul_re, mul_im, I_re, I_im]; ring

lemma continuous_cr (p : ℂ) : Continuous (cr p) := by
  have : cr p = fun w => p.re * w.im - p.im * w.re := by funext w; exact cr_eq p w
  rw [this]; fun_prop

lemma fwdP (H : LobeHyp x v a L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    ∀ s1 ∈ Ioo t L, 0 ≤ cr (v t) (v s1) → ∀ s2 ∈ Ioc s1 L, 0 < cr (v t) (v s2) := by
  intro s1 hs1 h1 s2 hs2
  have hs1' : s1 ∈ Icc 0 L := ⟨by linarith [ht.1, hs1.1], hs1.2.le⟩
  have hs2' : s2 ∈ Icc 0 L := ⟨by linarith [ht.1, hs1.1, hs2.1], hs2.2⟩
  rw [cr_sin H hs1' ht] at h1
  rw [cr_sin H hs2' ht]
  have n1 : 0 < ‖v t‖ * ‖v s1‖ := mul_pos (norm_pos_iff.2 (v_ne H ht)) (norm_pos_iff.2 (v_ne H
      hs1'))
  have n2 : 0 < ‖v t‖ * ‖v s2‖ := mul_pos (norm_pos_iff.2 (v_ne H ht)) (norm_pos_iff.2 (v_ne H
      hs2'))
  have hsin1 : 0 ≤ Real.sin (φ v s1 - φ v t) := (mul_nonneg_iff_of_pos_left n1).1 h1
  have a1 : φ v s1 < φ v t := phi_anti H ht hs1' hs1.1
  have a2 : φ v s2 < φ v s1 := phi_anti H hs1' hs2' hs2.1
  have b1 := phi_lt_pi H ht
  have b2 := phi_gt (v := v) s2
  have hΔ1 : φ v s1 - φ v t ≤ -Real.pi := by
    by_contra hc
    push Not at hc
    have := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hc
    linarith
  have : 0 < Real.sin (φ v s2 - φ v t) := by
    rw [← Real.sin_add_two_pi]
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  exact mul_pos n2 this

lemma bwdP (H : LobeHyp x v a L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    ∀ s1 ∈ Ioo 0 t, cr (v t) (v s1) ≤ 0 → ∀ s2 ∈ Ico 0 s1, cr (v t) (v s2) < 0 := by
  intro s1 hs1 h1 s2 hs2
  have hs1' : s1 ∈ Icc 0 L := ⟨hs1.1.le, by linarith [ht.2, hs1.2]⟩
  have hs2' : s2 ∈ Icc 0 L := ⟨hs2.1, by linarith [ht.2, hs1.2, hs2.2]⟩
  rw [cr_sin H hs1' ht] at h1
  rw [cr_sin H hs2' ht]
  have n1 : 0 < ‖v t‖ * ‖v s1‖ := mul_pos (norm_pos_iff.2 (v_ne H ht)) (norm_pos_iff.2 (v_ne H
      hs1'))
  have n2 : 0 < ‖v t‖ * ‖v s2‖ := mul_pos (norm_pos_iff.2 (v_ne H ht)) (norm_pos_iff.2 (v_ne H
      hs2'))
  have hsin1 : Real.sin (φ v s1 - φ v t) ≤ 0 := by
    by_contra hc; push Not at hc
    have := mul_pos n1 hc; linarith
  have a1 : φ v t < φ v s1 := phi_anti H hs1' ht hs1.2
  have a2 : φ v s1 < φ v s2 := phi_anti H hs2' hs1' hs2.2
  have b1 := phi_lt_pi H hs2'
  have b2 := phi_gt (v := v) t
  have hΔ1 : Real.pi ≤ φ v s1 - φ v t := by
    by_contra hc
    push Not at hc
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith) hc
    linarith
  have : Real.sin (φ v s2 - φ v t) < 0 := by
    rw [← Real.sin_sub_two_pi]
    apply Real.sin_neg_of_neg_of_neg_pi_lt <;> linarith
  exact mul_neg_of_pos_of_neg n2 this

lemma hfun_deriv (H : LobeHyp x v a L) (t : ℝ) :
    ∀ s ∈ Icc 0 L, HasDerivAt (fun s => cr (v t) (x s - x t)) (cr (v t) (v s)) s := fun s hs =>
  hasDerivAt_cr (v t) ((H.dx s hs).sub_const (x t))

lemma endv (H : LobeHyp x v a L) {t : ℝ} (ht : t ∈ Icc 0 L) : cr (v t) (0 - x t) ≤ 0 := by
  rw [zero_sub, cr_neg_right, cr_swap, neg_neg]
  rcases eq_or_lt_of_le ht.1 with e | e
  · rw [← e, H.x0, cr_eq]; simp
  rcases eq_or_lt_of_le ht.2 with e' | e'
  · rw [e', H.xL, cr_eq]; simp
  exact (H.ang t ⟨e, e'⟩).le

lemma claimA (H : LobeHyp x v a L) {t s : ℝ} (ht : t ∈ Icc 0 L) (hs : s ∈ Icc 0 L) :
    cr (v t) (x s - x t) ≤ 0 := by
  rcases lt_trichotomy s t with h | h | h
  · rcases eq_or_lt_of_le hs.1 with e | e
    · rw [← e, H.x0]; exact endv H ht
    have := no_int_max' (fun u hu => hfun_deriv H t u ⟨hu.1, hu.2.trans ht.2⟩) (bwdP H ht) s ⟨e, h⟩
    simp only [H.x0, sub_self, cr_zero_right] at this
    have h2 := endv H ht
    exact (this.trans_le (max_le h2 le_rfl)).le
  · rw [h, sub_self, cr_zero_right]
  · rcases eq_or_lt_of_le hs.2 with e | e
    · rw [e, H.xL]; exact endv H ht
    have := no_int_max (fun u hu => hfun_deriv H t u ⟨ht.1.trans hu.1, hu.2⟩) (fwdP H ht) s ⟨h, e⟩
    simp only [H.xL, sub_self, cr_zero_right] at this
    have h2 := endv H ht
    exact (this.trans_le (max_le le_rfl h2)).le

lemma strict0 (H : LobeHyp x v a L) {s : ℝ} (hs : s ∈ Ioo 0 L) : cr (v 0) (x s) < 0 := by
  have := no_int_max (fun u hu => hfun_deriv H 0 u ⟨hu.1, hu.2⟩) (fwdP H ⟨le_rfl, H.hL.le⟩) s hs
  simpa [H.xL, H.x0, cr_zero_right] using this

lemma strictL (H : LobeHyp x v a L) {s : ℝ} (hs : s ∈ Ioo 0 L) : cr (v L) (x s) < 0 := by
  have := no_int_max' (fun u hu => hfun_deriv H L u ⟨hu.1, hu.2⟩) (bwdP H ⟨H.hL.le, le_rfl⟩) s hs
  simpa [H.xL, H.x0, cr_zero_right] using this

/-! ### the convex hull -/

lemma convex_half (c p : ℂ) : Convex ℝ {w : ℂ | cr c (w - p) ≤ 0} := by
  have hlin : IsLinearMap ℝ (cr c) := by
    constructor
    · intro w1 w2; exact cr_add_right c w1 w2
    · intro r w; rw [Complex.real_smul, cr_ofReal_mul, smul_eq_mul]
  have e : {w : ℂ | cr c (w - p) ≤ 0} = {w : ℂ | cr c w ≤ cr c p} := by
    ext w; simp only [mem_ofPred_eq, cr_sub_right, sub_nonpos]
  rw [e]; exact convex_halfSpace_le hlin _

lemma convex_S0 (c : ℂ) : Convex ℝ ({w : ℂ | cr c w < 0} ∪ {0}) := by
  intro w1 h1 w2 h2 α β hα hβ hab
  simp only [mem_union, mem_ofPred_eq, mem_singleton_iff] at h1 h2 ⊢
  rw [Complex.real_smul, Complex.real_smul]
  rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
  · left; rw [cr_add_right, cr_ofReal_mul, cr_ofReal_mul]
    rcases eq_or_lt_of_le hα with e | e
    · rw [← e] at hab ⊢; rw [zero_add] at hab; rw [hab]; linarith
    · nlinarith
  · rcases eq_or_lt_of_le hα with e | e
    · right; rw [← e]; simp
    · left; rw [mul_zero, add_zero, cr_ofReal_mul]; exact mul_neg_of_pos_of_neg e h1
  · rcases eq_or_lt_of_le hβ with e | e
    · right; rw [← e]; simp
    · left; rw [mul_zero, zero_add, cr_ofReal_mul]; exact mul_neg_of_pos_of_neg e h2
  · right; simp

variable (x L) in
/-- the convex set bounded by the lobe -/
noncomputable def Kl : Set ℂ := convexHull ℝ (x '' Icc 0 L)

lemma hull_sub_H (H : LobeHyp x v a L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    Kl x L ⊆ {w | cr (v t) (w - x t) ≤ 0} := by
  apply convexHull_min _ (convex_half _ _)
  rintro _ ⟨s, hs, rfl⟩
  exact claimA H ht hs

lemma hull_sub_S0 (H : LobeHyp x v a L) {t : ℝ} (ht : t = 0 ∨ t = L) :
    Kl x L ⊆ {w | cr (v t) w < 0} ∪ {0} := by
  apply convexHull_min _ (convex_S0 _)
  rintro _ ⟨s, hs, rfl⟩
  rcases eq_or_lt_of_le hs.1 with e | e
  · right; rw [← e, H.x0]; rfl
  rcases eq_or_lt_of_le hs.2 with e' | e'
  · right; rw [e', H.xL]; rfl
  left
  rcases ht with rfl | rfl
  · exact strict0 H ⟨e, e'⟩
  · exact strictL H ⟨e, e'⟩

lemma hull_props (H : LobeHyp x v a L) {w : ℂ} (hw : w ∈ Kl x L) (hne : w ≠ 0) :
    cr (v 0) w < 0 ∧ cr (v L) w < 0 ∧ 0 < w.re := by
  have h0 := hull_sub_S0 H (Or.inl rfl) hw
  have hL := hull_sub_S0 H (Or.inr rfl) hw
  simp only [mem_union, mem_ofPred_eq, mem_singleton_iff] at h0 hL
  have a0 := h0.resolve_right hne
  have aL := hL.resolve_right hne
  refine ⟨a0, aL, ?_⟩
  rw [H.vL, cr_eq] at aL
  rw [cr_eq] at a0
  simp only [neg_re, conj_re, neg_im, conj_im, neg_neg] at aL
  have := H.v0im
  nlinarith

end Fig8Cvx
