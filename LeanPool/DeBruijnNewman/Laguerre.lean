/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import LeanPool.DeBruijnNewman.Defs
public import Mathlib.Tactic.Lemma
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Laguerre's theorem (milestone A7)

For `a ≥ 0`, the map `p ↦ p − a·p''` preserves polynomials with only real zeros.

Proof: `p − a p'' = (1 + bD)(1 − bD) p` with `b = √a`, and each factor `1 + cD` (`c` real)
preserves real zeros: off the real axis, `Im(p'/p)(w) = −Im w · Σ_k 1/|w − x_k|² ≠ 0`, whereas
`p + c p' = 0` would force `p'/p = −1/c`, which is real.
-/

@[expose] public section

open Complex Polynomial

noncomputable section

namespace DBN

/-- `∏_{a ∈ s} (X − a)`. -/
abbrev rootProd (s : Multiset ℂ) : ℂ[X] := (s.map (fun a ↦ X - C a)).prod

/-- The imaginary part of the logarithmic derivative, for real roots. -/
lemma rootProd_logDeriv_im {s : Multiset ℂ} (hs : ∀ a ∈ s, a.im = 0) {w : ℂ} (hw : w.im ≠ 0) :
    (rootProd s).eval w ≠ 0 ∧
    ((derivative (rootProd s)).eval w / (rootProd s).eval w).im =
      -w.im * (s.map (fun a ↦ 1 / normSq (w - a))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [rootProd]
  | cons a s ih =>
    have ha : a.im = 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, b.im = 0 := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    obtain ⟨h0, h1⟩ := ih hs'
    have hwa : w - a ≠ 0 := by
      intro h
      apply hw
      have := congrArg Complex.im h
      simpa [ha] using this
    set Q := rootProd s with hQ
    have hprod : rootProd (a ::ₘ s) = (X - C a) * Q := by
      simp [rootProd, hQ]
    rw [hprod]
    refine ⟨?_, ?_⟩
    · rw [eval_mul]
      simpa [eval_sub, eval_X, eval_C] using mul_ne_zero hwa h0
    · rw [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_mul]
      simp only [eval_sub, eval_X, eval_C]
      have hsplit : (Q.eval w + (w - a) * (derivative Q).eval w) / ((w - a) * Q.eval w) =
          (w - a)⁻¹ + (derivative Q).eval w / Q.eval w := by
        field_simp
      rw [hsplit, add_im, h1, inv_im, Multiset.map_cons, Multiset.sum_cons]
      have him : (w - a).im = w.im := by simp [ha]
      rw [him]
      ring

/-- The polynomial has only real zeros (as a function). -/
lemma ne_zero_of_onlyRealZeros {p : ℂ[X]} (hp : OnlyRealZeros (fun z ↦ p.eval z)) : p ≠ 0 := by
  rintro rfl
  have := hp I (by simp)
  simp at this

/-- `p'(w)/p(w)` has imaginary part `−Im w · Σ 1/|w − x_k|²` when the zeros of `p` are real. -/
lemma logDeriv_im_of_onlyRealZeros {p : ℂ[X]} (hp : OnlyRealZeros (fun z ↦ p.eval z)) {w : ℂ}
    (hw : w.im ≠ 0) :
    p.eval w ≠ 0 ∧ ((derivative p).eval w / p.eval w).im =
      -w.im * (p.roots.map (fun a ↦ 1 / normSq (w - a))).sum := by
  have hp0 := ne_zero_of_onlyRealZeros hp
  have hroots : ∀ a ∈ p.roots, a.im = 0 := fun a ha ↦ hp a ((mem_roots hp0).mp ha)
  have hfac : C p.leadingCoeff * rootProd p.roots = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  obtain ⟨h0, h1⟩ := rootProd_logDeriv_im hroots hw
  have hev : p.eval w = p.leadingCoeff * (rootProd p.roots).eval w := by
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C]
  have hdev : (derivative p).eval w =
      p.leadingCoeff * (derivative (rootProd p.roots)).eval w := by
    conv_lhs => rw [← hfac]
    rw [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
  refine ⟨?_, ?_⟩
  · rw [hev]
    exact mul_ne_zero hlc h0
  · rw [hev, hdev, mul_div_mul_left _ _ hlc, h1]

/-- **Laguerre, one factor:** `p ↦ p + c p'` (`c` real) preserves real zeros. -/
theorem onlyRealZeros_add_smul_derivative (p : ℂ[X]) (c : ℝ)
    (hp : OnlyRealZeros (fun z ↦ p.eval z)) :
    OnlyRealZeros (fun z ↦ (p + (c : ℂ) • derivative p).eval z) := by
  intro w hw
  by_contra him
  obtain ⟨h0, h1⟩ := logDeriv_im_of_onlyRealZeros hp him
  simp only [eval_add, eval_smul, smul_eq_mul] at hw
  set L := (derivative p).eval w / p.eval w with hL
  -- `p(w) + c p'(w) = 0` gives `c L = −1`.
  have hcL : (c : ℂ) * L = -1 := by
    rw [hL, ← mul_div_assoc, div_eq_iff h0]
    linear_combination hw
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hcL
  -- Hence `c · Im L = 0`, and so `Im L = 0`.
  have hLim : L.im = 0 := by
    have := congrArg Complex.im hcL
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, neg_im, one_im, neg_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hc
  -- But `Im L = −Im w · Σ 1/|w − x_k|²`, with a positive sum (there is at least one root).
  have hp0 := ne_zero_of_onlyRealZeros hp
  rcases Multiset.empty_or_exists_mem p.roots with hr | ⟨a, ha⟩
  · -- no roots: `p` is constant and `p'(w) = 0`, so `p(w) = 0`, a contradiction
    have hdeg : p.natDegree = 0 := by
      rw [← IsAlgClosed.card_roots_eq_natDegree, hr, Multiset.card_zero]
    rw [eq_C_of_natDegree_eq_zero hdeg] at hw h0
    exact h0 (by simpa using hw)
  · have hpos : 0 < (p.roots.map (fun a ↦ 1 / normSq (w - a))).sum := by
      have hnn : ∀ x ∈ p.roots.map (fun a ↦ 1 / normSq (w - a)), 0 ≤ x := by
        intro x hx
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx
        exact one_div_nonneg.mpr (normSq_nonneg _)
      have hwa : w - a ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        rw [h] at him
        exact him (hp a ((mem_roots hp0).mp ha))
      have hterm : 0 < 1 / normSq (w - a) := by
        exact one_div_pos.mpr (normSq_pos.mpr hwa)
      exact lt_of_lt_of_le hterm
        (Multiset.single_le_sum hnn _ (Multiset.mem_map_of_mem _ ha))
    rw [hLim] at h1
    have : w.im * (p.roots.map (fun a ↦ 1 / normSq (w - a))).sum = 0 := by linarith
    exact him ((mul_eq_zero.mp this).resolve_right hpos.ne')

/-- **A7 (Laguerre).** For `a ≥ 0`, `p ↦ p − a p''` preserves real zeros. -/
theorem onlyRealZeros_sub_smul_derivative_two (p : ℂ[X]) {a : ℝ} (ha : 0 ≤ a)
    (hp : OnlyRealZeros (fun z ↦ p.eval z)) :
    OnlyRealZeros (fun z ↦ (p - (a : ℂ) • derivative (derivative p)).eval z) := by
  set b := Real.sqrt a
  have hb : (b : ℂ) * (b : ℂ) = (a : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt ha]
  set q := p + ((-b : ℝ) : ℂ) • derivative p with hq
  have hq0 : OnlyRealZeros (fun z ↦ q.eval z) := onlyRealZeros_add_smul_derivative p (-b) hp
  have hfin := onlyRealZeros_add_smul_derivative q b hq0
  have heq : q + (b : ℂ) • derivative q = p - (a : ℂ) • derivative (derivative p) := by
    rw [hq, derivative_add, derivative_smul, ← hb, ofReal_neg]
    module
  rwa [heq] at hfin

end DBN
