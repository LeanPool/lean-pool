/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Abelian.Weyl
public import LeanPool.OrdinaryChowla.MarkedGraph.Graph
public import LeanPool.OrdinaryChowla.Lift.PolyStatement

/-! # Writing one overlap on its actual cofactor interval

The same integral center works in both orientations. It lies in the
support interval of each dilated test, even if the multiplier happens
to vanish at that center.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped ComplexConjugate

namespace Chowla.Abelian
open Sieve (ePhase ePhase_sub)
open MarkedGraph (width overlap pair position)

variable {ι : Type*} {k h M p q : ℕ} {P : ι → ℝ[X]} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {i j : ι} {B Q : ℝ}

lemma pair_interval (hf : Test k h (z i) B (P i) (f i))
    (hg : Test k h (z j) B (P j) (f j)) (M p q : ℕ) :
    ∃ l r : ℕ, l ≤ r ∧
      (∀ n ∈ Ico l r, z i ≤ q * n ∧ q * n < z i + h ∧ z j ≤ p * n ∧ p * n < z j + h) ∧
      ∃ ψ : ℕ → ℂ, (∀ n, ‖ψ n‖ ≤ 1) ∧
        (∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ B ^ 2 ∧ Function.Periodic ψ d) ∧
        overlap M (f i) (f j) p q =
          phaseSum (taylor (l : ℝ) (Lift.Poly.edge P i j p q)) ψ (r - l) := by
  obtain ⟨u, v, d, hu, _, hv, hd, hdB, ψ, hper, hunit, he⟩ := hf.data
  obtain ⟨u', v', d', hu', _, hv', hd', hdB', φ, hper', hunit', he'⟩ := hg.data
  let F (n : ℕ) := q * n ∈ Ico u v ∧ p * n ∈ Ico u' v'
  have hc (x y z : ℕ) (hx : x ≤ y) (hy : y ≤ z) (h₁ : F x) (h₂ : F z) : F y := by
    have h₃ := Nat.mul_le_mul_left q hx
    have h₄ := Nat.mul_le_mul_left q hy
    have h₅ := Nat.mul_le_mul_left p hx
    have h₆ := Nat.mul_le_mul_left p hy
    simp only [F, mem_Ico] at h₁ h₂ ⊢
    omega
  obtain ⟨l, r, hl, _, hr⟩ := clip M F hc
  refine ⟨l, r, hl, ?_, fun n => ψ (q * (l + n)) * conj (φ (p * (l + n))), ?_,
    ⟨d * d', Nat.mul_pos hd hd', ?_, ?_⟩, ?_⟩
  · intro n hn
    have hs := ((hr n).mp hn).2
    simp only [F, mem_Ico] at hs
    omega
  · intro n
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hunit _)).trans (hunit' _)
  · rw [Nat.cast_mul, sq]
    exact mul_le_mul hdB hdB' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hdB)
  · have h₁ : Function.Periodic (fun n => ψ (q * (l + n))) (d * d') := by
      simpa only [Nat.mul_add] using
        periodic_multiple (periodic_affine hper (q * l) q) (dvd_mul_right d d')
    have h₂ : Function.Periodic (fun n => φ (p * (l + n))) (d * d') := by
      simpa only [Nat.mul_add] using
        periodic_multiple (periodic_affine hper' (p * l) p) (dvd_mul_left d' d)
    exact fun n => congrArg₂ (· * ·) (h₁ n) (congrArg conj (h₂ n))
  · have hsub : Ico l r ⊆ range M := fun n hn => mem_range.mpr ((hr n).mp hn).1
    have hcut : overlap M (f i) (f j) p q = ∑ n ∈ Ico l r, pair (f i) (f j) p q n := by
      symm
      refine sum_subset hsub fun n hn hh => ?_
      have hnot : ¬ F n := fun hfn => hh ((hr n).mpr ⟨mem_range.mp hn, hfn⟩)
      rw [pair, he, he']
      by_cases hn' : q * n ∈ Ico u v
      · have h₁ : p * n ∉ Ico u' v' := fun ha => hnot ⟨hn', ha⟩
        rw [ite_eq_right h₁, map_zero, mul_zero]
      · rw [ite_eq_right hn', zero_mul]
    rw [hcut, sum_Ico_eq_sum_range]
    refine sum_congr rfl fun n hn => ?_
    have hu₁ : l + n ∈ Ico l r := mem_Ico.mpr ⟨by omega, by have := mem_range.mp hn;omega⟩
    obtain ⟨h₁, h₂⟩ := ((hr _).mp hu₁).2
    rw [pair, he, he', ite_eq_left h₁, ite_eq_left h₂]
    simp only [Lift.Poly.edge, taylor_eval, eval_sub, eval_comp, eval_mul, eval_C, eval_X,
      ePhase_sub, Nat.cast_add, Nat.cast_mul, map_mul, starRingEnd_apply, add_comm (l : ℝ)]
    ring

lemma center_near {u n : ℕ} (hh : 0 < (h : ℝ)) (hQ : 0 < Q) (hq : Q ≤ q)
    (hl : u ≤ q * n) (hr : q * n < u + h) :
    |(n : ℝ) - (100 * h : ℝ) * position h u / q| ≤ (100 * h : ℝ) / Q := by
  have hq' := hQ.trans_le hq
  have he : (100 * h : ℝ) * position h u = u := by unfold position; field_simp
  have h₁ : (u : ℝ) ≤ q * (n : ℝ) := by exact_mod_cast hl
  have h₂ : q * (n : ℝ) < (u : ℝ) + h := by exact_mod_cast hr
  rw [he, ← mul_div_cancel_left₀ (n : ℝ) hq'.ne', ← sub_div, abs_div, abs_of_pos hq']
  exact div_le_div₀ (by positivity) (abs_le.mpr (by constructor <;> linarith)) hQ hq

lemma length_le {u l r : ℕ} (hQ : 0 < Q) (hq : Q ≤ q)
    (hw : 1 ≤ width h Q) (hl : l < r)
    (hs : ∀ n ∈ Ico l r, u ≤ q * n ∧ q * n < u + h) :
    (↑(r - l : ℕ) : ℝ) ≤ 2 * width h Q := by
  have h₁ := (hs l (mem_Ico.mpr ⟨le_rfl, hl⟩)).1
  have h₂ := (hs (r - 1) (mem_Ico.mpr ⟨by omega, by omega⟩)).2
  have h₃ : q * ((r - 1) - l) ≤ h := by rw [Nat.mul_sub];omega
  have h₄ : (↑((r - 1) - l : ℕ) : ℝ) ≤ width h Q := by
    rw [width, le_div_iff₀ hQ, mul_comm]
    exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans (by exact_mod_cast h₃)
  rw [show r - l = ((r - 1) - l) + 1 by omega, Nat.cast_add, Nat.cast_one]
  linarith

lemma degree_edge (hp : (P i).natDegree ≤ k) (hr : (P j).natDegree ≤ k)
    (p q : ℕ) (x : ℝ) :
    (taylor x (Lift.Poly.edge P i j p q)).natDegree ≤ k := by
  rw [natDegree_taylor, Lift.Poly.edge]
  exact (natDegree_sub_le _ _).trans (max_le (by simpa using degree_affine hp q 0)
    (by simpa using degree_affine hr p 0))

/-- The origin returned here is integral. In particular the irrational
parts of the Taylor coefficients can use one denominator independent
of the distance from the origin of the original polynomial. -/
theorem pair_bias (hf : Test k h (z i) B (P i) (f i))
    (hg : Test k h (z j) B (P j) (f j)) (hB : 2 ≤ B)
    (hh : 0 < (h : ℝ)) (hQ : 0 < Q) (hp : Q ≤ p) (hq : Q ≤ q)
    (hw : 1 ≤ width h Q) (hs : width h Q ≤ B * ‖overlap M (f i) (f j) p q‖) :
    ∃ (m : ℤ) (N : ℕ) (ψ : ℕ → ℂ),
      |(m : ℝ) - (100 * h : ℝ) * position h (z i) / q| ≤ (100 * h : ℝ) / Q ∧
      |(m : ℝ) - (100 * h : ℝ) * position h (z j) / p| ≤ (100 * h : ℝ) / Q ∧
      width h Q ≤ B * N ∧
      Bias (taylor (m : ℝ) (Lift.Poly.edge P i j p q)) ψ N (B ^ 2) := by
  obtain ⟨l, r, hl, hh', ψ, hu, hper, he⟩ := pair_interval (z := z) (P := P) (f := f) hf hg M p q
  rw [he] at hs
  have hb : 0 < B := by linarith
  have hn := hs.trans (mul_le_mul_of_nonneg_left (phaseSum_le hu _ _) hb.le)
  have hl' : l < r := by
    by_contra! hn'
    rw [Nat.sub_eq_zero_of_le hn', Nat.cast_zero, mul_zero] at hn
    linarith
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hh' l (mem_Ico.mpr ⟨le_rfl, hl'⟩)
  refine ⟨l, r - l, ψ, ?_, ?_, hn, hu, hper, ?_⟩
  · rw [Int.cast_natCast]
    exact center_near hh hQ hq h₁ h₂
  · rw [Int.cast_natCast]
    exact center_near hh hQ hp h₃ h₄
  · rw [Int.cast_natCast, sq, mul_assoc]
    have hlen := length_le hQ hq hw hl' (u := z i)
      (fun n hn => ⟨(hh' n hn).1, (hh' n hn).2.1⟩)
    exact hlen.trans (mul_le_mul hB hs (zero_le_one.trans hw) hb.le)

end Chowla.Abelian

end

/-! # A common origin and denominator for the coefficients on one edge -/

noncomputable section
open Finset Polynomial

namespace Chowla.Abelian
open MarkedGraph (width overlap position)
open Lift (Near)

variable {α : Type*} {k h M p q b : ℕ} {P : α → ℝ[X]} {z : α → ℕ}
  {f : α → ℕ → ℂ} {i j : α} {B Q L : ℝ}

/-- A symmetric form of the coefficient condition. -/
def Edge (k h b : ℕ) (Q L : ℝ) (P : α → ℝ[X]) (z : α → ℕ)
    (i j : α) (p q : ℕ) : Prop :=
  ∃ m : ℤ, |(m : ℝ) - (100 * h : ℝ) * position h (z i) / q| ≤ (100 * h : ℝ) / Q ∧
    |(m : ℝ) - (100 * h : ℝ) * position h (z j) / p| ≤ (100 * h : ℝ) / Q ∧
    ∀ s : ℕ, 0 < s → s ≤ k →
      Near ((b : ℝ) * (taylor (m : ℝ) (Lift.Poly.edge P i j p q)).coeff s)
        (L * (Q / (100 * h)) ^ s)

lemma Edge.symm (e : Edge k h b Q L P z i j p q) :
    Edge k h b Q L P z j i q p := by
  obtain ⟨m, h₁, h₂, hc⟩ := e
  refine ⟨m, h₂, h₁, fun s hs hs' => ?_⟩
  have he : Lift.Poly.edge P j i q p = -Lift.Poly.edge P i j p q := by
    rw [Lift.Poly.edge, Lift.Poly.edge, neg_sub]
  rw [he, map_neg, coeff_neg, mul_neg]
  exact (hc s hs hs').neg

/-- There is a single cost exponent for both the denominator and all
the coefficient errors, independent of the endpoint and the labels. -/
theorem edge_estimate (k : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {α : Type*} {h M p q : ℕ} {B Q : ℝ}
      {P : α → ℝ[X]} {z : α → ℕ} {f : α → ℕ → ℂ} {i j : α},
      Test k h (z i) B (P i) (f i) → Test k h (z j) B (P j) (f j) →
      2 ≤ B → 0 < (h : ℝ) → 0 < Q → Q ≤ p → Q ≤ q → B ^ K ≤ width h Q →
      width h Q ≤ B * ‖overlap M (f i) (f j) p q‖ →
      ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ B ^ K ∧ Edge k h b Q (B ^ K) P z i j p q := by
  obtain ⟨A, hA, hw⟩ := inverse_weyl k
  let K := 2 * A + 8 * k + 1
  have hK : 2 * A + 1 ≤ K := by unfold K;omega
  refine ⟨K, by omega, ?_⟩
  intro α h M p q B Q P z f i j hf hg hB hh hQ hp hq hsize hs
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  obtain ⟨m, N, ψ, h₁, h₂, hN, hbias⟩ := pair_bias (P := P) (z := z) (f := f)
    hf hg hB hh hQ hp hq ((one_le_pow₀ hb').trans hsize) hs
  have hl : (B ^ 2) ^ A ≤ N := by
    apply le_of_mul_le_mul_left _ hb
    rw [← pow_mul, ← pow_succ']
    exact (pow_le_pow_right₀ hb' hK).trans (hsize.trans hN)
  have hn : 0 < (N : ℝ) := (by positivity : 0 < (B ^ 2) ^ A).trans_le hl
  obtain ⟨b, hb₁, hb₂, hc⟩ := hw (hB.trans (le_self_pow₀ hb' (by decide : 2 ≠ 0)))
    hl (degree_edge (P := P) hf.degree hg.degree _ _ _) hbias
  rw [← pow_mul] at hb₂
  refine ⟨b, hb₁, hb₂.trans (pow_le_pow_right₀ hb' (by omega)), m, h₁, h₂, ?_⟩
  intro s hs hs'
  have he := hc s hs hs'
  rw [← pow_mul] at he
  have hc₁ : 100 ≤ B ^ 7 :=
    le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ 7) (pow_le_pow_left₀ (by norm_num) hB _)
  have hc₂ : 100 * (h : ℝ) / Q ≤ B ^ 8 * N := by
    rw [mul_div_assoc, show B ^ 8 = B ^ 7 * B from pow_succ _ _, mul_assoc]
    exact mul_le_mul hc₁ hN (by positivity) (by positivity)
  have hsK : 0 + 2 * A + 8 * s ≤ K := by unfold K;omega
  have ht := rescale hb' hn (by positivity) hc₂ (d := 1) (b := 0)
    (by simp) hsK he
  rw [one_mul, div_eq_mul_inv, ← inv_pow, inv_div] at ht
  exact ht

end Chowla.Abelian
