/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Chains.Lemma6_2Batch

/-! # Lemma 6.2 for abstract chain families -/

@[expose] public section

namespace Halving
namespace Lemma62

open Finset Real

theorem lemma6_2_abstract :
    ∀ p : ℝ, 1 < p → ∃ c2 : ℝ, 0 < c2 ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ c3 : ℝ, 0 < c3 ∧
    ∀ q : ℝ, p < q → q ≤ p + 1 → ∀ (C10 C4 C5 : ℝ) (C3 : ℝ → ℝ), ∃ K : ℝ, ∀ u0 : ℝ, 0 ≤ u0 →
    ∀ (n : ℕ) (pr r a b' : Fin n → ℝ) (rI : ℝ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
      (ν : Φ → ℝ) (cell : Φ → Fin n) (z : Φ → ℝ) (F : Finset Φ) (act dst : Φ → Φ → ℝ),
    (∀ J, 0 ≤ pr J) → ∑ J, pr J = 1 →
    (∀ J, pr J = ∑ f ∈ univ.filter (fun f => cell f = J), ν f) → (∀ f, 0 ≤ ν f) →
    0 < rI → (∀ J, 0 < pr J → 0 < r J) →
    (∀ J, 0 ≤ a J) → (∀ J, 0 ≤ b' J) → (∀ J, a J ≤ r J) → (∀ J, r J ≤ a J + b' J) →
    ∑ J, b' J ≤ rI →
    (∀ f f', 0 ≤ act f f') → (∀ f f', 0 ≤ dst f f') →
    ∑ J, r J ^ q ≤ C10 * rI ^ q →
    α ≤ ∑ f ∈ F, ν f → (∀ f ∈ F, z f ≠ 0) →
    (∀ D : Bool × ℤ, ∑ f ∈ F.filter (fun f => dyadicRange (z f) = D), ν f ≤ (2:ℝ) ^ (-u0)) →
    ∑ J ∈ univ.filter (fun J => (2:ℝ) ^ (-(c2 * u0)) < pr J), pr J ≤ α / 4 →
    (∀ (k : ℕ) (f : Fin (k + 1) → Φ), StrictMono (cell ∘ f) →
      ∑ i : Fin k, act (f i.castSucc) (f i.succ) ^ q ≤ C4 * rI ^ q) →
    (∀ (f f' : Φ) (S : Finset (Fin n)) (u : ℝ), 0 ≤ u →
      (∀ J ∈ S, cell f < J ∧ J < cell f' ∧ a J ≤ u) →
      ∑ J ∈ S, a J ^ q ≤ C5 * act f f' * max (dst f f') u ^ (q - 1)) →
    (∀ ξ : ℝ, 0 < ξ → ∀ (k : ℕ) (f : Fin (k + 1) → Φ), StrictMono (cell ∘ f) →
      (∀ i, f i ∈ F) → Function.Injective (fun i => dyadicRange (z (f i))) →
      ∑ i : Fin k, dst (f i.castSucc) (f i.succ) ≤ C3 ξ * ((k : ℝ) + 1) ^ ξ * rI) →
    (1 / q) * ∑ J, pr J * (-logb 2 (pr J)) + c3 * u0 - K ≤
      ∑ J, pr J * logb 2 (rI / r J) := by
  intro p hp
  refine ⟨2 * p + 3, by linarith, fun α hα hα1 => ?_⟩
  have hc4 : 0 < c4 p := by
    have h1 : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    unfold c4 a0
    apply mul_pos <;> linarith
  refine ⟨c4 p * α / (3 * (p + 1)), by positivity, fun q hpq hq1 C10 C4 C5 C3 => ?_⟩
  set C10' : ℝ := max C10 1 with hC10'def
  set C4' : ℝ := max C4 0 with hC4'def
  set C5' : ℝ := max C5 0 with hC5'def
  set C3' : ℝ := max (C3 (xi p)) 0 with hC3'def
  set C6 : ℝ := 2 ^ (p + 1) * (C5' * (2 * C4' + 1) + 1) with hC6def
  set B : ℝ := C10' + 7 + 12 * C3' with hBdef
  set U0 : ℝ := max 0 (logb 2 (12 * B / (5 * α)) / xi p) with hU0def
  have hC10' : 1 ≤ C10' := le_max_right _ _
  have hC4' : 0 ≤ C4' := le_max_right _ _
  have hC5' : 0 ≤ C5' := le_max_right _ _
  have hC3' : 0 ≤ C3' := le_max_right _ _
  have hC6 : 0 ≤ C6 := by
    rw [hC6def]
    apply mul_nonneg (by positivity)
    nlinarith [mul_nonneg hC5' (show 0 ≤ 2 * C4' + 1 by linarith)]
  have hB : 0 < B := by linarith
  have hU0 : 0 ≤ U0 := le_max_left _ _
  have hlogW : logb 2 C10' ≤ logb 2 (C10' + C6) :=
    logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hlogC : 0 ≤ logb 2 C10' := logb_nonneg (by norm_num) hC10'
  refine ⟨c4 p * α / (3 * (p + 1)) * U0 + logb 2 (C10' + C6), ?_⟩
  intro u0 hu0 n pr r a b' rI Φ _ _ ν cell z G act dst hpr0 hpr1 hprν hν hrI hrpos ha0 hb0 har
    hrab hbsum hact hdst h10 hG _hz hdyadicRange h14 h4 h5 h3
  have hq0 : 0 < q := by linarith
  have hrIq : 0 < rI ^ q := rpow_pos_of_pos hrI q
  have hr0 : ∀ J, 0 ≤ r J := fun J => (ha0 J).trans (har J)
  have h10' : ∑ J, r J ^ q ≤ C10' * rI ^ q :=
    h10.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrIq.le)
  have hq1' : 1 / q ≤ 1 := by rw [div_le_one hq0]; linarith
  have hq0' : 0 < 1 / q := by positivity
  set H := ∑ J, pr J * (-logb 2 (pr J)) with hH
  set S := ∑ J, pr J * logb 2 (rI / r J) with hS
  have hc3 : 0 ≤ c4 p * α / (3 * (p + 1)) := by positivity
  have hW0 : 0 ≤ logb 2 (C10' + C6) := hlogC.trans hlogW
  by_cases hU : u0 < U0
  · have hbase := weighted pr r (C10 := C10') (C6 := 0) (c := 0) ∅ hpr0 hpr1 hr0 hrpos hrI hq0
      (by linarith) le_rfl h10' (by simp)
    simp only [sum_empty, mul_zero, add_zero] at hbase
    rw [← hH, ← hS] at hbase
    have h1 : c4 p * α / (3 * (p + 1)) * u0 ≤ c4 p * α / (3 * (p + 1)) * U0 :=
      mul_le_mul_of_nonneg_left hU.le hc3
    have h2 : 1 / q * logb 2 C10' ≤ logb 2 (C10' + C6) := by
      have := mul_le_mul_of_nonneg_right hq1' hlogC
      linarith
    nlinarith
  · push Not at hU
    have h4' : ∀ (k : ℕ) (f : Fin (k + 1) → Φ), StrictMono (cell ∘ f) →
        ∑ i : Fin k, act (f i.castSucc) (f i.succ) ^ q ≤ C4' * rI ^ q := fun k f hf =>
      (h4 k f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrIq.le)
    have h5' : ∀ (f f' : Φ) (S : Finset (Fin n)) (u : ℝ), 0 ≤ u →
        (∀ J ∈ S, cell f < J ∧ J < cell f' ∧ a J ≤ u) →
        ∑ J ∈ S, a J ^ q ≤ C5' * act f f' * max (dst f f') u ^ (q - 1) := by
      intro f f' S u hu hS'
      have h := h5 f f' S u hu hS'
      have h0 : 0 ≤ act f f' * max (dst f f') u ^ (q - 1) :=
        mul_nonneg (hact f f') (rpow_nonneg (le_trans hu (le_max_right _ _)) _)
      have h1 : C5 * (act f f' * max (dst f f') u ^ (q - 1)) ≤
          C5' * (act f f' * max (dst f f') u ^ (q - 1)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      simp only [mul_assoc] at h ⊢
      linarith
    have hxi0 : 0 < xi p := by
      have h1 : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
      unfold xi a0
      linarith
    have h3' : ∀ (k : ℕ) (f : Fin (k + 1) → Φ), StrictMono (cell ∘ f) → (∀ i, f i ∈ G) →
        Function.Injective (fun i => dyadicRange (z (f i))) →
        ∑ i : Fin k, dst (f i.castSucc) (f i.succ) ≤ C3' * ((k : ℝ) + 1) ^ (xi p) * rI := by
      intro k f hf hfG hinj
      have h := h3 (xi p) hxi0 k f hf hfG hinj
      have h0 : 0 ≤ ((k : ℝ) + 1) ^ (xi p) * rI :=
        mul_nonneg (rpow_nonneg (by positivity) _) hrI.le
      have h1 : C3 (xi p) * (((k : ℝ) + 1) ^ (xi p) * rI) ≤
          C3' * (((k : ℝ) + 1) ^ (xi p) * rI) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      simp only [mul_assoc] at h ⊢
      linarith
    obtain ⟨𝒥, hP, hR⟩ := core hp hpq hq1 hα hu0 hC10' hC4' hC5' hC3' pr r a b' rI ν cell z G
      act dst hpr1 hprν hν hrI ha0 hb0 har hrab hbsum hact hdst h10' hG hdyadicRange h14 h4' h5' h3'
    have hsmall : B * (2:ℝ) ^ (-(xi p * u0)) ≤ 5 * α / 12 := by
      have h1 : logb 2 (12 * B / (5 * α)) ≤ xi p * u0 := by
        have := le_max_right 0 (logb 2 (12 * B / (5 * α)) / xi p)
        rw [← hU0def] at this
        have h2 : logb 2 (12 * B / (5 * α)) / xi p ≤ u0 := by linarith
        rw [div_le_iff₀ hxi0] at h2
        linarith
      have h2 : 12 * B / (5 * α) ≤ (2:ℝ) ^ (xi p * u0) := by
        have := two_rpow_le h1
        rwa [rpow_logb (by norm_num) (by norm_num) (by positivity)] at this
      have h3'' : (2:ℝ) ^ (-(xi p * u0)) = ((2:ℝ) ^ (xi p * u0))⁻¹ := rpow_neg (by norm_num) _
      rw [h3'', ← div_eq_mul_inv, div_le_iff₀ (two_rpow_pos _)]
      rw [div_le_iff₀ (by positivity)] at h2
      nlinarith
    have hP' : α / 3 ≤ ∑ J ∈ 𝒥, pr J := by
      rw [hBdef] at hsmall
      linarith
    have hmain := weighted pr r (C10 := C10') (C6 := C6) (c := c4 p * u0) 𝒥 hpr0 hpr1 hr0 hrpos
      hrI hq0 (by linarith) hC6 h10' hR
    rw [← hH, ← hS] at hmain
    have h1 : c4 p * α / (3 * (p + 1)) * u0 ≤ 1 / q * (c4 p * u0 * ∑ J ∈ 𝒥, pr J) := by
      have hpq' : 1 / (p + 1) ≤ 1 / q := one_div_le_one_div_of_le hq0 hq1
      have hcu : 0 ≤ c4 p * u0 := mul_nonneg hc4.le hu0
      have e1 : c4 p * α / (3 * (p + 1)) * u0 = 1 / (p + 1) * (c4 p * u0 * (α / 3)) := by
        field_simp
      rw [e1]
      calc 1 / (p + 1) * (c4 p * u0 * (α / 3)) ≤ 1 / q * (c4 p * u0 * (α / 3)) :=
            mul_le_mul_of_nonneg_right hpq' (by positivity)
        _ ≤ 1 / q * (c4 p * u0 * ∑ J ∈ 𝒥, pr J) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP' hcu) hq0'.le
    have h2 : 1 / q * logb 2 (C10' + C6) ≤ logb 2 (C10' + C6) := by
      have := mul_le_mul_of_nonneg_right hq1' hW0
      linarith
    have h3 : 0 ≤ c4 p * α / (3 * (p + 1)) * U0 := mul_nonneg hc3 hU0
    rw [mul_sub, mul_add] at hmain
    linarith

end Lemma62
end Halving
