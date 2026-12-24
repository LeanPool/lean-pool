/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.Pieces
public import LeanPool.PlanarHalvingLines.Forks.Representatives
public import LeanPool.PlanarHalvingLines.Forks.Terminal

/-! # The fork estimate of Lemma 4.2 -/

@[expose] public section

namespace Halving.Forks

open Finset Real

/-- The lemma4 2 data data used by `Forks`, carrying `b`, `hb`, `s`, `s2b`, `smono`. -/
structure Lemma42Data {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ) (p : ℝ)
    (CA CB : ℝ → ℝ) where
  /-- The `b` component of `Lemma4_2Data`, of type `ℝ`. -/
  b : ℝ
  hb : 0 < b
  /-- The `s` component of `Lemma4_2Data`, of type `Finset (Fin C.m) → ℝ`. -/
  s : Finset (Fin C.m) → ℝ
  s2b : ∀ (ω : Fin C.m → Φ) (hω : ∀ t, C.itv (ω t) = t) (n : ℕ) (t : Fin C.m),
    2 * b ≤ s ((C.withRep ω hω).repTree.node n t)
  smono : ∀ (ω : Fin C.m → Φ) (hω : ∀ t, C.itv (ω t) = t) (n : ℕ) (t : Fin C.m),
    s ((C.withRep ω hω).repTree.node (n + 1) t) ≤ s ((C.withRep ω hω).repTree.node n t)
  sroot : s Finset.univ ≤ 1
  hA : ∀ (ω : Fin C.m → Φ) (hω : ∀ t, C.itv (ω t) = t) (q : ℝ), p < q →
    (C.withRep ω hω).repTree.HypA s q (CA q)
  hB : ∀ (ω : Fin C.m → Φ) (hω : ∀ t, C.itv (ω t) = t) (ξ : ℝ), 0 < ξ →
    (C.withRep ω hω).repTree.HypB s ξ (CB ξ)
theorem FlagConfig.RR_mono {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ) {l l' τ : ℝ}
    (h : l ≤ l') : C.RR l τ ≤ C.RR l' τ := by
  unfold FlagConfig.RR
  apply Finset.sum_le_sum; intro i _
  apply Finset.sum_le_sum; intro n _
  by_cases hr : τ * Fintype.card Φ < (C.realTree.node n i).card ∧ C.realTree.rare l n i
  · have hr' : τ * Fintype.card Φ < (C.realTree.node n i).card ∧ C.realTree.rare l' n i := by
      refine ⟨hr.1, ?_⟩
      have := hr.2
      unfold NodeTree.rare at this ⊢
      have : (0 : ℝ) ≤ (C.realTree.node n i).card := Nat.cast_nonneg _
      nlinarith
    rw [ite_eq_left hr, ite_eq_left hr']
  · rw [ite_eq_right hr]
    split_ifs
    · exact FlagConfig.inc_nonneg _ n i
    · exact le_rfl

theorem lemma4_2 (p : ℝ) (hp : 1 < p) (CA CB : ℝ → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ l : ℝ, 0 < l ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ L0 : ℝ, ∀ {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      (C : FlagConfig Φ) (H : Lemma42Data C p CA CB),
      Real.log (1 / H.b) ≤ (1 / p + δ) * Real.log C.m →
      Real.log (Fintype.card Φ) ≤ 12 * Real.log C.m →
      L0 ≤ Real.log C.m →
      C.RR l (Real.exp (-((1 + 1 / p) / 2 * Real.log C.m))) ≤
        η * (Fintype.card Φ * Real.log C.m) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = (1 + 1 / p) / 2 := ⟨_, rfl⟩
  have hd1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
  have hd0 : 0 < 1 / p := by positivity
  have ha00 : 0 < a0 := by rw [ha0]; linarith
  have ha01 : a0 < 1 := by rw [ha0]; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - a0) / 12 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c ≤ 1 := by rw [hc]; linarith
  have hca : 1 - a0 = 12 * c := by rw [hc]; ring
  obtain ⟨lr, hlr0, _hlr1, δ, hδ, L0r, hrep⟩ :=
    NodeTree.rep_rare_small p hp CA CB (η := c * η / 4) (by positivity)
  obtain ⟨l, hl⟩ : ∃ l, l = min (1 / 3) (min (Real.exp (-(2 / c * Real.log 6))) ((lr / 6) ^ (1 /
      c))) :=
    ⟨_, rfl⟩
  have hl0 : 0 < l := by
    rw [hl]; exact lt_min (by norm_num) (lt_min (Real.exp_pos _) (by positivity))
  have hl3 : l ≤ 1 / 3 := by rw [hl]; exact min_le_left _ _
  have hl6 : Real.log 6 ≤ c / 2 * Real.log (1 / l) := by
    have h1 : l ≤ Real.exp (-(2 / c * Real.log 6)) := by
      rw [hl]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 2 / c * Real.log 6 ≤ Real.log (1 / l) := by
      rw [one_div, Real.log_inv]
      have := Real.log_le_log hl0 h1
      rw [Real.log_exp] at this
      linarith
    have h3 : c / 2 * (2 / c * Real.log 6) = Real.log 6 := by field_simp
    calc Real.log 6 = c / 2 * (2 / c * Real.log 6) := h3.symm
      _ ≤ c / 2 * Real.log (1 / l) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hll : 6 * l ^ c ≤ lr := by
    have h1 : l ≤ (lr / 6) ^ (1 / c) := by
      rw [hl]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 : l ^ c ≤ ((lr / 6) ^ (1 / c)) ^ c := Real.rpow_le_rpow hl0.le h1 hc0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc0.ne', Real.rpow_one] at h2
    linarith
  refine ⟨l, hl0, δ, hδ, max L0r (Real.log 4 / (1 - a0)), ?_⟩
  intro Φ _ _ C H hbL hN hL0
  set L := Real.log C.m with hL
  have hm : (0 : ℝ) < C.m := by exact_mod_cast C.hm
  have hLr : L0r ≤ L := le_trans (le_max_left _ _) hL0
  have hL4 : Real.log 4 / (1 - a0) ≤ L := le_trans (le_max_right _ _) hL0
  set τ := Real.exp (-((1 + 1 / p) / 2 * L)) with hτdef
  have hmL : (C.m : ℝ) = Real.exp L := by rw [hL, Real.exp_log hm]
  have hτm : τ * C.m = Real.exp ((1 - a0) * L) := by
    rw [hτdef, hmL, ← Real.exp_add, ha0]; congr 1; ring
  have hτm4 : 4 ≤ τ * C.m := by
    rw [hτm]
    have : Real.log 4 ≤ (1 - a0) * L := by
      rw [div_le_iff₀ (by linarith)] at hL4; linarith
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((1 - a0) * L) := Real.exp_le_exp.mpr this
  have hNpos : (0 : ℝ) < Fintype.card Φ := C.card_pos'
  have hτN : 1 / (τ * C.m) ≤ (1 / (Fintype.card Φ : ℝ)) ^ c := by
    have e1 : 1 / (τ * C.m) = Real.exp (-((1 - a0) * L)) := by
      rw [hτm, Real.exp_neg, one_div]
    have e2 : (1 / (Fintype.card Φ : ℝ)) ^ c = Real.exp (-(c * Real.log (Fintype.card Φ))) := by
      rw [Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv]; ring_nf
    rw [e1, e2]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hN hc0.le
    rw [hca]
    linarith
  have hX : ∀ (ω : Fin C.m → Φ) (hω : ∀ t, C.itv (ω t) = t),
      (C.withRep ω hω).repTree.rareSum lr ≤ c * η / 4 * ((C.m : ℝ) * L) := by
    intro ω hω
    have h := hrep (C.withRep ω hω).repTree H.s H.b H.hb (H.s2b ω hω) (H.smono ω hω) H.sroot
      (H.hA ω hω) (H.hB ω hω)
      (by rw [Fintype.card_fin]; exact hbL) (by rw [Fintype.card_fin]; exact hLr)
    rw [Fintype.card_fin] at h
    exact h
  have hT := C.transfer_choice hc0 hc1 hl0 hl3 hl6 hll hτm4 hτN hX
  have hNe : (Fintype.card Φ : ℝ) = C.m * C.F := by rw [C.card_flags]; push_cast; ring
  calc C.RR l τ ≤ 4 / c * C.F * (c * η / 4 * ((C.m : ℝ) * L)) := hT
    _ = η * (Fintype.card Φ * L) := by rw [hNe]; field_simp

end Halving.Forks
