/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.Lemma4_2

/-! # Corollary 4.3 on the activity of fork paths -/

@[expose] public section

namespace Halving.Forks

open Finset Real

namespace FlagConfig

theorem cor4_3 (p : ℝ) (hp : 1 < p) (CA CB : ℝ → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L0 : ℝ, ∀ {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      (C : FlagConfig Φ) (H : Lemma42Data C p CA CB) (Np : ℕ) (pt : Φ → Fin Np),
      0 < Np → (∀ f g, C.itv f = C.itv g → pt f = pt g → f = g) → H.b = C.F / Np →
      Real.log (1 / H.b) ≤ (1 / p + δ) * Real.log C.m →
      Real.log (Fintype.card Φ) ≤ 12 * Real.log C.m →
      L0 ≤ Real.log C.m →
      ∀ hτ : 1 ≤ Real.exp (-((1 + 1 / p) / 2 * Real.log C.m)) * Fintype.card Φ,
        (1 + 1 / p) / 2 * Real.log C.m * Fintype.card Φ ≤ C.SE hτ ∧
        C.SE hτ ≤ ((1 + 1 / p) / 2 + η) * Real.log C.m * Fintype.card Φ ∧
        ((1 + 1 / p) / 2 - 1 / p - η) * Real.log C.m * Fintype.card Φ ≤ C.SEP hτ pt := by
  have hp0 : 0 < p := by linarith
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = (1 + 1 / p) / 2 := ⟨_, rfl⟩
  have hd1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
  have hd0 : 0 < 1 / p := by positivity
  have ha00 : 0 < a0 := by rw [ha0]; linarith
  have ha01 : a0 < 1 := by rw [ha0]; linarith
  obtain ⟨l, hl0, δ6, hδ6, L06, h6⟩ := lemma4_2 p hp CA CB (η := η / 2) (by positivity)
  obtain ⟨l', hl'⟩ : ∃ l', l' = min l 1 := ⟨_, rfl⟩
  have hl'0 : 0 < l' := by rw [hl']; exact lt_min hl0 one_pos
  have hl'1 : l' ≤ 1 := by rw [hl']; exact min_le_right _ _
  have hl'l : l' ≤ l := by rw [hl']; exact min_le_left _ _
  refine ⟨min δ6 (η / 2), lt_min hδ6 (by positivity),
    max (max L06 1) (max (2 * Real.log (1 / l') / η) (2 * Real.log 3 / η)), ?_⟩
  intro Φ _ _ C H Np pt hNp hinj hbF hbL hN hL0 hτ
  set L := Real.log C.m with hL
  set N : ℝ := ((Fintype.card Φ : ℕ) : ℝ) with hNdef
  have hNpos : 0 < N := C.card_pos'
  have hm : (0 : ℝ) < C.m := by exact_mod_cast C.hm
  have hL6 : L06 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL0
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL0
  have hLa : 2 * Real.log (1 / l') / η ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL0
  have hLb : 2 * Real.log 3 / η ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL0
  have hδ' : min δ6 (η / 2) ≤ η / 2 := min_le_right _ _
  set τ := Real.exp (-((1 + 1 / p) / 2 * L)) with hτdef
  have hτa : τ = Real.exp (-(a0 * L)) := by rw [hτdef, ha0]
  have hτ0 : 0 < τ := Real.exp_pos _
  have hτ1 : τ < 1 := by
    rw [hτa]
    have := Real.exp_lt_exp.mpr (show -(a0 * L) < 0 by nlinarith)
    rwa [Real.exp_zero] at this
  have hlog1τ : Real.log (1 / τ) = a0 * L := by
    rw [hτa, one_div, Real.log_inv, Real.log_exp]; ring
  have hRR : C.RR l' τ ≤ η / 2 * (N * L) := by
    have h := h6 C H (by
      calc Real.log (1 / H.b) ≤ (1 / p + min δ6 (η / 2)) * L := hbL
        _ ≤ (1 / p + δ6) * L := by
          apply mul_le_mul_of_nonneg_right _ (by linarith); linarith [min_le_left δ6 (η /
              2)]) hN hL6
    exact (C.RR_mono (τ := τ) hl'l).trans h
  have hSE1 := C.SE_ge hτ hτ0
  rw [hlog1τ] at hSE1
  have hSE2 := C.SE_le hτ hτ1 hτ0 hl'0 hl'1
  rw [hlog1τ] at hSE2
  have hlogl : Real.log (1 / l') ≤ η / 2 * L := by
    rw [div_le_iff₀ hη] at hLa; linarith
  refine ⟨?_, ?_, ?_⟩
  · have e : (1 + 1 / p) / 2 * L * N = N * (a0 * L) := by rw [ha0]; ring
    rw [e]; linarith
  · have e : ((1 + 1 / p) / 2 + η) * L * N = N * (a0 * L + η / 2 * L) + η / 2 * (N * L) := by
      rw [ha0]; ring
    rw [e]
    have h1 : N * (a0 * L + Real.log (1 / l')) ≤ N * (a0 * L + η / 2 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) hNpos.le
    linarith
  · have hchain := C.SEP_ge_itv hτ pt hinj
    have hHtP := C.HtP_ge hNp pt
    have hHtE := C.HtE_le hτ hτ0
    rw [← hNdef] at hHtP hHtE
    have hlogb : Real.log ((Np : ℝ) / C.F) ≤ (1 / p + η / 2) * L := by
      have e : (Np : ℝ) / C.F = 1 / H.b := by rw [hbF]; field_simp
      rw [e]
      calc Real.log (1 / H.b) ≤ (1 / p + min δ6 (η / 2)) * L := hbL
        _ ≤ (1 / p + η / 2) * L := by
          apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
    have hmL : (C.m : ℝ) = Real.exp L := by rw [hL, Real.exp_log hm]
    have hτm : τ * C.m = Real.exp ((1 - a0) * L) := by
      rw [hτa, hmL, ← Real.exp_add]; congr 1; ring
    have hτm1 : 1 ≤ τ * C.m := by
      rw [hτm]; exact Real.one_le_exp (by nlinarith)
    have hlog3 : Real.log (τ * C.m + 2) ≤ Real.log 3 + (1 - a0) * L := by
      have h3 : τ * C.m + 2 ≤ 3 * (τ * C.m) := by linarith
      calc Real.log (τ * C.m + 2) ≤ Real.log (3 * (τ * C.m)) := Real.log_le_log (by linarith) h3
        _ = Real.log 3 + (1 - a0) * L := by
          rw [Real.log_mul (by norm_num) (by linarith), hτm, Real.log_exp]
    have hl3 : Real.log 3 ≤ η / 2 * L := by rw [div_le_iff₀ hη] at hLb; linarith
    have e : ((1 + 1 / p) / 2 - 1 / p - η) * L * N =
        N * (L - (1 / p + η / 2) * L) - N * ((1 - a0) * L + η / 2 * L) := by rw [ha0]; ring
    rw [e]
    have h1 : N * (L - (1 / p + η / 2) * L) ≤ N * (L - Real.log ((Np : ℝ) / C.F)) :=
      mul_le_mul_of_nonneg_left (by linarith) hNpos.le
    have h2 : N * Real.log (τ * C.m + 2) ≤ N * ((1 - a0) * L + η / 2 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) hNpos.le
    linarith

end FlagConfig

end Halving.Forks
