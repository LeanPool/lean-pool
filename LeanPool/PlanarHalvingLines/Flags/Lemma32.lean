/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import LeanPool.PlanarHalvingLines.Flags.Sampling

/-! # The finite sampling setup for Lemma 3.2 -/

@[expose] public section

namespace Halving.Flags

open Finset Filter

theorem setup_of_dval {m : ℕ} (hm : 1 ≤ m) {β0 : ℝ} (hβ0 : 0 < β0) (hD : DVal m β0) (N : ℕ)
    (hNbig : 48 * (m : ℝ) < β0 ^ 2 * N) (hNβ : 16 ≤ β0 * N) :
    ∃ F : FlagSetup N, F.m = m ∧ β0 / 2 ≤ F.b ∧ DVal m F.b ∧ PairGeneric F.x F.y ∧
      (∀ i, 0 < F.x i ∧ F.x i < 1) ∧ (∀ j ≤ F.T, 0 < F.σ j ∧ F.σ j < 1) ∧
          F.toStepSys.FullSweep := by
  obtain ⟨x, y, S, us, vs, k, hx, hpair, hSne, hS, hS01, hcover, hx01, hus, hvs, huv, hvu, hk,
      hd⟩ :=
    generic_of_dval hm hβ0 hD N hNbig hNβ
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hNβ; linarith
    · exact h
  have hc : 0 < ⌈(N : ℝ) * β0 / 2⌉₊ := Nat.ceil_pos.mpr (by nlinarith)
  obtain ⟨F, hFm, hFc, hFD, hFg, hFx, hFσ⟩ := flagSetup_of_generic hN hx hpair hSne hS hS01
      hcover hx01 hm
    us vs hus hvs huv hvu k hk _ hc hd
  refine ⟨F, hFm, ?_, hFD, hFg, hFx, hFσ⟩
  change β0 / 2 ≤ (F.c : ℝ) / N
  rw [hFc, le_div_iff₀ (by exact_mod_cast hN)]
  have := Nat.le_ceil ((N : ℝ) * β0 / 2)
  linarith

theorem rpow_neg_two_le {m : ℕ} (hm : 1 ≤ m) {e : ℝ} (he : e ≤ 2) :
    1 / (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (-e) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : (m : ℝ) ^ (-(2 : ℝ)) ≤ (m : ℝ) ^ (-e) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  rwa [Real.rpow_neg (by positivity), Real.rpow_two, ← one_div] at this

theorem size_ok {m : ℕ} (hm : 6 ≤ m) {β : ℝ} (hβ : 1 / (2 * (m : ℝ) ^ 2) ≤ β) :
    48 * (m : ℝ) < β ^ 2 * ((m ^ 10 : ℕ) : ℝ) ∧ 16 ≤ β * ((m ^ 10 : ℕ) : ℝ) := by
  have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hB : 1 / 2 ≤ β * (m : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hβ; linarith
  push_cast
  have hm5 : (6 : ℝ) ^ 5 ≤ (m : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hm6 5
  have hm8 : (6 : ℝ) ^ 8 ≤ (m : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hm6 8
  constructor
  · have e : β ^ 2 * (m : ℝ) ^ 10 = (β * (m : ℝ) ^ 2) ^ 2 * ((m : ℝ) * (m : ℝ) ^ 5) := by ring
    rw [e]
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ (β * (m : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) hB 2
    have h2 : (m : ℝ) * 6 ^ 5 ≤ (m : ℝ) * (m : ℝ) ^ 5 := mul_le_mul_of_nonneg_left hm5 hm0.le
    have h3 : 0 ≤ (m : ℝ) * (m : ℝ) ^ 5 := by positivity
    nlinarith
  · have e : β * (m : ℝ) ^ 10 = (β * (m : ℝ) ^ 2) * (m : ℝ) ^ 8 := by ring
    rw [e]
    have : (1 / 2 : ℝ) * 6 ^ 8 ≤ (β * (m : ℝ) ^ 2) * (m : ℝ) ^ 8 :=
      mul_le_mul hB hm8 (by positivity) (by linarith)
    norm_num at this ⊢
    linarith

theorem lemma3_2_exact (d : ℝ) (hd1 : d ≤ 1)
    (hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∃ β, DVal m β ∧ (m : ℝ) ^ (-(d + ε)) ≤ β)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ β, DVal m β → β ≤ (m : ℝ) ^ (-(d - ε))) :
    ∃ (Nf : ℕ → ℕ) (F : ∀ m, FlagSetup (Nf m)),
      (∀ᶠ m : ℕ in atTop, (F m).m = m ∧ Nf m = m ^ 10 ∧
        PairGeneric (F m).x (F m).y ∧ (∀ i, 0 < (F m).x i ∧ (F m).x i < 1) ∧
        (∀ j ≤ (F m).T, 0 < (F m).σ j ∧ (F m).σ j < 1) ∧ (F m).toStepSys.FullSweep) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
        (m : ℝ) ^ (-(d + ε)) ≤ (F m).b ∧ (F m).b ≤ (m : ℝ) ^ (-(d - ε))) := by
  classical
  obtain ⟨m1, hm1⟩ := eventually_atTop.mp (((hlow 1 one_pos).and (hup 1 one_pos)).and
    (eventually_ge_atTop 6))
  set Dst : ℕ → ℝ := fun m => sSup {β | DVal m β} with hDst
  have hbdd : ∀ m, m1 ≤ m → BddAbove {β | DVal m β} := fun m hm =>
    ⟨_, fun β hβ => (hm1 m hm).1.2 β hβ⟩
  have hne : ∀ m, m1 ≤ m → ∃ β, DVal m β ∧ (m : ℝ) ^ (-(d + 1)) ≤ β := fun m hm => (hm1 m hm).1.1
  have hgood : ∀ m, ∃ F : FlagSetup ((max m m1) ^ 10), F.m = max m m1 ∧
      Dst (max m m1) / 4 ≤ F.b ∧ DVal (max m m1) F.b ∧ PairGeneric F.x F.y ∧
      (∀ i, 0 < F.x i ∧ F.x i < 1) ∧ (∀ j ≤ F.T, 0 < F.σ j ∧ F.σ j < 1) ∧
          F.toStepSys.FullSweep := by
    intro m
    set m' := max m m1
    have hm' : m1 ≤ m' := le_max_right _ _
    have h6 : 6 ≤ m' := (hm1 m' hm').2
    obtain ⟨β1, hβ1, hβ1l⟩ := hne m' hm'
    have hpow : 1 / (m' : ℝ) ^ 2 ≤ (m' : ℝ) ^ (-(d + 1)) := rpow_neg_two_le (by omega) (by linarith)
    have hm'0 : (0 : ℝ) < m' := by exact_mod_cast (show 0 < m' by omega)
    have hβ1pos : 0 < β1 := lt_of_lt_of_le (by positivity) (hpow.trans hβ1l)
    have hle : β1 ≤ Dst m' := le_csSup (hbdd m' hm') hβ1
    obtain ⟨β, hβ, hβgt⟩ := exists_lt_of_lt_csSup ⟨β1, hβ1⟩ (show Dst m' / 2 < Dst m' by linarith)
    have hβpos : 0 < β := by linarith
    have hβl : 1 / (2 * (m' : ℝ) ^ 2) ≤ β := by
      have : 1 / (2 * (m' : ℝ) ^ 2) = (1 / (m' : ℝ) ^ 2) / 2 := by field_simp
      rw [this]; linarith
    obtain ⟨hs1, hs2⟩ := size_ok h6 hβl
    obtain ⟨F, hFm, hFb, hFD, hFg, hFx, hFσ⟩ := setup_of_dval (by omega) hβpos hβ _ hs1 hs2
    exact ⟨F, hFm, by linarith, hFD, hFg, hFx, hFσ⟩
  choose F hF using hgood
  refine ⟨fun m => (max m m1) ^ 10, F, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop m1] with m hm
    have e : max m m1 = m := max_eq_left hm
    obtain ⟨h1, -, -, h3, h4, h5⟩ := hF m
    refine ⟨h1.trans e, by rw [e], h3, h4, h5⟩
  · intro ε hε
    have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (ε / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop m1, eventually_ge_atTop 1, hlow (ε / 2) (by positivity),
      hup ε hε, hlim.eventually_ge_atTop 4] with m hm hm1' hl hu h4
    have e : max m m1 = m := max_eq_left hm
    obtain ⟨-, hb, hD, -, -, -⟩ := hF m
    have eD : Dst (max m m1) = Dst m := by rw [e]
    have kD : ∀ b : ℝ, DVal (max m m1) b → DVal m b := by rw [e]; exact fun b h => h
    rw [eD] at hb
    replace hD := kD _ hD
    refine ⟨?_, hu _ hD⟩
    obtain ⟨β, hβ, hβl⟩ := hl
    have hle : β ≤ Dst m := le_csSup (hbdd m hm) hβ
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hsplit : (m : ℝ) ^ (-(d + ε / 2)) = (m : ℝ) ^ (-(d + ε)) * (m : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hm0]; ring_nf
    have hpos : 0 ≤ (m : ℝ) ^ (-(d + ε)) := by positivity
    have : (m : ℝ) ^ (-(d + ε)) * 4 ≤ (m : ℝ) ^ (-(d + ε)) * (m : ℝ) ^ (ε / 2) :=
      mul_le_mul_of_nonneg_left h4 hpos
    linarith

end Halving.Flags
