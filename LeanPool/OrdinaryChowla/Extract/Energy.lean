/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Extract.Cubes
public import LeanPool.OrdinaryChowla.Progressions.Estimates.WeightedSummandCorrelation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing from a correlation to the mean of local Gowers powers

Average over all integer starts in the same padded range as the later
cube extraction. Since the test is multiplied by a zero-extended word,
every translated correlation has exactly the original value. This also
covers starts with negative quotient on their residue progression. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse

variable {N L K s p j : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ}
  {δ τ : ℝ}

/-- A short progression with integer start. -/
def slice (p j : ℕ) (x : ℤ) (B : ℤ → ℂ) (t : ℤ) := B (x + p * (j : ℤ) * t)

/-- Correlation on the window of two slices with the same origin and step. -/
def localPair (K : ℕ) (B : ℤ → ℂ) (C : ℕ → ℤ → ℂ) (p j : ℕ) (x : ℤ) :=
  finiteCorrelation (window K) (slice p j x B) (slice p j x (C p))

/-- Power `2 ^ s` of the Gowers norm of a slice. -/
def localPower (s K : ℕ) (B : ℤ → ℂ) (p j : ℕ) (x : ℤ) :=
  finiteSupportGowersNorm s (window K) (slice p j x B) ^ (2 ^ s)

private lemma card_starts (L N : ℕ) : (Ico (-(L : ℤ)) N).card = L + N := by
  rw [Int.card_Ico]
  omega

theorem shift_corr (hB : Supported N B) (C : ℤ → ℂ)
    {d : ℤ} (hd : 0 ≤ d) (hL : d ≤ L) :
    finiteCorrelation (window N) B C =
      (∑ x ∈ Ico (-(L : ℤ)) N, B (x + d) * star (C (x + d))) / (N : ℂ) := by
  let u (x : ℤ) := x - d
  have hi : Set.InjOn u (window N) := by
    intro x _ y _ h
    unfold u at h
    omega
  have hsub : (window N).image u ⊆ Ico (-(L : ℤ)) N := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨ha, hb⟩ := mem_Ico.mp hx
    unfold u
    exact mem_Ico.mpr (by omega)
  have hz (x : ℤ) (_ : x ∈ Ico (-(L : ℤ)) N) (hx : x ∉ (window N).image u) :
      B (x + d) * star (C (x + d)) = 0 := by
    rw [hB _ (fun h => hx (mem_image.mpr ⟨x + d, h, add_sub_cancel_right x d⟩)), zero_mul]
  have hw : (window N).card = N := by rw [window, Int.card_Ico]; omega
  rw [finiteCorrelation, expect_eq_sum_div_card, hw, ← sum_subset hsub hz, sum_image hi]
  simp only [u, sub_add_cancel]

theorem average_starts (hB : Supported N B) (hK : 0 < K) (hL : p * j * K ≤ L)
    (C : ℕ → ℤ → ℂ) :
    finiteCorrelation (window N) B (C p) =
      (∑ x ∈ Ico (-(L : ℤ)) N, localPair K B C p j x) / (N : ℂ) := by
  have hp : (window K).Nonempty := ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  unfold localPair finiteCorrelation slice
  rw [← expect_sum_comm, expect_div]
  refine (expect_const hp _).symm.trans (expect_congr rfl fun t ht => ?_)
  obtain ⟨ht₀, ht₁⟩ := mem_Ico.mp ht
  have hl : (p : ℤ) * j * t ≤ L := by
    have hu : (p : ℤ) * j * K ≤ L := by exact_mod_cast hL
    exact (mul_le_mul_of_nonneg_left ht₁.le (by positivity)).trans hu
  exact shift_corr hB (C p) (by positivity) hl

theorem mean_corr (S : Finset ℕ) (N : ℕ) (B : ℤ → ℂ) (C : ℕ → ℤ → ℂ) :
    finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x) =
      𝔼 p ∈ S, finiteCorrelation (window N) B (C p) := by
  rw [finiteCorrelation]
  conv_rhs =>
    unfold finiteCorrelation
    rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [← mul_expect]
  simp only [expect_eq_sum_div_card, Complex.star_def, map_div₀, map_sum, map_natCast]

/-- The affine upper bound on correlation is preserved by convex mixtures. -/
def Detects (s K : ℕ) (δ τ : ℝ) (F U : ℤ → ℂ) : Prop :=
  τ ^ (2 ^ s) * ‖finiteCorrelation (window K) F U‖ ≤
    τ ^ (2 ^ s) * δ + finiteSupportGowersNorm s (window K) F ^ (2 ^ s)

theorem detects_of_direct (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    {F U : ℤ → ℂ} (hF : ∀ x ∈ window K, ‖F x‖ ≤ 1)
    (hU : ∀ x ∈ window K, ‖U x‖ ≤ 1)
    (hd : δ ≤ ‖finiteCorrelation (window K) F U‖ →
      τ ≤ finiteSupportGowersNorm s (window K) F) : Detects s K δ τ F U := by
  unfold Detects
  by_cases h : δ ≤ ‖finiteCorrelation (window K) F U‖
  · have hc := norm_finiteCorrelation_le
      (show (window K).Nonempty from ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩) F U hF hU
    exact (mul_le_of_le_one_right (by positivity) hc).trans
      ((pow_le_pow_left₀ hτ (hd h) _).trans (le_add_of_nonneg_left (by positivity)))
  · refine (mul_le_mul_of_nonneg_left (not_le.mp h).le (by positivity)).trans
      (le_add_of_nonneg_right ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [pow_succ, pow_mul]
    exact sq_nonneg _

private lemma bounded_starts {α : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hN : 0 < N) (hL : L ≤ N)
    (F : ℤ → ℂ) (G : ℤ → ℝ)
    (hd : ∀ x ∈ Ico (-(L : ℤ)) N, α * ‖F x‖ ≤ α * δ + G x) :
    α * ‖(∑ x ∈ Ico (-(L : ℤ)) N, F x) / (N : ℂ)‖ ≤
      α * (2 * δ) + (∑ x ∈ Ico (-(L : ℤ)) N, G x) / (N : ℝ) := by
  rw [norm_div, Complex.norm_natCast, ← mul_div_assoc,
    div_le_iff₀ (Nat.cast_pos.mpr hN), add_mul, div_mul_cancel₀ _ (Nat.cast_pos.mpr hN).ne']
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hα).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hd).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_starts]
  refine add_le_add_left ?_ _
  have hc : ((L + N : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast (show L + N ≤ 2 * N by omega)
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hα hδ)).trans_eq (by ring)

theorem energy_of_corr (hB : Supported N B)
    (hN : 0 < N) (hK : 0 < K) (hS : S.Nonempty) (hT : T.Nonempty)
    (hL : L ≤ N) (hspan : ∀ p ∈ S, ∀ j ∈ T, p * j * K ≤ L)
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hd : ∀ p ∈ S, ∀ j ∈ T, ∀ x ∈ Ico (-(L : ℤ)) N,
      Detects s K δ τ (slice p j x B) (slice p j x (C p)))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x)‖) :
    2 * (τ ^ (2 ^ s) * δ) ≤ energy s K N L S T B := by
  let α := τ ^ (2 ^ s)
  have hα : 0 ≤ α := pow_nonneg hτ _
  let G (p j : ℕ) := (∑ x ∈ Ico (-(L : ℤ)) N, localPower s K B p j x) / (N : ℝ)
  have hu (p : ℕ) (hp : p ∈ S) : α * ‖finiteCorrelation (window N) B (C p)‖ ≤
      α * (2 * δ) + (𝔼 j ∈ T, G p j) := by
    have hstep (j : ℕ) (hj : j ∈ T) : α * ‖finiteCorrelation (window N) B (C p)‖ ≤
        α * (2 * δ) + G p j := by
      rw [average_starts hB hK (hspan _ hp _ hj) C]
      exact bounded_starts hα hδ hN hL (localPair K B C p j)
        (localPower s K B p j) (hd p hp j hj)
    have h := expect_le_expect hstep
    rwa [expect_const hT, expect_add_distrib, expect_const hT] at h
  rw [mean_corr] at hc
  have hz := mul_le_mul_of_nonneg_left
    (hc.trans (RCLike.norm_expect_le (K := ℂ))) hα
  rw [mul_expect] at hz
  have hw := hz.trans (expect_le_expect hu)
  rw [expect_add_distrib, expect_const hS] at hw
  change 2 * (α * δ) ≤ 𝔼 p ∈ S, 𝔼 j ∈ T, G p j
  linarith only [hw]

end Chowla.Extract
