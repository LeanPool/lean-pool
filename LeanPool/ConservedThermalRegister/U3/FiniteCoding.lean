/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.TypicalPacking
public import LeanPool.ConservedThermalRegister.U3.ThresholdConverse

/-! # U3 Finite Coding -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d k : ℕ} {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

/-- A deterministic one-register code and deterministic decoder attain a one-shot packing
bound. The sets may depend on the inter-report differences. No AEP or site independence. -/
theorem attainable_report_code (p : G d → ℝ) (hp : ∀ z, 0 ≤ p z) (hn : ∑ z, p z = 1)
    (A : Side d k → Finset (G d)) :
    ∃ c : M → G d, 1 - codeScore p c (uniqueReportDecoder A c) ≤
      missed p A + ((Fintype.card M : ℝ) - 1) * haarMass d * (∑ s, sideNoise p s * (A s).card) := by
  obtain ⟨c, hc⟩ := exists_packed_book (M := M) (rivalRisk p A)
  refine ⟨c, ?_⟩
  have hb := sum_le_sum (s := univ) (fun (m : M) _ => decoded_word_error p hp hn A c m)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hb
  rw [average_rival_volume] at hc
  have cardpos : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos (α := M)
  unfold codeScore
  rw [sub_div' (by exact ne_of_gt cardpos), one_mul, div_le_iff₀ cardpos]
  linarith

/-- The absolute noise atoms whose joint mass exceeds `τ` times the mass of their side
differences. -/
def hotSet (p : G d → ℝ) (s : Side d k) (τ : ℝ) : Finset (G d) :=
  univ.filter (fun a => τ * sideNoise p s < jointNoise p s a)

/-- Summing the likelihood threshold over the selected atoms bounds the average decoding volume;
no divisions by the marginal side mass (possibly zero) are taken. -/
theorem hot_volume (p : G d → ℝ) (hp : ∀ z, 0 ≤ p z) (hn : ∑ z, p z = 1)
    {τ : ℝ} (ht : 0 < τ) :
    (∑ s : Side d k, sideNoise p s * (hotSet p s τ).card) ≤ 1 / τ := by
  apply (le_div_iff₀ ht).mpr
  rw [sum_mul, ← sideNoise_normalized p hn k]
  apply sum_le_sum; intro s _
  calc sideNoise p s * ↑(hotSet p s τ).card * τ =
       ∑ _a ∈ hotSet p s τ, τ * sideNoise p s := by simp; ring
       _ ≤ ∑ a ∈ hotSet p s τ, jointNoise p s a := sum_le_sum fun a ha => (mem_filter.mp ha).2.le
       _ ≤ _ := sum_le_univ_sum_of_nonneg fun a => jointNoise_nonneg p hp s a

theorem hot_mass_complement (p : G d → ℝ) (hn : ∑ z, p z = 1) (k : ℕ) (τ : ℝ) :
    missed p (fun s : Side d k => hotSet p s τ) + highAtomMass p k τ = 1 := by
  rw [← sideNoise_normalized p hn k]
  unfold missed highAtomMass sideNoise
  rw [← sum_add_distrib]; apply sum_congr rfl; intro s _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro a _
  simp only [hotSet, mem_filter, mem_univ, true_and]
  simp only [sideNoise]
  by_cases hc : τ * (∑ b, jointNoise p s b) < jointNoise p s a <;> simp only [hc, ite_false,
    ite_true, add_zero, zero_add]

/-- Conditional information-spectrum direct bound, complementary to the one-shot converse. -/
theorem conditional_threshold_achievability (p : G d → ℝ) (hp : ∀ z, 0 ≤ p z) (hn : ∑ z, p z = 1)
    {τ : ℝ} (ht : 0 < τ) :
    ∃ c : M → G d, 1 - codeScore p c (uniqueReportDecoder (fun s : Side d k => hotSet p s τ) c) ≤
      (1 - highAtomMass p k τ) + ((Fintype.card M : ℝ) - 1) * haarMass d / τ := by
  obtain ⟨c, hc⟩ := attainable_report_code (M := M) p hp hn (fun s : Side d k => hotSet p s τ)
  refine ⟨c, hc.trans ?_⟩
  have hmiss := hot_mass_complement p hn k τ
  have hcard : 1 ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
  have ha : 0 ≤ ((Fintype.card M : ℝ) - 1) * haarMass d := mul_nonneg (sub_nonneg.mpr hcard) (by
    unfold haarMass; positivity)
  have vol := mul_le_mul_of_nonneg_left (hot_volume (k := k) p hp hn ht) ha
  rw [mul_one_div] at vol; linarith
end
end U3
