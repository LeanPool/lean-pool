/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ThermalIndependentProduct
public import LeanPool.NoisyCubicShell.U1.ThermalTwoCopyDeletion

/-! # Cubic Missing Bit Finite Product -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace

noncomputable section

/-- Strict majority of one-bits, with a deterministic zero on ties. -/
def missingBitMajority {N : ℕ} (read : Fin N → Bit) : Bit :=
  if N < 2 * (univ.filter (fun i => read i = 1)).card then 1 else 0

/-- A wrong majority requires at least half the votes to be wrong. -/
theorem missingBitMajority_error_count {N : ℕ} (read : Fin N → Bit) (t : Bit)
    (h : missingBitMajority read ≠ t) : N ≤ 2 * (univ.filter (fun i => read i ≠ t)).card :=
  by
  rcases bit_cases t with rfl | rfl
  · have he : (fun i => read i ≠ 0) = (fun i => read i = 1) :=
      by
      funext i
      apply propext
      rcases bit_cases (read i) with he | he <;> simp [he]
    have hf : (univ.filter (fun i => read i ≠ 0)) = (univ.filter (fun i => read i = 1)) :=
      by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact congrFun he i ▸ Iff.rfl
    rw [hf]
    by_contra! hn
    exact h (ite_eq_right (by omega))
  · have hc :
      (univ.filter (fun i => read i = 1)).card + (univ.filter (fun i => read i ≠ 1)).card =
        N :=
      by
      simpa only [card_univ, Fintype.card_fin] using
        (univ : Finset (Fin N)).card_filter_add_card_filter_not (fun i => read i = 1)
    have hn : ¬N < 2 * (univ.filter (fun i => read i = 1)).card := fun hn =>
      h (ite_eq_left hn)
    omega

/-- Wrong majority implies a nonpositive sum of votes aligned to the target. -/
theorem missingBitMajority_error_sign {N : ℕ} (read : Fin N → Bit) (t : Bit)
    (h : missingBitMajority read ≠ t) : (∑ i, bitSign (read i + t)) ≤ 0 :=
  by
  have hc := missingBitMajority_error_count read t h
  have hc' : (N : ℝ) ≤ 2 * ((univ.filter (fun i => read i ≠ t)).card : ℝ) := by
    exact_mod_cast hc
  have hsign (b : Bit) : bitSign (b + t) = 1 - 2 * (if b ≠ t then (1 : ℝ) else 0) :=
    by
    rw [bitSign_add, error_indicator_eq_sign]
    ring
  simp_rw [hsign, sum_sub_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    card_univ, Fintype.card_fin]
  linarith only [hc']

/-- Independent mass with arbitrary coordinate marginals. -/
def missingBitProductMass {I A : Type*} [Fintype I] (μ : I → A → ℝ) (word : I → A) : ℝ :=
  ∏ i, μ i (word i)

theorem missingBitProductMass_nonneg {I A : Type*} [Fintype I] (μ : I → A → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (word : I → A) : 0 ≤ missingBitProductMass μ word :=
  prod_nonneg fun _ _ => hμ _ _

theorem missingBitProductMass_total {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (μ : I → A → ℝ) (hμ : ∀ i, ∑ a, μ i a = 1) : ∑ word, missingBitProductMass μ word = 1 :=
  by
  classical
  unfold missingBitProductMass
  rw [← Fintype.prod_sum]
  simp only [hμ, prod_const_one]

/-- Requiring all events on a named coordinate subset multiplies their marginal masses. -/
theorem missingBitProductMass_events {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (μ : I → A → ℝ) (hμ : ∀ i, ∑ a, μ i a = 1) (S : Finset I) (E : I → A → Prop) :
    finiteEventMass (missingBitProductMass μ) (fun w => ∀ i ∈ S, E i (w i)) =
      ∏ i ∈ S, finiteEventMass (μ i) (E i) :=
  by
  classical
  let v (i : I) (a : A) : ℝ := if i ∈ S then if E i a then μ i a else 0 else μ i a
  have h (w : I → A) :
    @ite ℝ (∀ i ∈ S, E i (w i)) (Classical.propDecidable _) (missingBitProductMass μ w) 0 =
      ∏ i, v i (w i) :=
    by
    by_cases h : ∀ i ∈ S, E i (w i)
    · rw [ite_eq_left h]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [v, hi, h]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi, hei⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [v, hi, hei])).symm
  calc
    _ = ∑ w : I → A, ∏ i, v i (w i) :=
      by
      unfold finiteEventMass
      exact sum_congr rfl fun w _ => h w
    _ = ∏ i, if i ∈ S then finiteEventMass (μ i) (E i) else 1 :=
      by
      rw [← Fintype.prod_sum]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi]
        unfold finiteEventMass
        exact sum_congr rfl fun a _ => by by_cases ha : E i a <;> simp [v, hi, ha]
      · simpa [v, hi] using hμ i
    _ = _ := by rw [← Finset.prod_filter]; simp

/-- A subset union bound for independent votes. The exponent is the least number
of wrong votes that can cause a wrong majority. -/
theorem missingBitProductMajority_error {N : ℕ} {A : Type*} [Fintype A] (μ : Fin N → A → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hTot : ∀ i, ∑ a, μ i a = 1) (vote : Fin N → A → Bit) (t : Bit)
    (ε : ℝ) (hε : 0 ≤ ε) (hVote : ∀ i, finiteEventMass (μ i) (fun a => vote i a ≠ t) ≤ ε) :
    finiteEventMass (missingBitProductMass μ)
        (fun w => missingBitMajority (fun i => vote i (w i)) ≠ t) ≤
      2 ^ N * ε ^ ((N + 1) / 2) :=
  by
  classical
  let r := (N + 1) / 2
  let S := (univ : Finset (Fin N)).powersetCard r
  let E (i : Fin N) (a : A) : Prop := vote i a ≠ t
  have cover (w : Fin N → A) (h : missingBitMajority (fun i => vote i (w i)) ≠ t) :
    ∃ T ∈ S, ∀ i ∈ T, E i (w i) :=
    by
    have hc := missingBitMajority_error_count (fun i => vote i (w i)) t h
    let B := univ.filter (fun i => E i (w i))
    have hB : r ≤ B.card := by
      change N ≤ 2 * B.card at hc
      dsimp [r]
      omega
    obtain ⟨T, hTB, hT⟩ := exists_subset_card_eq hB
    exact
      ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩, fun i hi => (mem_filter.mp (hTB hi)).2⟩
  refine
    (finiteEventMass_cover_sum _ (missingBitProductMass_nonneg μ hμ) _ S
          (fun T w => ∀ i ∈ T, E i (w i)) cover).trans
      ?_
  have hcard : S.card ≤ 2 ^ N :=
    by
    have hs : S ⊆ (univ : Finset (Fin N)).powerset :=
      by
      intro T hT
      exact mem_powerset.mpr (mem_powersetCard.mp hT).1
    simpa only [card_powerset, card_univ, Fintype.card_fin] using card_le_card hs
  have hcard' : (S.card : ℝ) ≤ 2 ^ N := by exact_mod_cast hcard
  calc
    _ ≤ ∑ T ∈ S, ε ^ r := by
      apply sum_le_sum
      intro T hT
      rw [missingBitProductMass_events μ hTot T E, ← (mem_powersetCard.mp hT).2, ← prod_const]
      exact prod_le_prod₀ (fun i _ => finiteEventMass_nonneg _ (hμ i) _) (fun i _ => hVote i)
    _ = (S.card : ℝ) * ε ^ r := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard' (pow_nonneg hε _)

end
end U1.Chi
