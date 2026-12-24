/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Extract.Weighted
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Dyadic bounds for the finite witness

At each fixed order s, u bits of accuracy require a short length
exponential in u and a prime scale exponential in a quadratic in u.
The transposed progression average loses at most linearly many bits. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Law Chowla.Sieve Chowla.Raise
open Chowla.Entropy.Row Chowla.Levels

variable {s c d u : ℕ}

private lemma depth_upper (c d u : ℕ) :
    transposeDepth c d u ≤ c * (d + 22) * (u + 1) := by
  rw [transposeDepth, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  unfold precision
  nlinarith

private lemma threshold_upper (s : ℕ) {R : ℕ} (hR : 0 < R) :
    threshold s R ≤ 2 ^ (53 * 2 ^ s * R ^ 2) := by
  have h1 := Nat.mul_le_mul_right (2 ^ s) (show R + 1 ≤ 2 * R by omega)
  have h2 : 1 ≤ R * 2 ^ s := Nat.mul_pos hR (by positivity)
  have hm : level s R ≤ 53 * 2 ^ s * R := by
    unfold level
    linarith only [h1, h2]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (Nat.mul_le_mul_left R hm).trans_eq (by ring)

private lemma loss_upper (s : ℕ) :
    ∃ E : ℕ, ∀ R : ℕ, 0 < R → loss s R ≤ (2 : ℝ) ^ (E + 9 * R) := by
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt (lossConstant s) (by norm_num : (1 : ℝ)<2)
  refine ⟨E, ?_⟩
  intro R hR
  have h : (R : ℝ) ≤ 2 ^ R := by exact_mod_cast R.lt_two_pow_self.le
  rw [pow_add, mul_comm 9 R, pow_mul]
  exact (loss_le s hR).trans (mul_le_mul hE.le
    (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity))

private lemma gain_lower (s d : ℕ) (hc : 0 < c) :
    ∃ A : ℕ, ∀ u : ℕ, (2⁻¹ : ℝ) ^ (A * (u + 1)) ≤ transposeGain s c d u := by
  obtain ⟨E, hE⟩ := loss_upper (2 ^ s)
  refine ⟨(d + 22 + E + 9 * (c * (d + 22))) * 2 ^ (2 ^ s), ?_⟩
  intro u
  have hr : 0 < transposeDepth c d u := by unfold transposeDepth; positivity
  have hh : precision u (u + d + 3) + (E + 9 * transposeDepth c d u) ≤
      (d + 22 + E + 9 * (c * (d + 22))) * (u + 1) := by
    unfold precision
    nlinarith [depth_upper c d u]
  rw [Nat.mul_right_comm, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hh).trans ?_
  rw [pow_add, inv_pow 2 (E + _), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (loss_pos _ hr) (hE _ hr)

private lemma calibration (s d : ℕ) (hc : 0 < c) :
    ∃ C : ℕ, 0 < C ∧ ∀ u : ℕ,
      200 ^ 4 * (4 * shortLength d u) ≤ 2 ^ (C * (u + 1)) ∧
      200 ^ 4 ≤ 2 ^ (C * (u + 1) ^ 2) ∧
      threshold (2 ^ s) (transposeDepth c d u) ≤ 2 ^ (C * (u + 1) ^ 2) ∧
      (2⁻¹ : ℝ) ^ (C * (u + 1)) ≤ transposeGain s c d u := by
  obtain ⟨A, hA⟩ := gain_lower s d hc
  let B := 53 * 2 ^ (2 ^ s) * (c * (d + 22)) ^ 2
  let C := A + B + d + 34
  refine ⟨C, by unfold C; omega, ?_⟩
  intro u
  have hc' : d + 34 ≤ C := by unfold C; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : 200 ^ 4 * 4 ≤ (2 : ℕ) ^ 34 := by decide
    rw [← Nat.mul_assoc, shortLength]
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  · exact (show 200 ^ 4 ≤ (2 : ℕ) ^ 34 by decide).trans (Nat.pow_le_pow_right (by decide)
      ((show 34 ≤ C by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))))
  · have hr : 0 < transposeDepth c d u := by unfold transposeDepth; positivity
    refine (threshold_upper _ hr).trans (Nat.pow_le_pow_right (by decide) ?_)
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (depth_upper c d u) 2)).trans ?_
    rw [mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (show B ≤ C by unfold C; omega)
  · exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      (Nat.mul_le_mul_right _ (show A ≤ C by unfold C; omega))).trans (hA u)

/-- One constant controls the required lengths and resulting signal. -/
theorem high_dyadic (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P * H) → ℂ} {v : ∀ _p : S, Fin (P * H) → ℂ},
      let K := shortLength (orderOffset s) u
      let J := auxStep H K
      2 ^ (C * (u + 1)) ≤ H → 2 ^ (C * (u + 1) ^ 2) ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card : ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹ : ℝ) ^ u ≤ τ ^ (2 ^ s) * δ → Direct W s K δ τ →
      LocalRows W.toWaves S (P * H) 1 v →
      4 * D * δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹ : ℝ) ^ (C * (u + 1)) < rows (2 ^ s) (padded (P * H) J) (primes J) (padWord B) := by
  obtain ⟨c, hc, h⟩ := high_finite hs
  obtain ⟨C, hC, hcal⟩ := calibration s (orderOffset s) hc
  refine ⟨C, hC, ?_⟩
  intro u P H W D δ τ S w B v K J hH hP hS hD hw hcap hB hδ hτ hcost hd hv hcorr
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hcal u
  exact h₄.trans_lt (h (h₁.trans hH) (h₂.trans hP) (h₃.trans hP) hS hD hw hcap
    hB hδ hτ hcost hd hv hcorr)

end Chowla.Extract
