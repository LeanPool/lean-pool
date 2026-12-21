/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Raising.Appendix
public import LeanPool.OrdinaryChowla.Gram.PrimeSupply
public import LeanPool.OrdinaryChowla.Ladder.Spacing

/-! # Uniform raising and the weight cap for the approximation theorem

The count required of the prime set is a lower bound in a narrow band.
The density of its reciprocal weights in the full dyadic prime interval
is then at most the exponential of twice the cost parameter.
-/

@[expose] public section
noncomputable section
open Filter
open Real (exp log)

namespace Chowla.Raise

open Levels Levels.Harmonic Levels.Band
open Law (primes mem_primes)

variable {H B j J : ℕ} {P : Finset ℕ} {Z c ξ z δ : ℝ} {W : Waves}

theorem scale_tendsto : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

namespace Large

variable (h : Large H B P Z ξ z)
include h

lemma valid : (atLevel H B P Z ξ 0).Valid :=
  (h.parameters (by simpa using (show (4 : ℝ) ≤ scale H by linarith [h.large]))
    le_rfl (zero_le_one.trans h.scale_one)).1

lemma sub : P ⊆ primes B := by
  intro p hp
  refine mem_primes.mpr ⟨⟨(h.left p hp).le, ?_⟩, h.prime p hp⟩
  have hle : p ≤ 2 * B := h.valid.prime_le hp
  refine hle.lt_of_ne ?_
  intro heq
  have hd : 2 ∣ p := heq.symm ▸ dvd_mul_right _ _
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (h.prime p hp)).mp hd
  have hB : 1 < (B : ℝ) := by
    have hpos : (0 : ℝ) < B := by exact_mod_cast h.base
    linarith [Real.log_le_sub_one_of_pos hpos, h.log_one]
  have hB' : 1 < B := by exact_mod_cast hB
  omega

lemma dyadic_card : (2 : ℝ) * (primes B).card ≤ exp (2 * z) * P.card := by
  have hz : 256 ≤ exp z := by
    have ha := Real.add_one_le_exp (z / 2)
    have hb : 16 ≤ exp (z / 2) := by linarith [h.height]
    rw [show z = z / 2 + z / 2 by ring, Real.exp_add]
    nlinarith
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le h.log_one)
  calc
    _ ≤ 8 * (B : ℝ) := by linarith only [Gram.dyadic_upper h.base]
    _ ≤ 8 * (32 * exp z * log B * P.card) :=
      mul_le_mul_of_nonneg_left h.count (by norm_num)
    _ = 256 * (exp z * P.card * log B) := by ring
    _ ≤ exp z * (exp z * P.card * log B) :=
      mul_le_mul_of_nonneg_right hz
        (mul_nonneg (by positivity) (zero_le_one.trans h.log_one))
    _ = _ := by rw [two_mul, Real.exp_add]; ring

theorem cap (p : P) :
    ((primes B).card : ℝ) * weight P p ≤ exp (2 * z) := by
  have hw : weight P p ≤ 2 / (P.card : ℝ) := by
    rw [← Fintype.card_coe]
    exact h.valid.weight_max p
  refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr h.nonempty)),
    mul_comm]
  exact h.dyadic_card

end Large

/-- The input from Part D specialized to the parameters of the walk. -/
def LargeApprox (W : Waves) (c : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ : ℝ),
    Large H B P Z ξ ((Ladder.triple H) ^ c) →
    ∀ j : ℕ, (j : ℝ) + 4 ≤ scale H →
      Approximation W P (H * B ^ (j + 1)) (exp (-((Ladder.triple H) ^ c)))

/-- All constants in the one-step bound can be fixed before the prime
set, level, and center have been chosen. -/
theorem WaveNets.uniform (hn : WaveNets W) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ z : ℝ),
      Large H B P Z ξ z → ∀ j : ℕ, (j : ℝ) + 4 ≤ scale H →
      Approximation W P (H * B ^ (j + 1)) (exp (-z)) →
      Ladder.Raised W P (Z * (B : ℝ) ^ j) (Z * (B : ℝ) ^ (j + 1))
        (H * B ^ j) (H * B ^ (j + 1)) ξ z := by
  obtain ⟨C, hC, he⟩ := hn.cover
  obtain ⟨M, hM⟩ := eventually_atTop.mp he
  filter_upwards [scale_tendsto.eventually_ge_atTop C, eventually_ge_atTop M] with H hu hm
  intro B P Z ξ z h j hj ha
  exact h.raised hj hC hu hn.relative (hM _ (hm.trans (h.length_large j))) ha

/-- The quantitative conclusion with the actual threshold of the walk. -/
theorem WaveNets.raised (hn : WaveNets W) (ha : LargeApprox W c) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z ξ : ℝ),
      Large H B P Z ξ (Ladder.z (Ladder.threshold c H)) →
      ∀ j : ℕ, j ≤ J →
      Ladder.Raised W P (Z * (B : ℝ) ^ j) (Z * (B : ℝ) ^ (j + 1))
        (H * B ^ j) (H * B ^ (j + 1)) ξ (Ladder.z (Ladder.threshold c H)) := by
  filter_upwards [hn.uniform, ha, scale_tendsto.eventually_ge_atTop ((J : ℝ) + 4),
    Ladder.triple_tendsto.eventually_gt_atTop 0] with H h₁ h₂ h₃ ht
  rw [Ladder.threshold_z c ht]
  intro B P Z ξ h j hj
  have hj' := (add_le_add_left (Nat.cast_le.mpr hj : (j : ℝ) ≤ J) 4).trans h₃
  intros r k a hr hr' hk hk' hw hcost
  exact h₁ B P Z ξ _ h j hj' (h₂ B P Z ξ h j hj') hr hr' hk hk' hw hcost

theorem WaveNets.raising (hn : WaveNets W) (ha : LargeApprox W c) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (B : ℕ) (P : Finset ℕ) (Z : ℝ),
      Large H B P Z ((Ladder.threshold c H) ^ 10) (Ladder.z (Ladder.threshold c H)) →
      Raising W P J H B Z (Ladder.threshold c H) (Ladder.z (Ladder.threshold c H)) := by
  filter_upwards [hn.raised ha J] with H h
  intro B P Z hh
  exact Ladder.raising_of_raised fun j hj => h B P Z _ hh j (by omega)

end Chowla.Raise
