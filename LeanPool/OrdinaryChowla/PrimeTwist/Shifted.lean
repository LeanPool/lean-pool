/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.FrequencyGrid
public import LeanPool.OrdinaryChowla.PrimeTwist.Majorant

/-!
# Uniform estimates on translated frequency grids

The mean square is unchanged after translating the grid and multiplying
the vertex coefficients by the resulting phases. Only the diagonal of
the auxiliary frequency set contributes a principal term.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {ι κ γ : Type*} {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {u : γ → ℝ} {v : γ → ι → ℂ} {w : γ → κ → ℂ}
  {L : Finset γ} {m : ℕ} {Y Q M B : ℝ}

theorem series_translate (S : Finset ι) (v : ι → ℂ) (x : ι → ℝ) (s t : ℝ) :
    series S v x (s + t) = series S (fun i => v i * osc t (x i)) x s := by
  refine sum_congr rfl fun i _ => ?_
  rw [osc_add_left]
  ring

theorem diffWeight_norm {k l : γ} {i : ι} (hk : ‖v k i‖ ≤ 1) (hl : ‖v l i‖ ≤ 1) :
    ‖diffWeight v k l i‖ ≤ 1 := by
  rw [diffWeight, norm_mul, norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) hl).trans hk

theorem shifted_product (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (u : γ → ℝ) (k l : γ) (hw : ∀ i ∈ S, ‖diffWeight v k l i‖ ≤ 1)
    (hv : ∀ j ∈ T, ‖diffWeight w k l j‖ ≤ 1) :
    ∑ z ∈ grid m, ‖series S (diffWeight v k l) (Real.log ∘ x) (diffTime u k l z)‖ *
      ‖series T (diffWeight w k l) (Real.log ∘ y) (diffTime u k l z)‖ ≤
      ((5121 * (m : ℝ)) ^ 2 * (4 * M)) * Real.sqrt ((S.card : ℝ) * T.card) := by
  simp_rw [diffTime, add_sub_assoc, series_translate]
  refine mean_product hY hm hS hT ?_ ?_
  · intro i hi
    rw [norm_mul, norm_osc, mul_one]
    exact hw i hi
  · intro j hj
    rw [norm_mul, norm_osc, mul_one]
    exact hv j hj

theorem dyadic_card_le (hQ : 1 ≤ Q) : ((dyadicPrimes Q).card : ℝ) ≤ 3 * Q := by
  have hQ₀ : 0 < Q := by linarith
  have hcard : (dyadicPrimes Q).card ≤ ⌈2 * Q⌉₊ := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  exact (Nat.cast_le.mpr hcard).trans ((Nat.ceil_lt_add_one (by positivity)).le.trans
    (by linarith))

open scoped Classical in
/-- Extra allowance on the diagonal of the frequency comparison. -/
def diagCoeff (P : Finset ℕ) (k l : γ) : ℝ :=
  if k = l then 18432 * (P.card : ℝ) ^ 2 else 0

theorem diagCoeff_nonneg (P : Finset ℕ) (k l : γ) : 0 ≤ diagCoeff P k l := by
  classical
  unfold diagCoeff
  split <;> positivity

/-- Bound on the translated prime sums with a decaying diagonal correction. -/
def ShiftBound (P : Finset ℕ) (m : ℕ) (L : Finset γ) (u : γ → ℝ) (B : ℝ) : Prop :=
  ∀ k ∈ L, ∀ l ∈ L, ∀ z ∈ grid m,
    ‖primeSum P (1 : DirichletCharacter ℂ 1) (diffTime u k l z)‖ ^ 2 ≤
      2 * B ^ 2 + diagCoeff P k l * tailWeight (time z)

/-- Uniformity hypotheses for the translated prime sums. -/
structure FrequencyControl (m : ℕ) (L : Finset γ) (u : γ → ℝ) (Y Z : ℝ) : Prop where
  upper : ∀ k ∈ L, ∀ l ∈ L, ∀ z ∈ grid m, |diffTime u k l z| ≤ Z
  lower : ∀ k ∈ L, ∀ l ∈ L, k ≠ l → ∀ z ∈ grid m, Y ≤ |diffTime u k l z|

theorem shiftBound_of_control {Z : ℝ} (hQ : 1 ≤ Q) (hQY : Q ≤ Y)
    (hN : 0 < ((dyadicPrimes Q).card : ℝ))
    (hF : FrequencyControl m L u Y Z)
    (hp : ∀ t : ℝ, |t| ≤ Z →
      ‖primeSum (dyadicPrimes Q) (1 : DirichletCharacter ℂ 1) t‖ ≤
        96 * ((dyadicPrimes Q).card : ℝ) / (1 + |t|) +
          576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)) :
    ShiftBound (dyadicPrimes Q) m L u
      (600000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)) := by
  classical
  intro k hk l hl z hz
  have h := hp _ (hF.upper k hk l hl z hz)
  let n := ((dyadicPrimes Q).card : ℝ)
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ (dyadicPrimes Q).card by exact_mod_cast hN)
  have hn₂ : 1 ≤ n ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn (by norm_num)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  by_cases he : k = l
  · subst l
    simp only [diffTime, add_sub_cancel_right, diagCoeff, ite_true, tailWeight]
    calc
      _ ≤ 2 * (576000 * n ^ ((2 : ℝ) / 3)) ^ 2 + 2 * (96 * n / (1 + |time z|)) ^ 2 := by
        change (96 * n / (1 + |time z|) + 576000 * n ^ ((2 : ℝ) / 3)) ^ 2 ≤ _
        nlinarith [sq_nonneg (576000 * n ^ ((2 : ℝ) / 3) - 96 * n / (1 + |time z|))]
      _ ≤ _ := by
        refine add_le_add ?_ (le_of_eq (by unfold n; rw [div_pow]; ring))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) 2) (by norm_num)
  · have hsep := hF.lower k hk l hl he z hz
    have hmain : 96 * n / (1 + |diffTime u k l z|) ≤ 288 := by
      rw [div_le_iff₀ (by positivity)]
      unfold n
      linarith [dyadic_card_le hQ]
    simp only [diagCoeff, he, ite_false, zero_mul, add_zero]
    have hsum : 96 * n / (1 + |diffTime u k l z|) + 576000 * n ^ ((2 : ℝ) / 3) ≤
        600000 * n ^ ((2 : ℝ) / 3) := by linarith
    exact (pow_le_pow_left₀ (by positivity) hsum 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))

end Chowla.PrimeTwist.Spectrum
