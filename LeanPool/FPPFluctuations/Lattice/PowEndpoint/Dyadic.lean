/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second moments of increments control deviations on a half-line by dyadic subdivision. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPLattice

private theorem pow_endpoint_measure_increment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℤ → Ω → ℝ)
    {C : ℝ} (hint : ∀ i j, Integrable (fun ω => (Z i ω - Z j ω) ^ 2) P)
    (hbound : ∀ i j, (∫ ω, (Z i ω - Z j ω) ^ 2 ∂P) ≤ C * |(i : ℝ) - j|)
    (i j : ℤ) {t : ℝ} (ht : 0 < t) :
    P {ω | t < |Z j ω - Z i ω|} ≤ ENNReal.ofReal (C * |(j : ℝ) - i| / t ^ 2) := by
  let f := fun ω => (Z j ω - Z i ω) ^ 2
  have hf : Integrable f P := hint j i
  calc
    _ ≤ ENNReal.ofReal (∫ ω, (t ^ 2)⁻¹ * f ω ∂P) :=
      (hf.const_mul _).measure_le_integral
        (ae_of_all _ fun ω => mul_nonneg (by positivity) (sq_nonneg _)) (fun ω hw => by
          change t < |Z j ω - Z i ω| at hw
          rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos ht), one_mul]
          dsimp only [f]
          rw [← sq_abs (Z j ω - Z i ω)]
          exact pow_le_pow_left₀ ht.le hw.le 2)
    _ ≤ _ := by
      rw [integral_const_mul, ← div_eq_inv_mul]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hbound j i) (sq_nonneg _))

/-- The probability of a large excursion in a dyadic block admits a bound with
exponential base (5/2) in the depth. This gives summable bounds after dividing
by the square of the block length. -/
theorem pow_endpoint_measure_dyadic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℤ → Ω → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ i j, Integrable (fun ω => (Z i ω - Z j ω) ^ 2) P)
    (hbound : ∀ i j, (∫ ω, (Z i ω - Z j ω) ^ 2 ∂P) ≤ C * |(i : ℝ) - j|)
    (m : ℕ) (a : ℤ) {t : ℝ} (ht : 0 < t) :
    P {ω | ∃ y : ℤ, a ≤ y ∧ y ≤ a + 2 ^ m ∧ t < |Z y ω - Z a ω|} ≤
      ENNReal.ofReal (4000 * C * (5 / 2 : ℝ) ^ m / t ^ 2) := by
  let E (m : ℕ) (a : ℤ) (t : ℝ) :=
    {ω | ∃ y : ℤ, a ≤ y ∧ y ≤ a + 2 ^ m ∧ t < |Z y ω - Z a ω|}
  change P (E m a t) ≤ _
  induction m generalizing a t with
  | zero =>
    have hsub : E 0 a t ⊆ {ω | t < |Z (a + 1) ω - Z a ω|} := by
      rintro ω ⟨y, hay, hya, hy⟩
      simp only [pow_zero] at hya
      have hh : y = a ∨ y = a + 1 := by omega
      rcases hh with rfl | rfl
      · simp only [sub_self, abs_zero] at hy
        exact (ht.not_gt hy).elim
      · exact hy
    refine (measure_mono hsub).trans ((pow_endpoint_measure_increment P Z hint hbound a (a + 1)
    ht).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    simp only [Int.cast_add, Int.cast_one, add_sub_cancel_left, abs_one, mul_one, pow_zero]
    exact div_le_div_of_nonneg_right (by linarith only [hC]) (sq_nonneg _)
  | succ m ih =>
    let b : ℤ := a + 2 ^ m
    let B := {ω | t / 10 < |Z b ω - Z a ω|}
    let t' := 9 * t / 10
    have ht' : 0 < t' := by dsimp [t']; positivity
    have hsub : E (m + 1) a t ⊆ (E m a t' ∪ E m b t') ∪ B := by
      rintro ω ⟨y, hay, hyu, hy⟩
      by_cases hyb : y ≤ b
      · exact Or.inl (Or.inl ⟨y, hay, hyb, by dsimp [t']; linarith only [ht, hy]⟩)
      · by_cases hb : ω ∈ B
        · exact Or.inr hb
        · refine Or.inl (Or.inr ⟨y, le_of_not_ge hyb, ?_, ?_⟩)
          · dsimp [b]
            rw [pow_succ] at hyu
            omega
          · have htri := abs_sub_le (Z y ω) (Z b ω) (Z a ω)
            have hb' : |Z b ω - Z a ω| ≤ t / 10 := le_of_not_gt hb
            dsimp [t']
            linarith only [htri, hb', hy]
    have hB := pow_endpoint_measure_increment P Z hint hbound a b
      (show 0 < t / 10 by positivity)
    have hdist : |(b : ℝ) - a| = (2 : ℝ) ^ m := by
      simp only [b, Int.cast_add, Int.cast_pow, Int.cast_ofNat, add_sub_cancel_left]
      exact abs_of_nonneg (by positivity)
    change P B ≤ _ at hB
    rw [hdist] at hB
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add ((measure_union_le _ _).trans (add_le_add (ih a ht') (ih b ht')))
      hB).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpow : (2 : ℝ) ^ m ≤ (5 / 2 : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have hden : 0 < t ^ 2 := sq_pos_of_pos ht
    calc
      _ = ((800000 / 81 : ℝ) * (C * (5 / 2 : ℝ) ^ m) +
          100 * (C * (2 : ℝ) ^ m)) / t ^ 2 := by dsimp [t']; ring
      _ ≤ (4000 * (5 / 2) * (C * (5 / 2 : ℝ) ^ m)) / t ^ 2 := by
        apply div_le_div_of_nonneg_right _ hden.le
        linarith only [mul_le_mul_of_nonneg_left hpow hC,
          mul_nonneg hC (pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) m)]
      _ = _ := by rw [pow_succ]; ring

/-- A linear boundary on the positive half-line has a summable dyadic error. -/
theorem pow_endpoint_measure_linear
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℤ → Ω → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hint : ∀ i j, Integrable (fun ω => (Z i ω - Z j ω) ^ 2) P)
    (hbound : ∀ i j, (∫ ω, (Z i ω - Z j ω) ^ 2 ∂P) ≤ C * |(i : ℝ) - j|)
    (m : ℕ) (a : ℤ) {q : ℝ} (hq : 0 < q) :
    P {ω | ∃ y : ℤ, a + 2 ^ m ≤ y ∧ q * ((y : ℝ) - a) < |Z y ω - Z a ω|} ≤
      ENNReal.ofReal ((80000 / 3) * C * (5 / 8 : ℝ) ^ m / q ^ 2) := by
  let t (j : ℕ) := q * (2 : ℝ) ^ (m + j)
  let A (j : ℕ) :=
    {ω | ∃ y : ℤ, a ≤ y ∧ y ≤ a + 2 ^ (m + j + 1) ∧ t j < |Z y ω - Z a ω|}
  have hsub : {ω | ∃ y : ℤ, a + 2 ^ m ≤ y ∧ q * ((y : ℝ) - a) < |Z y ω - Z a ω|} ⊆
      ⋃ j, A j := by
    rintro ω ⟨y, hlow, hy⟩
    have hd : 0 ≤ y - a := by
      have hpos : (0 : ℤ) ≤ 2 ^ m := by positivity
      omega
    let d := (y - a).toNat
    have hd' : (d : ℤ) = y - a := Int.toNat_of_nonneg hd
    have hlow' : 2 ^ m ≤ d := by
      have he : (2 : ℤ) ^ m ≤ (d : ℤ) := by rw [hd']; omega
      exact_mod_cast he
    have hex : ∃ j : ℕ, d < 2 ^ (m + j + 1) := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt d (by decide : 1 < (2 : ℕ))
      refine ⟨k, hk.trans_le ?_⟩
      exact pow_le_pow_right₀ (by decide) (by omega)
    let j := Nat.find hex
    have hu := Nat.find_spec hex
    have hl : 2 ^ (m + j) ≤ d := by
      cases hj : j with
      | zero => simpa only [hj, add_zero] using hlow'
      | succ k =>
        have hj' : k < Nat.find hex := by change k < j; omega
        exact le_of_not_gt (Nat.find_min hex hj')
    have hcast : ((d : ℕ) : ℝ) = (y : ℝ) - a := by exact_mod_cast hd'
    have hle : (2 : ℝ) ^ (m + j) ≤ (y : ℝ) - a := by
      rw [← hcast]
      exact_mod_cast hl
    have hlu : ((y - a) : ℤ) < (2 : ℤ) ^ (m + j + 1) := by
      rw [← hd']
      exact_mod_cast hu
    exact mem_iUnion.mpr ⟨j, y, by omega, by omega,
      (mul_le_mul_of_nonneg_left hle hq.le).trans_lt hy⟩
  let K : ℝ := 10000 * C * (5 / 8 : ℝ) ^ m / q ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hterm (j : ℕ) : P (A j) ≤ ENNReal.ofReal K * (ENNReal.ofReal (5 / 8)) ^ j := by
    refine (pow_endpoint_measure_dyadic P Z hC hint hbound (m + j + 1) a
      (show 0 < t j by dsimp [t]; positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 5 / 8),
      ← ENNReal.ofReal_mul hK]
    congr 1
    dsimp [K, t]
    rw [pow_succ, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    calc
      _ = 10000 * C * ((5 / 2 : ℝ) ^ (m + j) / ((2 : ℝ) ^ 2) ^ (m + j)) / q ^ 2 := by ring
      _ = _ := by
        rw [← div_pow, show (5 / 2 : ℝ) / 2 ^ 2 = 5 / 8 by norm_num, pow_add]
        ring
  refine (measure_mono hsub).trans ((measure_iUnion_le A).trans
    ((tsum_le_tsum hterm).trans_eq ?_))
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 5 / 8),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 - 5 / 8),
    ← ENNReal.ofReal_mul hK]
  congr 1
  dsimp [K]
  ring

end FPPLattice
