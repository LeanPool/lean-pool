/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Band
public import LeanPool.OrdinaryChowla.Law.Covariance
public import LeanPool.OrdinaryChowla.Law.Swap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovery of a signed prediction on the upper scale

For each prime in the band, extend the nonnegative integral up to twice
that prime and pass to the quotient grid. Covariance of the prediction
then leaves the recovery error on the lower scale. Translation invariance
gives the same estimate for a sliding average.
-/

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Law

variable {u : Cut} {P p : ℕ} {f C : Obs} {t : ℝ}

private theorem Fit.recover_quotient (hf : Fit u (4 * P) f (t ^ 2)) (ht : 0 < t)
    (hC : UnitBound C) (hp : p ∈ primes P) :
    I u 2 (fun X n => |C X (p * n) + f X (p * n)|) ≤
      I u 2 (fun X n => |f X n - C X (p * n)|) + 3 * t := by
  obtain ⟨⟨_, hu⟩, hp'⟩ := mem_primes.mp hp
  have hF := hf.bound.bdd.comp (p * ·)
  have hG := (bdd_const (L p)).mul hf.bound.bdd
  have hC' := hC.bdd.comp (p * ·)
  have he : I u 2 (fun X n => |f X (p * n) - L p * f X n|) ≤ 3 * t := by
    have hsq := I_dist_sq_le u 2 hF hG
    have hcov := hf.covariance (b := 2) hp'.pos (by omega)
    rw [Nat.cast_ofNat] at hsq
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hsq, hcov, sq_nonneg t]
  have ha := (hf.bound.bdd.sub hC').abs
  have hb := (hF.sub hG).abs
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← I_add u 2 ha hb]
  apply I_mono u 2 (hC'.add hF).abs (ha.add hb)
  intro X n
  rw [L_prime hp', neg_one_mul, sub_neg_eq_add, abs_sub_comm]
  calc
    _ = |(C X (p * n) - f X n) + (f X (p * n) + f X n)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _

/-- Bounding the mark mass by twice the band origin gives a uniform
coefficient for the lower-scale recovery and covariance errors. -/
theorem Fit.recover_prime (hf : Fit u (4 * P) f (t ^ 2)) (ht : 0 < t)
    (hC : UnitBound C) (hp : p ∈ primes P) :
    I u (2 * P) (fun X n => Erase.mark p n * |C X n + f X n|) ≤
      (2 * P : ℝ) * (I u 2 (fun X n => |f X n - C X (p * n)|) + 3 * t) := by
  obtain ⟨⟨hl, hu⟩, hp'⟩ := mem_primes.mp hp
  have hA := (hC.bdd.add hf.bound.bdd).abs
  have hB : Bdd (fun _ n => Erase.mark p n) := bdd_mark p 0
  refine (I_prefix u (show 2 * P ≤ p * 2 by omega) (hB.mul hA)
    (fun X n => mul_nonneg (Erase.mark_nonneg _ _) (abs_nonneg _))).trans ?_
  simp only [Erase.mark, ite_mul, zero_mul]
  rw [I_dilate u 2 (fun X n => (p : ℝ) * |C X n + f X n|) hp'.pos,
    I_const_mul u 2 _ (hA.comp (p * ·))]
  exact mul_le_mul (by exact_mod_cast hu.le) (hf.recover_quotient ht hC hp)
    (I_nonneg u 2 (hA.comp (p * ·)) (fun _ _ => abs_nonneg _)) (by positivity)

/-- Weighted upper-scale recovery, including the empty prime band. -/
theorem Fit.recoverMean (hf : Fit u (4 * P) f (t ^ 2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2 * P) (fun X n => markMean P X n * |C X n + f X n|) ≤
      (2 * P : ℝ) * (recoveryCost u P f C + 3 * t) := by
  let A (p : ℕ) : Obs := fun X n => Erase.mark p n * |C X n + f X n|
  have hA : ∀ p ∈ primes P, Bdd (A p) :=
    fun p _ => (bdd_mark p 0).mul (hC.bdd.add hf.bound.bdd).abs
  simp only [markMean, expect_mul]
  rw [I_expect u (2 * P) (primes P) A hA]
  calc
    _ ≤ 𝔼 p ∈ primes P, (2 * P : ℝ) * (I u 2 (fun X n => |f X n - C X (p * n)|) + 3 * t) :=
      expect_le_expect (fun p hp => hf.recover_prime ht hC hp)
    _ ≤ _ := by
      rw [← mul_expect, expect_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (mul_pos zero_lt_two (Nat.cast_pos.mpr hP)).le
      refine add_le_add le_rfl ?_
      by_cases h : (primes P).Nonempty
      · rw [expect_const h]
      simp only [not_nonempty_iff_eq_empty.mp h, expect_empty]
      positivity

private theorem I_average_shift_eq {α : Type*} (u : Cut) (b : ℕ) {g : Obs}
    (hg : Bdd g) (s : Finset α) (hs : s.Nonempty) (v : α → ℕ) :
    I u b (fun X n => 𝔼 i ∈ s, g X (n + v i)) = I u b g := by
  rw [I_expect u b s (fun i X n => g X (n + v i)) (fun i _ => hg.comp (· + v i))]
  simp only [I_shift u b hg, expect_const hs]

/-- Sliding the marked error over a word of length P costs nothing. -/
theorem Fit.recoverMean_shift (hf : Fit u (4 * P) f (t ^ 2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2 * P) (fun X n => 𝔼 v ∈ range P,
      markMean P X (n + v) * |C X (n + v) + f X (n + v)|) ≤
      (2 * P : ℝ) * (recoveryCost u P f C + 3 * t) := by
  have h := (reads_markMean P).bdd.mul (hC.bdd.add hf.bound.bdd).abs
  rw [I_average_shift_eq u _ h (range P) ⟨0, mem_range.mpr hP⟩ (fun i => i)]
  exact hf.recoverMean ht hP hC

/-- The same sliding estimate with finite word coordinates. -/
theorem Fit.recoverMean_fin (hf : Fit u (4 * P) f (t ^ 2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2 * P) (fun X n => 𝔼 v : Fin P,
      markMean P X (n + v.val) * |C X (n + v.val) + f X (n + v.val)|) ≤
      (2 * P : ℝ) * (recoveryCost u P f C + 3 * t) := by
  have h := (reads_markMean P).bdd.mul (hC.bdd.add hf.bound.bdd).abs
  rw [I_average_shift_eq u _ h (univ : Finset (Fin P)) ⟨⟨0, hP⟩, mem_univ _⟩ Fin.val]
  exact hf.recoverMean ht hP hC

end Chowla.Law
