/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Law.Progression
public import LeanPool.OrdinaryChowla.Law.Omit
public import LeanPool.OrdinaryChowla.Law.Jensen
public import LeanPool.OrdinaryChowla.Law.RecoverMean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two estimates for the ordinary law -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open scoped BigOperators

/-- A common prediction on prime progressions with a small sliding dictionary.
All costs are evaluated after taking the ordinary limit. -/
def Recovery (u : Cut) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ P : ℕ, N ≤ P ∧
    ∃ (C : Obs) (D : Finset (Fin P → ℝ)) (g : Obs),
      UnitBound C ∧ Slides P C D ∧
      Real.log D.card ≤ η * (primes P).card ∧
      Fit u 2 g (η ^ 2) ∧ recoveryCost u P g C ≤ η

/-- At a fixed tolerance the prime progression average is detected by
a family of waves with small marked Liouville pairing. -/
def Detection (u : Cut) (s : Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
      ∀ (C : Obs) (D : Finset (Fin P → ℝ)), UnitBound C → Slides P C D →
        ∃ (d : ℕ) (W : Fin (d + 1) → Fin P → ℂ),
          (∀ i j, ‖W i j‖ ≤ 1) ∧
          I u (2 * P) (waveMax W (markMean P) (fun _ n => L n)) ≤ η * P ^ 2 ∧
          ∀ X n, |unmarked P s C X n| ≤ ε + K / P * waveMax W (fun _ _ => 1) C X n

variable {u : Cut} {s : Finset ℕ} {P : ℕ} {f g C : Obs} {t η : ℝ}

theorem recovery_triangle (u : Cut) (P : ℕ)
    (hf : UnitBound f) (hg : UnitBound g) (hC : UnitBound C) :
    recoveryCost u P f C ≤ I u 2 (fun X n => |f X n - g X n|) + recoveryCost u P g C := by
  unfold recoveryCost
  by_cases hp : (primes P).Nonempty
  · rw [← expect_const hp (I _ _ _), ← expect_add_distrib]
    apply expect_le_expect
    intro p hp
    have h := hC.bdd.comp (p*·)
    rw [← I_add _ _ (hf.bdd.sub hg.bdd).abs (hg.bdd.sub h).abs]
    exact I_mono _ _ (hf.bdd.sub h).abs ((hf.bdd.sub hg.bdd).abs.add (hg.bdd.sub h).abs)
      fun X n => abs_sub_le _ _ _
  simp only [not_nonempty_iff_eq_empty.mp hp, expect_empty, add_zero]
  exact I_nonneg _ _ (hf.bdd.sub hg.bdd).abs fun X n => abs_nonneg _

/-- Pairwise differences of the shifts, viewed in the rationals. -/
def diffs (s : Finset ℕ) : Finset ℚ :=
  (s ×ˢ s).image (fun a => (a.1 : ℚ) - a.2)

theorem refine_prediction (s : Finset ℕ) (hP : 0 < P) (ht : 0 < t)
    (htη : t ≤ η) (hg : Fit u 2 g (η ^ 2)) (hC : UnitBound C)
    (hc : recoveryCost u P g C ≤ η) :
    ∃ f : Obs, Fit u (4 * P) f (t ^ 2) ∧ Exterior (diffs s) f ∧
        Exterior (diffs (range P)) f ∧ recoveryCost u P f C ≤ 4 * η := by
  obtain ⟨f, hf, hE⟩ := exists_fit_away u (4 * P) (diffs s ∪ diffs (range P)) (pow_pos ht 2)
  refine ⟨f, hf, hE.mono subset_union_left, hE.mono subset_union_right, ?_⟩
  have h := ((hf.restrict (show 2 ≤ 4 * P by omega)).weaken
    (pow_le_pow_left₀ ht.le htη 2)).dist_le hg
    (by linarith : 0 ≤ 3 * η) (by push_cast; nlinarith [sq_nonneg η])
  linarith only [recovery_triangle u P hf.bound hg.bound hC, h, hc]

theorem test_cost_le (P : ℕ) (hP : 0 < P) (ht : 0 < t)
    (h : t * (8 * (P : ℝ) ^ 3 + 1) ≤ η) :
    (P : ℝ) * (t ^ 2 * ((↑(2 * P : ℕ) : ℝ) * (2 * (P : ℝ)) ^ 2) + t ^ 2) / (2 * t) ≤
    η * P ^ 2 := by
  push_cast
  calc
    _ = ((P : ℝ) / 2) * (t * (8 * (P : ℝ) ^ 3 + 1)) := by field_simp; ring
    _ ≤ ((P : ℝ) / 2) * η := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      have hη := (show 0 < t * (8 * (P : ℝ) ^ 3 + 1) by positivity).trans_le h
      have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
      rw [mul_comm η]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hη.le

theorem Fit.wave_prediction {D : Type*} [Fintype D] [Nonempty D]
    (hf : Fit u (4 * P) f (t ^ 2)) (hP : 0 < P) (ht : 0 < t)
    (htη : t ≤ η) (hb : t * (8 * (P : ℝ) ^ 3 + 1) ≤ η)
    (hE : Exterior (diffs (range P)) f)
    (hC : UnitBound C) (hc : recoveryCost u P f C ≤ 4 * η)
    (W : D → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2 * P) (waveMax W (markMean P) (fun _ n => L n)) ≤ η * P ^ 2) :
    I u (2 * P) (waveMax W (markMean P) C) ≤ 16 * η * P ^ 2 := by
  have hj := (hf.restrict (show 2 * P ≤ 4 * P by omega)).wave_jensen ht W hW
    (reads_markMean P) (markMean_bound P) hE
  have h₀ : I u (2 * P) (waveMax W (markMean P) f) ≤ 2 * η * P ^ 2 := by
    linarith only [hj, hw, test_cost_le P hP ht hb]
  have hn : Bdd (fun X n => -f X n) := by
    simpa only [neg_one_mul] using (bdd_const (-1)).mul hf.bound.bdd
  have hdiff := abs_I_waveMax_sub_le u (2 * P) W hW (reads_markMean P).bdd hC.bdd hn
  simp only [waveMax_neg, abs_of_nonneg (markMean_nonneg P _ _), sub_neg_eq_add] at hdiff
  have h₁ := mul_le_mul_of_nonneg_left (hf.recoverMean ht hP hC) (Nat.cast_nonneg P : (0 : ℝ) ≤ P)
  have h₂ := mul_le_mul_of_nonneg_left
    (show recoveryCost u P f C + 3 * t ≤ 7 * η by linarith only [hc, htη])
    (show 0 ≤ 2 * (P : ℝ) ^ 2 by positivity)
  linarith only [h₀, (le_abs_self _).trans hdiff, h₁, h₂]

end Chowla.Law
