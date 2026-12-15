/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Strip.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-! # Counting lattice labels in a Euclidean disk -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open IsotropicVariance.Paper.Proofs.Labels

namespace FPPFluctuations.Strip

private theorem top_abs_lon_sub_le_dist (x y : Pt 1) :
    |Pt.lon x - Pt.lon y| ≤ dist x y := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) dist_nonneg two_ne_zero).mp
  rw [sq_abs, dist_sq_eq_lon_tr]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem top_label_lon (p : ℤ × ℤ) : Pt.lon (label p) = (p.1 : ℝ) := rfl

private theorem top_label_tr (p : ℤ × ℤ) : Pt.tr (label p) 0 = (p.2 : ℝ) := by
  simp [label, pt, Pt.mk, Pt.tr]

private theorem top_mem_int_box {a b k : ℤ} {R : ℝ} (hb : R ≤ (b : ℝ))
    (hk : |(k : ℝ) - (a : ℝ)| ≤ R) : k ∈ Finset.Icc (a - b) (a + b) := by
  obtain ⟨hl, hu⟩ := abs_le.mp (hk.trans hb)
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · exact_mod_cast (show (a : ℝ) - b ≤ k by linarith only [hl])
  · exact_mod_cast (show (k : ℝ) ≤ a + b by linarith only [hu])

private theorem top_card_int_box (a b : ℤ) (hb : 0 ≤ b) :
    ((Finset.Icc (a - b) (a + b)).card : ℝ) = 2 * b + 1 := by
  have h := Int.card_Icc_of_le (a := a - b) (b := a + b) (by omega)
  exact_mod_cast (show ((Finset.Icc (a - b) (a + b)).card : ℤ) = 2 * b + 1 by omega)

/-- A set of lattice labels in a disk of radius `R` about a label has quadratic cardinality. -/
theorem top_ncard_le_of_dist_label_le {S : Set (ℤ × ℤ)} {p : ℤ × ℤ} {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ q ∈ S, dist (label q) (label p) ≤ R) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (2 * R + 3) ^ 2 := by
  classical
  let b := ⌈R⌉
  have hb : R ≤ (b : ℝ) := Int.le_ceil _
  have hb₀ : 0 ≤ b := by exact_mod_cast (hR.trans hb)
  let box := (Finset.Icc (p.1 - b) (p.1 + b)).product (Finset.Icc (p.2 - b) (p.2 + b))
  have hbox : S ⊆ (box : Set (ℤ × ℤ)) := by
    intro q hq
    apply Finset.mem_product.mpr
    have h₁ := (top_abs_lon_sub_le_dist (label q) (label p)).trans (hS q hq)
    have h₂ := (abs_tr_sub_le_dist (label q) (label p) 0).trans (hS q hq)
    rw [top_label_lon, top_label_lon] at h₁
    rw [top_label_tr, top_label_tr] at h₂
    exact ⟨top_mem_int_box hb h₁, top_mem_int_box hb h₂⟩
  refine ⟨box.finite_toSet.subset hbox, ?_⟩
  have hc : S.ncard ≤ box.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hbox box.finite_toSet
  calc
    (S.ncard : ℝ) ≤ (box.card : ℝ) := Nat.cast_le.mpr hc
    _ = (2 * (b : ℝ) + 1) ^ 2 := by
      rw [show box.card = _ from Finset.card_product _ _, Nat.cast_mul,
        top_card_int_box _ _ hb₀, top_card_int_box _ _ hb₀, pow_two]
    _ ≤ (2 * R + 3) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith only [Int.ceil_lt_add_one R]

end FPPFluctuations.Strip
