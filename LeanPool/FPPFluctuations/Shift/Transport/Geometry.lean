/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Shift.Defs
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Labels.Geometry
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! # Lattice translations and the geometry of the square neighborhoods in Proposition `shift` -/

public section

open IsotropicVariance IsotropicVariance.Paper Set Metric
open FPPFluctuations.Strip FPPFluctuations.Array

namespace FPPFluctuations.Shift

theorem transport_lon_shift (v : ℤ × ℤ) (x : Pt 1) :
    Pt.lon (latticeShift v x) = (v.1 : ℝ) + Pt.lon x := by
  rfl

theorem transport_trv_shift (v : ℤ × ℤ) (x : Pt 1) :
    trv (latticeShift v x) = (v.2 : ℝ) + trv x := by
  change (EuclideanSpace.single (0 : Fin 1) (v.2 : ℝ)) 0 + trv x = _
  simp only [PiLp.single_apply, ite_true]

private theorem transport_trv_pt (t y : ℝ) : trv (pt t y) = y := by
  simp only [trv, pt, Pt.tr_mk, PiLp.single_apply, ite_true]

theorem transport_shift_pt (v : ℤ × ℤ) (t y : ℝ) :
    latticeShift v (pt t y) = pt ((v.1 : ℝ) + t) ((v.2 : ℝ) + y) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact transport_lon_shift v _
  · ext k
    have hk : k = (0 : Fin 1) := Subsingleton.elim _ _
    subst k
    change trv (latticeShift v (pt t y)) = trv (pt ((v.1 : ℝ) + t) ((v.2 : ℝ) + y))
    rw [transport_trv_shift, transport_trv_pt, transport_trv_pt]

theorem transport_shift_mem_strip {v : ℤ × ℤ} (hv : v.1 = 0) {n : ℝ} {x : Pt 1} :
    latticeShift v x ∈ strip n ↔ x ∈ strip n := by
  simp only [strip, mem_ofPred_eq, transport_lon_shift, hv, Int.cast_zero, zero_add]

theorem transport_image_cell (v i : ℤ × ℤ) :
    latticeShift v '' cell i = cell (i + v) := by
  suffices hh : ∀ x, latticeShift v x ∈ cell (i + v) ↔ x ∈ cell i by
    ext y
    obtain ⟨x, rfl⟩ := (latticeShift v).surjective y
    exact ⟨fun ⟨z, hz, he⟩ => (hh x).2 ((latticeShift v).injective he ▸ hz),
      fun hy => ⟨x, (hh x).1 hy, rfl⟩⟩
  intro x
  change ((_ ∈ Ico _ _) ∧ (trv (latticeShift v x) ∈ Ico _ _)) ↔
    ((_ ∈ Ico _ _) ∧ (trv x ∈ Ico _ _))
  simp only [mem_Ico, transport_lon_shift, transport_trv_shift, Prod.fst_add, Prod.snd_add,
    Int.cast_add]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ <;>
    exact ⟨⟨by linarith only [h₁], by linarith only [h₂]⟩,
      ⟨by linarith only [h₃], by linarith only [h₄]⟩⟩

theorem transport_shift_mem_thickening (v i : ℤ × ℤ) (r : ℝ) (x : Pt 1) :
    latticeShift v x ∈ cthickening r (cell (i + v)) ↔ x ∈ cthickening r (cell i) := by
  rw [← transport_image_cell, mem_cthickening_iff, mem_cthickening_iff,
    infEDist_image (latticeShift v).isometry]

private theorem transport_planar_dist_sq (x y : Pt 1) :
    dist x y ^ 2 = (Pt.lon x - Pt.lon y) ^ 2 + (trv x - trv y) ^ 2 := by
  rw [Proofs.Labels.dist_sq_eq_lon_tr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- The lower-left corner of the cell containing the point is within distance two. -/
theorem transport_dist_label_of_mem_cell {i : ℤ × ℤ} {x : Pt 1} (hx : x ∈ cell i) :
    dist x (label i) ≤ 2 := by
  obtain ⟨⟨hl, hu⟩, ⟨vl, vu⟩⟩ := hx
  have hh : Pt.lon (label i) = (i.1 : ℝ) := rfl
  have hv : trv (label i) = (i.2 : ℝ) := transport_trv_pt _ _
  rw [← pow_le_pow_iff_left₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2) two_ne_zero,
    transport_planar_dist_sq, hh, hv]
  have h₁ : 0 ≤ Pt.lon x - (i.1 : ℝ) := sub_nonneg.mpr hl
  have h₂ : Pt.lon x - (i.1 : ℝ) ≤ 1 := by linarith only [hu]
  have h₃ : 0 ≤ trv x - (i.2 : ℝ) := sub_nonneg.mpr vl
  have h₄ : trv x - (i.2 : ℝ) ≤ 1 := by change trv x < _ at vu; linarith only [vu]
  nlinarith only [
    mul_nonneg h₁ (sub_nonneg.mpr h₂), mul_nonneg h₃ (sub_nonneg.mpr h₄), h₂, h₄]

/-- Every strip point has a containing cell whose lower-left corner is also in the strip. -/
theorem transport_exists_strip_cell {n : ℝ} {x : Pt 1} (hx : x ∈ strip n) :
    ∃ i, x ∈ cell i ∧ label i ∈ strip n := by
  let i : ℤ × ℤ := (⌊Pt.lon x⌋, ⌊trv x⌋)
  refine ⟨i, ⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩, ?_⟩
  change 0 ≤ (⌊Pt.lon x⌋ : ℝ) ∧ (⌊Pt.lon x⌋ : ℝ) ≤ n
  exact ⟨(by exact_mod_cast Int.floor_nonneg.mpr hx.1), (Int.floor_le _).trans hx.2⟩

theorem transport_relevant_shift {n : ℝ} {i v : ℤ × ℤ} (hv : v.1 = 0) :
    relevantCell n i → relevantCell n (i + v) := by
  rintro ⟨x, hct, hs⟩
  exact ⟨latticeShift v x, (transport_shift_mem_thickening v i 2 x).2 hct,
    (transport_shift_mem_strip hv).2 hs⟩

theorem transport_dist_shift_step (x : Pt 1) (v : ℤ × ℤ) (h₁ : v.1 = 0)
    (h₂ : |(v.2 : ℝ)| ≤ 1) : dist (latticeShift v x) x ≤ 1 := by
  rw [← pow_le_pow_iff_left₀ dist_nonneg zero_le_one two_ne_zero, transport_planar_dist_sq,
    transport_lon_shift, transport_trv_shift, h₁, Int.cast_zero, zero_add, sub_self, zero_pow,
    zero_add, add_sub_cancel_right]
  · rw [← sq_abs (v.2 : ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  · decide

end FPPFluctuations.Shift
