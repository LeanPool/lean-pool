/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite grid union bound for extending reduced-cost lower bounds from unit cells. -/

public section

open MeasureTheory CurvatureVariance FPPLattice Set
open scoped ENNReal BigOperators

namespace FPPCurvature

private theorem profileMany_cell_index {a w L x : ℝ} (hw : 0 < w)
    (hx : a ≤ x) (hx' : x ≤ a + L * w) :
    ∃ i : Fin (⌊L⌋₊ + 1), a + (i.val : ℝ) * w ≤ x ∧ x ≤ a + (i.val : ℝ) * w + w := by
  let r := (x - a) / w
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hx) hw.le
  have hrL : r ≤ L := (div_le_iff₀ hw).mpr (by linarith)
  refine ⟨⟨⌊r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hrL)⟩, ?_, ?_⟩
  · have h := (le_div_iff₀ hw).mp (Nat.floor_le hr)
    linarith
  · have h := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one r)
    linarith

/-- A union bound over starting cells, with a forward penalty bounded using the displacement. -/
theorem profileMany_start_grid (P : Measure (Config 1)) (μ : PtNorm 1)
    {t m a b L B v c C : ℝ} (hm : 0 < m) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hc : 0 < c) (hC : 0 < C)
    (hcell : ∀ a' b' : ℝ,
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          a' ≤ x.1 ∧ (x.1 : ℝ) ≤ a' + m ∧ b' ≤ lineOffset t 0 x ∧
          lineOffset t 0 x ≤ b' + scaleW μ m t ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * |lineOffset t 0 (y - x)| / scaleR μ m t +
            c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
            C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v)))) :
    ∃ E : Set (Config 1),
      P E ≤ ENNReal.ofReal ((L + 1) * (B + 1) * C * Real.exp (-(c * v))) ∧
      ∀ ω ∉ E, ∀ {x y : Vertex 1} (π : (latticeGraph 1).Walk x y),
        a ≤ x.1 → (x.1 : ℝ) ≤ a + L * m →
        b ≤ lineOffset t 0 x → lineOffset t 0 x ≤ b + B * scaleW μ m t →
        ∀ d : ℝ, 0 ≤ d → (y.1 : ℝ) - x.1 ≤ d * m →
        c * |lineOffset t 0 (y - x)| / scaleR μ m t - C * (v + d) * scaleR μ m t ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω π := by
  let I := Fin (⌊L⌋₊ + 1) × Fin (⌊B⌋₊ + 1)
  let A (i : I) := a + (i.1.val : ℝ) * m
  let H (i : I) := b + (i.2.val : ℝ) * scaleW μ m t
  let E (i : I) : Set (Config 1) :=
    {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
      A i ≤ x.1 ∧ (x.1 : ℝ) ≤ A i + m ∧ H i ≤ lineOffset t 0 x ∧
      lineOffset t 0 x ≤ H i + scaleW μ m t ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω π <
        c * |lineOffset t 0 (y - x)| / scaleR μ m t +
        c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t -
        C * (v + max ((y - x).1 : ℝ) 0 / m) * scaleR μ m t}
  refine ⟨⋃ i, E i, ?_, ?_⟩
  · refine (measure_iUnion_fintype_le P E).trans ((Finset.sum_le_sum fun i _ =>
      hcell (A i) (H i)).trans ?_)
    have hcard : (Fintype.card I : ℝ) ≤ (L + 1) * (B + 1) := by
      simp only [I, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul (add_le_add_left (Nat.floor_le hL) 1)
        (add_le_add_left (Nat.floor_le hB) 1) (by positivity) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ((L + 1) * (B + 1)) * (C * Real.exp (-(c * v))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  · intro ω hω x y π hx hx' hz hz' d hd hdx
    obtain ⟨i, hi, hi'⟩ := profileMany_cell_index hm hx hx'
    obtain ⟨j, hj, hj'⟩ := profileMany_cell_index (scaleW_pos μ hm t) hz hz'
    have hq := (FPPLattice.Provider.scaleR_spec μ hm t).1
    have hforward : max ((y - x).1 : ℝ) 0 / m ≤ d := by
      rw [div_le_iff₀ hm, max_le_iff, Prod.fst_sub, Int.cast_sub]
      exact ⟨hdx, mul_nonneg hd hm.le⟩
    have hpen := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_left hforward v) hC.le) hq.le
    have hback : 0 ≤ c * (max (-((y - x).1 : ℝ)) 0 / m) * scaleR μ m t :=
      mul_nonneg (mul_nonneg hc.le (div_nonneg (le_max_right _ _) hm.le)) hq.le
    by_contra! hbad
    apply hω
    exact mem_iUnion.mpr ⟨(i, j), x, y, π, hi, hi', hj, hj', hbad.trans_le (by linarith)⟩

end FPPCurvature
