/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import Mathlib.Algebra.Order.Floor.Semiring

/-! Covering the possible endpoints of the channel's original walk segments by d:amp cells. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory SimpleGraph
open scoped ENNReal

/-- The two bad events of d:amp for one cell, according to which endpoint belongs to it. -/
@[expose] def oldCellBad (μ : PtNorm 1) (t l a b v c C : ℝ) (final : Bool) : Set (Config 1) :=
  {ω | ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk x y),
    let z := if final then y else x
    a ≤ z.1 ∧ (z.1 : ℝ) ≤ a + l ∧
    b ≤ lineOffset t 0 z ∧ lineOffset t 0 z ≤ b + scaleW μ l t ∧
    reducedCost μ t (deriv (slopeCost μ) t) ω p <
      c * |lineOffset t 0 (y - x)| / scaleR μ l t +
      c * (max (-((y - x).1 : ℝ)) 0 / l) * scaleR μ l t -
      C * (v + max ((y - x).1 : ℝ) 0 / l) * scaleR μ l t}

/-- A declared channel window is good if every cell for each of its allowed time intervals
passes both orientations of d:amp. -/
noncomputable def oldCellBadUnion (μ : PtNorm 1) (t s H v c C : ℝ) (K N : ℕ) : Set (Config 1) :=
  ⋃ (j : Fin K) (m : Fin (K + 1)) (i : Fin N) (final : Bool),
    oldCellBad μ t ((m + 1 : ℝ) * s) (j * s)
      (-H + i * scaleW μ ((m + 1 : ℝ) * s) t) v c C final

/-- A union bound over the starts, durations, heights and orientations of the cells. -/
theorem oldCellBadUnion_measure_le (P : Measure (Config 1)) (μ : PtNorm 1)
    (t s H v c C : ℝ) (K N : ℕ) (B : ℝ≥0∞)
    (hb : ∀ l a b : ℝ, 1 ≤ l → ∀ final : Bool, P (oldCellBad μ t l a b v c C final) ≤ B)
    (hs : 1 ≤ s) :
    P (oldCellBadUnion μ t s H v c C K N) ≤ (K : ℝ≥0∞) * (K + 1) * N * 2 * B := by
  unfold oldCellBadUnion
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' (_ : Fin K), (K + 1 : ℝ≥0∞) * N * 2 * B := by
      apply tsum_le_tsum
      intro j
      refine (measure_iUnion_le _).trans ?_
      calc
        _ ≤ ∑' (_ : Fin (K + 1)), (N : ℝ≥0∞) * 2 * B := by
          apply tsum_le_tsum
          intro m
          refine (measure_iUnion_le _).trans ?_
          calc
            _ ≤ ∑' (_ : Fin N), (2 : ℝ≥0∞) * B := by
              apply tsum_le_tsum
              intro i
              refine (measure_iUnion_le _).trans ?_
              calc
                _ ≤ ∑' (_ : Bool), B := by
                  apply tsum_le_tsum
                  intro final
                  apply hb
                  exact one_le_mul_of_one_le_of_one_le
                    (le_add_of_nonneg_left (Nat.cast_nonneg _)) hs
                _ = _ := by simp
            _ = _ := by simp [mul_assoc]
        _ = _ := by simp [mul_assoc]
    _ = _ := by simp [mul_assoc]

private theorem old_cell_height {H W p : ℝ} {N : ℕ} (hW : 0 < W)
    (hp : |p| ≤ H) (hN : 2 * H < N * W) :
    ∃ i : Fin N, -H + i * W ≤ p ∧ p ≤ -H + i * W + W := by
  have ha := abs_le.mp hp
  let x := (p + H) / W
  have hx : 0 ≤ x := div_nonneg (by linarith only [ha.1]) hW.le
  have hxN : x < N := (div_lt_iff₀ hW).2 (by linarith only [ha.2, hN])
  have hi : ⌊x⌋₊ < N := by
    exact_mod_cast (Nat.floor_le hx).trans_lt hxN
  refine ⟨⟨⌊x⌋₊, hi⟩, ?_, ?_⟩
  · have h := (le_div_iff₀ hW).mp (Nat.floor_le hx)
    linarith only [h]
  · have h := (div_lt_iff₀ hW).mp (Nat.lt_floor_add_one x)
    rw [add_mul, one_mul] at h
    linarith only [h]

/-- Passing the cells bounds the cost of a walk when the span fits the time window and either
endpoint is in the covered transverse range. -/
theorem oldCellBadUnion_reducedCost_le (μ : PtNorm 1) (t s H v c C : ℝ) {K N : ℕ}
    (j : Fin K) (m : Fin (K + 1)) {ω : Config 1}
    (hω : ω ∉ oldCellBadUnion μ t s H v c C K N)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hs : 0 < s)
    (hQ : 0 < scaleR μ ((m + 1 : ℝ) * s) t)
    (hN : 2 * H < N * scaleW μ ((m + 1 : ℝ) * s) t)
    {x y : Vertex 1} (p : (latticeGraph 1).Walk x y)
    (hx : j * s ≤ x.1 ∧ (x.1 : ℝ) ≤ j * s + (m + 1 : ℝ) * s)
    (hy : j * s ≤ y.1 ∧ (y.1 : ℝ) ≤ j * s + (m + 1 : ℝ) * s)
    (hnear : |lineOffset t 0 x| ≤ H ∨ |lineOffset t 0 y| ≤ H) :
    c * |lineOffset t 0 (y - x)| / scaleR μ ((m + 1 : ℝ) * s) t -
        C * (v + 1) * scaleR μ ((m + 1 : ℝ) * s) t ≤
      reducedCost μ t (deriv (slopeCost μ) t) ω p := by
  let l := (m + 1 : ℝ) * s
  have hl : 0 < l := by dsimp [l]; positivity
  have hw : 0 < scaleW μ l t := by unfold scaleW; exact pow_pos hQ _
  have horient : ∃ final : Bool, let z := if final then y else x
      j * s ≤ z.1 ∧ (z.1 : ℝ) ≤ j * s + l ∧ |lineOffset t 0 z| ≤ H := by
    rcases hnear with h | h
    · exact ⟨false, hx.1, hx.2, h⟩
    · exact ⟨true, hy.1, hy.2, h⟩
  obtain ⟨final, ha, hb, hnear'⟩ := horient
  obtain ⟨i, hi⟩ := old_cell_height hw hnear' hN
  have hcell : ω ∉ oldCellBad μ t l (j * s) (-H + i * scaleW μ l t) v c C final := by
    intro he
    apply hω
    exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨final,
    he⟩⟩⟩⟩
  have h := not_lt.mp (fun h => hcell ⟨x, y, p, ha, hb, hi.1, hi.2, h⟩)
  have he : ((y - x).1 : ℝ) = y.1 - x.1 := by rw [Prod.fst_sub, Int.cast_sub]
  have hdt : max ((y - x).1 : ℝ) 0 / l ≤ 1 := by
    apply (div_le_one hl).2
    rw [he]
    exact max_le (by linarith only [hx.1, hy.2]) hl.le
  have herr : C * (v + max ((y - x).1 : ℝ) 0 / l) * scaleR μ l t ≤
      C * (v + 1) * scaleR μ l t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hdt _) hC) hQ.le
  have hbonus : 0 ≤ c * (max (-((y - x).1 : ℝ)) 0 / l) * scaleR μ l t :=
    mul_nonneg (mul_nonneg hc (div_nonneg (le_max_right _ _) hl.le)) hQ.le
  exact le_trans (by linarith only [herr, hbonus]) h

end FPPCurvature
