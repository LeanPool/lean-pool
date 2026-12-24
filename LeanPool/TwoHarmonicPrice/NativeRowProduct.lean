/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeContinuousRows

/-! Crossed bracket of the stochastic integral with a given martingale.
Two independent deterministic horizons can truncate the two sides. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped NNReal ENNReal MeasureTheory Topology InnerProductSpace

namespace C201.AppendixB.Path
namespace Bridge

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ℝ≥0 mΩ}

variable [Fintype ι]

/-- Takes the pointwise dot product of two vector-valued processes. -/
def pairField (H b : Field Ω ι) : Proc Ω := fun t ω => ∑ i, H t ω i * b t ω i

theorem pairField_path {H b : Field Ω ι} (hh : ∀ ω i, Continuous (fun t => H t ω i))
    (hb : ∀ ω i, Continuous (fun t => b t ω i)) (ω : Ω) :
    Continuous (fun t => pairField H b t ω) :=
  continuous_finsetSum _ fun i _ => (hh ω i).mul (hb ω i)

theorem pairField_bound {H b : Field Ω ι} {C K : ℝ} (hc : 0 ≤ C) (hh : ∀ t ω i, ‖H t ω i‖ ≤ C)
    (hb : ∀ t ω i, ‖b t ω i‖ ≤ K) (t : ℝ≥0) (ω : Ω) :
    ‖pairField H b t ω‖ ≤ (Fintype.card ι : ℝ) * (C * K) := by
  unfold pairField
  refine
    (norm_sum_le _ _).trans
      (le_trans (b := ∑ _ : ι, C * K) (sum_le_sum (fun i _ => ?_)) (by simp))
  rw [norm_mul]
  exact mul_le_mul (hh _ _ _) (hb _ _ _) (norm_nonneg _) hc

/-- Integrates each field coordinate in time and stops it at the cutoff. -/
def columns (b : Field Ω ι) (R : ℝ≥0) (i : ι) : Proc Ω :=
  cut R (area (fun t ω => b t ω i))

theorem grid_columns (H b : Field Ω ι) (R T r : ℝ≥0) (n : ℕ) (ω : Ω) :
    grid T H (columns b R) n r ω =
      ∑ i, leftArea T (min r R) (fun t ω => H t ω i) (fun t ω => b t ω i) n ω := by
  unfold grid nativeMartingaleTruncatedGrid
  dsimp only
  rw [sum_comm]
  simp only [leftArea, nativeMartingaleTruncatedCell, columns, cut, part,
    min_right_comm r _ R]

theorem Row.product {X : ι → Proc Ω} {a : Cov Ω ι} {H b : Field Ω ι} {Y I : Proc Ω}
    {T R : ℝ≥0} (u : Row F P T H X I) (x : VectorMG F P X a) (h : Regular F H)
    (y : Martingale Y F P) (y2 : ∀ t, MemLp (Y t) 2 P)
    (bc : ∀ ω i, Continuous (fun t => b t ω i)) {K : ℝ} (hk : 0 ≤ K)
    (bb : ∀ t ω i, ‖b t ω i‖ ≤ K) (q : ∀ i, Cross F P (X i) Y (columns b R i)) :
    Cross F P I Y (cut (min R T) (area (pairField H b))) := by
  obtain ⟨C, hc, hh⟩ := h.bound
  have gm (n : ℕ) : Martingale (grid T H X n) F P :=
    native_martingale_truncated_grid_martingale x.mg H h.ad C hh T (n + 1)
  refine
    cross_closed gm u.mg y y2 u.gs u.sq u.approx
      (fun n => cross_grid x.mg y x.sq y2 q T H h.ad hh (n + 1)) ?_ ?_
  · intro r ω
    simp only [grid_columns, cut, area, pairField, ← min_assoc]
    have hi (i : ι) :
      IntervalIntegrable (fun t : ℝ => H t.toNNReal ω i * b t.toNNReal ω i) volume 0
        (min (min r R) T : ℝ≥0) :=
      (((h.cont ω i).mul (bc ω i)).comp continuous_real_toNNReal).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    exact
      tendsto_finsetSum _ fun i _ =>
        leftArea_tendsto T (min r R) (fun t ω => H t ω i) (fun t ω => b t ω i) ω (h.cont ω i)
          (bc ω i) hk (fun t => bb t ω i)
  · intro r
    refine ⟨∑ _ : ι, C * K * (min (min r R) T : ℝ≥0), fun n ω => ?_⟩
    change ‖grid T H (columns b R) n r ω‖ ≤ _
    rw [grid_columns]
    exact
      (norm_sum_le _ _).trans
        (sum_le_sum fun i _ =>
          leftArea_bound T (min r R) (fun t ω => H t ω i) (fun t ω => b t ω i) n ω (bc ω i) hc
            (fun t => hh t ω i) (fun t => bb t ω i))

end Bridge
end C201.AppendixB.Path
