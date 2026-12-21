/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Transfer

/-! # Corollary bounded-time-change from the original form and its Li–Yau estimate -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (d : H.EnergyDominant)
open FormData.IsDirichlet

variable (i : H.Intrinsic d)
variable [CompleteSpace X] [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} (K : H.Kernel p)
  {q : ℝ → X → X → ℝ}


open FormData.IsDirichlet.Kernel
variable {R A δ : ℝ}
include K

/-- Finite-scale conclusion. Both output constants depend only on the ratio and the two
original constants. The final equivalence concerns this same constructed kernel. -/
theorem bounded_time_change (hA : 0 < A) (hδ : 0 < δ) (hr : 0 < R)
    (L : H.HasLY d p A (A / R ^ 2) δ) :
    let B := speedA (w.b/w.a) A δ
    let Δ := speedDelta (w.b/w.a) A δ
    0 < B ∧ 1 ≤ Δ ∧ ∃ q, w.TargetKernel H d i q ∧
      w.TargetLY H d i q B (B/(w.a*R)^2) Δ ∧
      ((∃ a b, 0 < a ∧ 1 ≤ b ∧ H.HasLY d p a 0 b) ↔
        ∃ a b, 0 < a ∧ 1 ≤ b ∧ w.TargetLY H d i q a 0 b) := by
  have n : 0 ≤ A/R^2 := by positivity
  have j : w.TargetKernel H d i (w.kernel H d i K n hδ L) :=
    w.analytic H d i K hA n hδ L
  exact ⟨output_pos (speed_one (w.b/w.a) A δ),output_ge (speed_one (w.b/w.a) A δ),
    _,j,w.transfer H d i K j hA hδ hr L,w.scale_invariant_iff H d i K j⟩

/-- The infinite-scale case with no weighted analytic hypotheses. -/
theorem bounded_time_change_global (hA : 0 < A) (hδ : 0 < δ) (L : H.HasLY d p A 0 δ) :
    let B := speedA (w.b/w.a) A δ
    let Δ := speedDelta (w.b/w.a) A δ
    0 < B ∧ 1 ≤ Δ ∧ ∃ q, w.TargetKernel H d i q ∧ w.TargetLY H d i q B 0 Δ := by
  have j : w.TargetKernel H d i (w.kernel H d i K le_rfl hδ L) :=
    w.analytic H d i K hA le_rfl hδ L
  exact ⟨output_pos (speed_one (w.b/w.a) A δ),output_ge (speed_one (w.b/w.a) A δ),
    _,j,w.transfer_global H d i K j hA hδ L⟩

end Weight
end
end LiYau
