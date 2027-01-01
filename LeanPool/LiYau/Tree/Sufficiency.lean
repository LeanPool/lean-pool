/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Poincare
public import LeanPool.LiYau.Tree.ChengYau

/-! # Li–Yau on intrinsic spaces with radial resistance and linear growth -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)

variable [μ.IsOpenPosMeasure]
variable [ProperSpace X] {R K : ℝ} (L : LinearGrowth μ R K)
variable {h d} (P : Radial h d)
variable [GeodesicSpace X] (m : h.Intrinsic d)
open FormData.IsDirichlet.Kernel


/-- The common constant for the local tree estimates. -/
def treeCost (K : ℝ) := max (max 1 (2*K)) (max (4*K) (4*logCost K))

theorem tree_one (K : ℝ) : 1 ≤ treeCost K :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- The inverse-time coefficient obtained from the tree estimates. -/
def treeA (K : ℝ) := outputA (tree_one K)
/-- The time-derivative coefficient obtained from the tree estimates. -/
def treeDelta (K : ℝ) := outputDelta (tree_one K)

include L m in
theorem Radial.condition (a : μ = μH[1]) (b : 0 ≤ K) :
    speedCondition h d m (P.resistance.kernel h) R (treeCost K) := by
  refine ⟨(volume_doubling a L).mono (le_max_left _ _),?_,?_⟩
  · intro o t ht i U _ j f l _ _
    have c : 4*K ≤ treeCost K := (le_max_left _ _).trans (le_max_right _ _)
    exact (P.poincare L b o t ht i f (FormData.LocalDomain.mono l j)).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right c
        (sq_nonneg _))) zero_le)
  intro o t ht i f l n
  have c : 4*logCost K ≤ treeCost K := (le_max_right _ _).trans (le_max_right _ _)
  exact (P.cheng_yau m L b o t ht i f l n).2.mono fun _ e =>
    e.trans (div_le_div_of_nonneg_right c ht.le)

include L m in
theorem Radial.li_yau (a : μ = μH[1]) (b : 0 ≤ K) (hr : 0 < R) :
    h.HasLY d (P.resistance.rows h).kernel (treeA K) (treeA K/R^2) (treeDelta K) :=
  (P.resistance.kernel h).LY_of_speed h d m hr (tree_one K) (P.condition L m a b)

include m in
theorem Radial.global (a : μ = μH[1]) (b : 0 ≤ K)
    (l : ∀ x : X, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (K*r)) :
    h.HasLY d (P.resistance.rows h).kernel (treeA K) 0 (treeDelta K) :=
  ((P.resistance.kernel h).LY_all_scales h d m (output_pos (tree_one K))).mp
    fun _ hr => P.li_yau (fun x r e _ => l x r e) m a b hr

end Tree
end
end LiYau
