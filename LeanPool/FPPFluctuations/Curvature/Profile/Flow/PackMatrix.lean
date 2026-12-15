/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Flow.WalkMatrix
import LeanPool.FPPFluctuations.Curvature.Profile.Flow.Rounding
import Mathlib.Tactic.Ring

/-! Conversion of a fractional packing into a doubly stochastic assignment. -/

public section

open Finset Matrix SimpleGraph
open scoped BigOperators

namespace FPPCurvature

section

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {G : SimpleGraph α} {x y : α}

/-- Close a path by sending its last vertex to a distinguished vertex and that vertex to its
first vertex. The resulting row and column loads count the vertices used by the path once. -/
private def flowClosed (i : β) (p : G.Walk x y) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  flowArc (Sum.inr i) (Sum.inl x) + flowWalkMatrix Sum.inl p +
    flowArc (Sum.inl y) (Sum.inr i)

private def flowClosedLoad (i : β) (p : G.Walk x y) : α ⊕ β → ℝ
  | .inl v => if v ∈ p.support then 1 else 0
  | .inr j => if i = j then 1 else 0

private theorem flowClosed_row (i : β) (p : G.Walk x y) (hp : p.IsPath) (v : α ⊕ β) :
    ∑ j, flowClosed i p v j = flowClosedLoad i p v := by
  cases v with
  | inl v =>
    simpa [flowClosed, flowClosedLoad, sum_add_distrib] using
      flowWalkMatrix_row (α := α ⊕ β) Sum.inl Sum.inl_injective p hp v
  | inr v =>
    simp [flowClosed, flowClosedLoad, sum_add_distrib,
      flowWalkMatrix_row_zero Sum.inl p (Sum.inr v) (by simp)]

private theorem flowClosed_col (i : β) (p : G.Walk x y) (hp : p.IsPath) (v : α ⊕ β) :
    ∑ j, flowClosed i p j v = flowClosedLoad i p v := by
  cases v with
  | inl v =>
    simpa [flowClosed, flowClosedLoad, sum_add_distrib, add_comm] using
      flowWalkMatrix_col (α := α ⊕ β) Sum.inl Sum.inl_injective p hp v
  | inr v =>
    simp [flowClosed, flowClosedLoad, sum_add_distrib,
      flowWalkMatrix_col_zero Sum.inl p (Sum.inr v) (by simp)]

omit [Fintype α] [Fintype β] in
private theorem flowClosed_nonneg (i : β) (p : G.Walk x y) (u v : α ⊕ β) :
    0 ≤ flowClosed i p u v :=
  add_nonneg (add_nonneg (flowArc_nonneg _ _ _ _) (flowWalkMatrix_nonneg _ _ _ _))
    (flowArc_nonneg _ _ _ _)

omit [Fintype α] [Fintype β] in
private theorem flowClosed_zero (i : β) (p : G.Walk x y) (R : α ⊕ β → α ⊕ β → Prop)
    (hx : R (Sum.inr i) (Sum.inl x)) (hy : R (Sum.inl y) (Sum.inr i))
    (hd : ∀ d ∈ p.darts, R (Sum.inl d.fst) (Sum.inl d.snd))
    {u v : α ⊕ β} (huv : ¬ R u v) : flowClosed i p u v = 0 := by
  simp only [flowClosed, Matrix.add_apply, flowArc_zero_of_not_allowed R hx huv,
    flowArc_zero_of_not_allowed R hy huv, flowWalkMatrix_zero_of_not_allowed _ _ R hd huv,
    zero_add]

private theorem flowClosed_cost (i : β) (p : G.Walk x y) (c : α ⊕ β → α ⊕ β → ℝ) :
    ∑ u, ∑ v, flowClosed i p u v * c u v =
      (c (Sum.inr i) (Sum.inl x) +
        (p.darts.map (fun d => c (Sum.inl d.fst) (Sum.inl d.snd))).sum) +
          c (Sum.inl y) (Sum.inr i) := by
  simp only [flowClosed, Matrix.add_apply, add_mul, sum_add_distrib,
    flowArc_cost, flowWalkMatrix_cost]

end

/-- Assign an equal share of each packed path to every distinguished vertex. Ordinary vertices
have unit capacity, and each distinguished vertex has total load exactly one. -/
theorem flow_exists_perm_of_walk_packing
    {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] (G : SimpleGraph α)
    (k : ℕ) (H : ℝ) (x y : γ → α) (p : ∀ U, G.Walk (x U) (y U))
    (hp : ∀ U, (p U).IsPath) (w : γ → ℝ) (hw : ∀ U, 0 ≤ w U)
    (hsum : ∑ U, w U = 1)
    (hcap : ∀ v, (k : ℝ) * ∑ U, (if v ∈ (p U).support then w U else 0) ≤ 1)
    (R : α ⊕ Fin k → α ⊕ Fin k → Prop) (c : α ⊕ Fin k → α ⊕ Fin k → ℝ)
    (hdiag : ∀ v, c v v = 0) (hslack : ∀ v : α, R (Sum.inl v) (Sum.inl v))
    (hx : ∀ i U, R (Sum.inr i) (Sum.inl (x U)))
    (hy : ∀ i U, R (Sum.inl (y U)) (Sum.inr i))
    (hd : ∀ U d, d ∈ (p U).darts → R (Sum.inl d.fst) (Sum.inl d.snd))
    (hc : ∀ i U, c (Sum.inr i) (Sum.inl (x U)) +
        ((p U).darts.map (fun d => c (Sum.inl d.fst) (Sum.inl d.snd))).sum +
        c (Sum.inl (y U)) (Sum.inr i) ≤ H) :
    ∃ σ : Equiv.Perm (α ⊕ Fin k), (∀ i, R i (σ i)) ∧ ∑ i, c i (σ i) ≤ k * H := by
  classical
  let M : Matrix (α ⊕ Fin k) (α ⊕ Fin k) ℝ :=
    fun u v => ∑ i, ∑ U, w U * flowClosed i (p U) u v
  have hrow (u : α ⊕ Fin k) : ∑ v, M u v = ∑ i, ∑ U, w U * flowClosedLoad i (p U) u := by
    change (∑ v, ∑ i, ∑ U, _) = _
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [← mul_sum, flowClosed_row _ _ (hp _)]
  have hcol (u : α ⊕ Fin k) : ∑ v, M v u = ∑ i, ∑ U, w U * flowClosedLoad i (p U) u := by
    change (∑ v, ∑ i, ∑ U, _) = _
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [← mul_sum, flowClosed_col _ _ (hp _)]
  have hleft (v : α) : ∑ j, M (Sum.inl v) j =
      (k : ℝ) * ∑ U, (if v ∈ (p U).support then w U else 0) := by
    rw [hrow]
    simp [flowClosedLoad, mul_ite, nsmul_eq_mul]
  have hright (v : Fin k) : ∑ j, M (Sum.inr v) j = 1 := by
    rw [hrow]
    simp [flowClosedLoad, mul_ite, sum_ite_irrel, hsum]
  obtain ⟨σ, hσ, hcost⟩ :=
    flow_exists_perm_of_circulation M c R
      (fun u v => sum_nonneg fun i _ => sum_nonneg fun U _ =>
        mul_nonneg (hw U) (flowClosed_nonneg i (p U) u v))
      (fun v => (hrow v).trans (hcol v).symm)
      (fun v => Sum.rec (fun a => (hleft a).trans_le (hcap a)) (fun b => (hright b).le) v)
      hdiag
      (fun u v hv => by
        by_contra hn
        simp [M, flowClosed_zero _ _ R (hx _ _) (hy _ _) (hd _) hn] at hv)
      (fun v hv => by
        cases v with
        | inl a => exact hslack a
        | inr b => simp [hright] at hv)
  refine ⟨σ, hσ, hcost.trans ?_⟩
  have hswap :
      (∑ u, ∑ v, M u v * c u v) =
        ∑ i, ∑ U, w U * (∑ u, ∑ v, flowClosed i (p U) u v * c u v) := by
    simp only [M, sum_mul]
    calc
      (∑ u, ∑ v, ∑ i, ∑ U, w U * flowClosed i (p U) u v * c u v) =
          ∑ u, ∑ i, ∑ v, ∑ U, w U * flowClosed i (p U) u v * c u v :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ i, ∑ u, ∑ v, ∑ U, w U * flowClosed i (p U) u v * c u v := sum_comm
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        simp only [mul_assoc, mul_sum]
        calc
          (∑ u, ∑ v, ∑ U, w U * (flowClosed i (p U) u v * c u v)) =
              ∑ u, ∑ U, ∑ v, w U * (flowClosed i (p U) u v * c u v) :=
            sum_congr rfl fun _ _ => sum_comm
          _ = _ := sum_comm
  rw [hswap]
  calc
    _ ≤ ∑ _i : Fin k, ∑ U, w U * H :=
      sum_le_sum fun i _ => sum_le_sum fun U _ => by
        rw [flowClosed_cost]
        exact mul_le_mul_of_nonneg_left (hc i U) (hw U)
    _ = _ := by simp [← sum_mul, hsum, nsmul_eq_mul]

end FPPCurvature
