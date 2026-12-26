/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.R413.Corner
public import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Shift
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.AssumptionA1
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm

/-!
# Reduction of the differentiability theorem to the exclusion of a corner

The coordinate swap `(z₁, z₂) ↦ (z₂, z₁)` is an automorphism of the grid. It permutes the edges,
so it preserves every i.i.d. law, and it transforms passage times accordingly. Hence if `μ` is the
shape norm of an i.i.d. law, so is `μ` composed with the swap (`isShapeNorm_swapNorm`).

The corner exclusion states that for every deterministic `b ∈ [-1, 1]` the two transverse
one-sided derivatives of the shape norm at `(1, b)` agree. We record it as the predicate
`NoCornerStatement` (a property of all i.i.d. atomless laws and their shape norms), and prove
here the reduction: `NoCornerStatement` implies the conclusion of
`differentiableAt_shapeNorm` (`differentiableAt_of_noCornerStatement`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R413

open AhlbergHoffman.Bridge AhlbergHoffman.Convex

/-! ### The coordinate swap on the grid -/

/-- The coordinate swap as an automorphism of the grid. -/
def swapIso : grid ≃g grid where
  toEquiv := Equiv.prodComm ℤ ℤ
  map_rel_iff' := by
    intro a b
    simp only [grid, SimpleGraph.fromRel_adj, Equiv.prodComm_apply]
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only [Prod.swap_prod_mk, Prod.mk_add_mk, Prod.mk.injEq, ne_eq]
    omega

theorem swapIso_apply (x : ℤ × ℤ) : swapIso x = x.swap := rfl

/-- The edge permutation induced by the coordinate swap. -/
def edgeSwap : Equiv.Perm Edge := swapIso.mapEdgeSet

/-- Passage times of the swapped configuration are passage times between swapped points. -/
theorem passageTime_comp_edgeSwap (ω : Config) (x y : ℤ × ℤ) :
    passageTime (ω ∘ edgeSwap) x y = passageTime ω x.swap y.swap :=
  iInf_dartWeightSum_map swapIso (ωG := ω ∘ edgeSwap) (ωH := ω) (fun _ => rfl) x y

theorem toPlane_swap (z : ℤ × ℤ) : toPlane z.swap = swapL (toPlane z) := by
  rw [eq_iff]
  simp [toPlane]

theorem norm_swapL (x : EuclideanSpace ℝ (Fin 2)) : ‖swapL x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [add_comm]

/-- A norm composed with the coordinate swap. -/
noncomputable def swapNorm (μ : PlaneNorm) : PlaneNorm :=
  ⟨swapSeminorm μ.val, swapSeminorm_definite μ.property⟩

/-- **Symmetry of the shape norm.** For an i.i.d. law, if `μ` is the shape norm then so is `μ`
composed with the coordinate swap. -/
theorem isShapeNorm_swapNorm {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hP : IsIIDWeights P F) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    IsShapeNorm P (swapNorm μ) := by
  have hmp := measurePreserving_compEquiv hP.1 hP.2 edgeSwap
  filter_upwards [hmp.quasiMeasurePreserving.ae hμ] with ω hω
  rw [coe_compEquiv] at hω
  have h := hω.comp (Prod.swap_injective.tendsto_cofinite)
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply]
  rw [passageTime_comp_edgeSwap, toPlane_swap, norm_swapL]
  simp [swapNorm]

/-! ### The corner statement and the reduction -/

/-- **The corner exclusion** (conclusion `c = 0`), for every i.i.d. law with atomless
marginal and every shape norm of it: the transverse one-sided derivatives at `(1, b)` agree for
every `b ∈ [-1, 1]`. -/
def NoCornerStatement : Prop :=
  ∀ (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0) [IsProbabilityMeasure F],
    IsIIDWeights P F → (∀ x : ℝ≥0, F {x} = 0) → ∀ μ : PlaneNorm, IsShapeNorm P μ →
      ∀ b : ℝ, |b| ≤ 1 → aLeft μ.val b = aRight μ.val b

/-- **Reduction to the corner exclusion.** The corner exclusion implies the conclusion of
`differentiableAt_shapeNorm`. -/
theorem differentiableAt_of_noCornerStatement (hcore : NoCornerStatement)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) (μ : PlaneNorm)
    (hμ : IsShapeNorm P μ) (x : Plane) (hx : x ≠ 0) : DifferentiableAt ℝ μ.val x := by
  obtain ⟨F, hF, hPF, hat, -⟩ := hP
  exact differentiableAt_of_aLeft_eq_aRight μ.property
    (fun b hb ↦ hcore P F hPF hat μ hμ b hb)
    (fun b hb ↦ hcore P F hPF hat (swapNorm μ) (isShapeNorm_swapNorm hPF hμ) b hb) hx

end AhlbergHoffman.R413
