/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import LeanPool.LiYau.Lie.MassDerivative
public import LeanPool.LiYau.Form.Core

/-! # The horizontal Sobolev graph as a closed subspace of a finite L² sum -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal

/-- The product L² space of a function and its horizontal derivative components. -/
abbrev Ambient (μ : Measure X) (ι : Type*) :=
  PiLp 2 (fun _ : Option ι => Lp ℝ 2 μ)

/-- The function itself or one invariant directional derivative, indexed by an option. -/
def component (V : ι → GroupLieAlgebra I X) (f : X → ℝ) : Option ι → X → ℝ
  | none => f
  | some i => horizontal (V i) f

omit [LieGroup I ∞ X] [BorelSpace X] [MeasurableSpace X] [Fintype ι] in
theorem component_add (V : ι → GroupLieAlgebra I X) (c : CMDiff ∞ f) (d : CMDiff ∞ g)
    (j : Option ι) (x : X) :
    component V (f+g) j x = component V f j x + component V g j x := by
  cases j with
  | none => rfl
  | some i =>
    simp only [component,horizontal,mvfderiv_add ((c x).mdifferentiableAt (by simp))
      ((d x).mdifferentiableAt (by simp))]
    rfl

omit [LieGroup I ∞ X] [BorelSpace X] [MeasurableSpace X] [Fintype ι] in
theorem component_smul (V : ι → GroupLieAlgebra I X) (c : CMDiff ∞ f) (r : ℝ)
    (j : Option ι) (x : X) :
    component V (r • f) j x = r * component V f j x := by
  cases j with
  | none => rfl
  | some i =>
    change horizontal (V i) ((fun _ => r) * f) x = _
    rw [horizontal_mul _ contMDiff_const c]
    simp [horizontal,component,mvfderiv_const]

/-- The graph of invariant derivatives of compactly supported smooth functions. -/
def core (μ : Measure X) (V : ι → GroupLieAlgebra I X) : Submodule ℝ (Ambient μ ι) where
  carrier := {a | ∃ f : X → ℝ, CMDiff ∞ f ∧ HasCompactSupport f ∧
    ∀ j, ⇑(a j) =ᵐ[μ] component V f j}
  zero_mem' := by
    refine ⟨0,contMDiff_const,HasCompactSupport.zero,?_⟩
    intro j
    apply (Lp.coeFn_zero ℝ 2 μ).trans
    filter_upwards with x
    cases j <;> simp [component,horizontal,mvfderiv_zero]
  add_mem' := by
    rintro a b ⟨u,c,k,e⟩ ⟨v,d,l,q⟩
    refine ⟨u+v,c.add d,k.add l,fun j => ?_⟩
    change ⇑(a j + b j) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_add (a j) (b j),e j,q j] with x hx hy hz
    rw [hx,Pi.add_apply,hy,hz,component_add V c d]
  smul_mem' := by
    rintro r a ⟨u,c,k,e⟩
    refine ⟨r • u,contMDiff_const.mul c,k.smul_left,fun j => ?_⟩
    change ⇑(r • a j) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_smul r (a j),e j] with x hx hy
    rw [hx,Pi.smul_apply,smul_eq_mul,hy,component_smul V c]

/-- The closure of the smooth horizontal derivative graph. -/
abbrev graph (μ : Measure X) (V : ι → GroupLieAlgebra I X) :=
  (core μ V).topologicalClosure

/-- The normed space of function and horizontal derivative tuples in the closed graph. -/
abbrev Space (μ : Measure X) (V : ι → GroupLieAlgebra I X) := ↥(graph μ V)

instance (μ : Measure X) (V : ι → GroupLieAlgebra I X) : CompleteSpace (Space μ V) :=
  (core μ V).isClosed_topologicalClosure.completeSpace_coe

/-- Project a graph element onto its function or one horizontal derivative component. -/
def read (μ : Measure X) (V : ι → GroupLieAlgebra I X) (j : Option ι) :
    Space μ V →L[ℝ] Lp ℝ 2 μ :=
  (PiLp.proj 2 (fun _ : Option ι => Lp ℝ 2 μ) j).comp (graph μ V).subtypeL

end Horizontal
end
end LiYau
