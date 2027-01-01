/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic
public import LeanPool.LiYau.Form.Core

/-! # The horizontal Sobolev graph as a closed subspace of a finite L² sum -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X]
namespace TangentGraph

variable {f g : X → ℝ}

/-! The graph construction uses the values of each field. Smoothness of a field is needed
to construct graph elements from compactly supported functions in downstream modules. -/

/-- Select the function itself or one of its horizontal derivatives. -/
def component (V : ι → (x : X) → TangentSpace I x) (f : X → ℝ) : Option ι → X → ℝ
  | none => f
  | some i => fun x => mvfderiv I f x (V i x)

theorem component_add (V : ι → (x : X) → TangentSpace I x) (c : CMDiff ∞ f) (d : CMDiff ∞ g)
    (j : Option ι) (x : X) :
    component V (f+g) j x = component V f j x + component V g j x := by
  cases j with
  | none => rfl
  | some i =>
    simp only [component,mvfderiv_add ((c x).mdifferentiableAt (by simp))
      ((d x).mdifferentiableAt (by simp))]
    rfl

theorem component_smul (V : ι → (x : X) → TangentSpace I x) (c : CMDiff ∞ f) (r : ℝ)
    (j : Option ι) (x : X) :
    component V (r • f) j x = r * component V f j x := by
  cases j with
  | none => rfl
  | some i =>
    have hconst : CMDiff ∞ (fun _ : X => r) := contMDiff_const
    change mvfderiv I ((fun _ => r) * f) x (V i x) = _
    rw [mvfderiv_mul ((hconst x).mdifferentiableAt (by simp))
      ((c x).mdifferentiableAt (by simp))]
    simp [component,mvfderiv_const]

variable [MeasurableSpace X] [Fintype ι]

/-- The L² product space for a function and its derivative components. -/
abbrev Ambient (μ : Measure X) (ι : Type*) :=
  PiLp 2 (fun _ : Option ι => Lp ℝ 2 μ)

/-- The derivative graph of smooth compactly supported functions. -/
def core (μ : Measure X) (V : ι → (x : X) → TangentSpace I x) : Submodule ℝ (Ambient μ ι) where
  carrier := {a | ∃ f : X → ℝ, CMDiff ∞ f ∧ HasCompactSupport f ∧
    ∀ j, ⇑(a j) =ᵐ[μ] component V f j}
  zero_mem' := by
    refine ⟨0,contMDiff_const,HasCompactSupport.zero,?_⟩
    intro j
    apply (Lp.coeFn_zero ℝ 2 μ).trans
    filter_upwards with x
    cases j <;> simp [component,mvfderiv_zero]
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

/-- The closure of the graph of derivatives of the smooth core. -/
abbrev graph (μ : Measure X) (V : ι → (x : X) → TangentSpace I x) :=
  (core μ V).topologicalClosure

/-- The continuous extension of the horizontal derivative graph as a normed space. -/
abbrev Space (μ : Measure X) (V : ι → (x : X) → TangentSpace I x) := ↥(graph μ V)

instance (μ : Measure X) (V : ι → (x : X) → TangentSpace I x) : CompleteSpace (Space μ V) :=
  (core μ V).isClosed_topologicalClosure.completeSpace_coe

/-- Project to the function or an indicated derivative component of a graph element. -/
def read (μ : Measure X) (V : ι → (x : X) → TangentSpace I x) (j : Option ι) :
    Space μ V →L[ℝ] Lp ℝ 2 μ :=
  (PiLp.proj 2 (fun _ : Option ι => Lp ℝ 2 μ) j).comp (graph μ V).subtypeL

end TangentGraph

namespace VectorForm
variable [IsManifold I ∞ X]
/-- A smooth tangent vector field on the manifold. -/
abbrev Field (I : ModelWithCorners ℝ E H) (X : Type*) [MetricSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] :=
  {v : (x : X) → TangentSpace I x //
    ContMDiff I I.tangent ∞ (fun x : X => (v x : TangentBundle I X))}

variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}

/-- The directional derivative along a field at a point. -/
def horizontal (v : Field I X) (f : X → ℝ) (x : X) : ℝ :=
  mvfderiv I f x (v.val x)

/-- The sum of pairwise products of derivatives in the horizontal fields. -/
def horizontalPair (V : ι → Field I X) (f g : X → ℝ) (x : X) : ℝ :=
  ∑ i, horizontal (V i) f x * horizontal (V i) g x

/-- The Euclidean norm of the horizontal derivative vector. -/
def horizontalNorm (V : ι → Field I X) (f : X → ℝ) (x : X) : ℝ :=
  √(horizontalPair V f f x)

theorem horizontal_mul (v : Field I X) (a : CMDiff ∞ f) (b : CMDiff ∞ g) (x : X) :
    horizontal v (f*g) x = f x * horizontal v g x + g x * horizontal v f x := by
  unfold horizontal
  rw [mvfderiv_mul ((a x).mdifferentiableAt (by simp)) ((b x).mdifferentiableAt (by simp))]
  rfl

theorem horizontal_continuous (v : Field I X) (a : CMDiff ∞ f) :
    Continuous (horizontal v f) := by
  exact (a.mvfderiv v.property (by simp)).continuous

theorem horizontalPair_continuous (V : ι → Field I X)
    (a : CMDiff ∞ f) (b : CMDiff ∞ g) : Continuous (horizontalPair V f g) :=
  continuous_finsetSum _ fun i _ =>
    (horizontal_continuous (V i) a).mul (horizontal_continuous (V i) b)

theorem horizontalNorm_continuous (V : ι → Field I X) (a : CMDiff ∞ f) :
    Continuous (horizontalNorm V f) := (horizontalPair_continuous V a a).sqrt

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem horizontal_congr (v : Field I X) (e : f =ᶠ[𝓝 x] g) :
    horizontal v f x = horizontal v g x := by
  unfold horizontal mvfderiv
  rw [e.mfderiv_eq]
  rfl

omit [MeasurableSpace X] [BorelSpace X] in
theorem off (v : Field I X) (j : x ∉ tsupport f) : horizontal v f x = 0 := by
  rw [horizontal_congr v (notMem_tsupport_iff_eventuallyEq.mp j)]
  simp [horizontal,mvfderiv_zero]

/-- The product L² space of a function and its derivative components. -/
abbrev Ambient (μ : Measure X) (ι : Type*) := TangentGraph.Ambient μ ι

/-- Select the function itself or one of its directional derivatives. -/
def component (V : ι → Field I X) (f : X → ℝ) : Option ι → X → ℝ :=
  TangentGraph.component (fun i => (V i).val) f

omit [BorelSpace X] [MeasurableSpace X] [Fintype ι] in
theorem component_add (V : ι → Field I X) (c : CMDiff ∞ f) (d : CMDiff ∞ g)
    (j : Option ι) (x : X) :
    component V (f+g) j x = component V f j x + component V g j x :=
  TangentGraph.component_add (fun i => (V i).val) c d j x

omit [BorelSpace X] [MeasurableSpace X] [Fintype ι] in
theorem component_smul (V : ι → Field I X) (c : CMDiff ∞ f) (r : ℝ)
    (j : Option ι) (x : X) :
    component V (r • f) j x = r * component V f j x :=
  TangentGraph.component_smul (fun i => (V i).val) c r j x

/-- The derivative graph of compactly supported smooth functions. -/
def core (μ : Measure X) (V : ι → Field I X) : Submodule ℝ (Ambient μ ι) :=
  TangentGraph.core μ (fun i => (V i).val)

/-- The closure of the smooth derivative graph. -/
abbrev graph (μ : Measure X) (V : ι → Field I X) :=
  TangentGraph.graph μ (fun i => (V i).val)

/-- The normed space of function and derivative tuples in the closed graph. -/
abbrev Space (μ : Measure X) (V : ι → Field I X) :=
  TangentGraph.Space μ (fun i => (V i).val)

instance (μ : Measure X) (V : ι → Field I X) : CompleteSpace (Space μ V) :=
  inferInstanceAs (CompleteSpace (TangentGraph.Space μ (fun i => (V i).val)))

/-- Project a graph element onto the function itself or a derivative component. -/
def read (μ : Measure X) (V : ι → Field I X) (j : Option ι) :
    Space μ V →L[ℝ] Lp ℝ 2 μ :=
  TangentGraph.read μ (fun i => (V i).val) j

end VectorForm
end
end LiYau
