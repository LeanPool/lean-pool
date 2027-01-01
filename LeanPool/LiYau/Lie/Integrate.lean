/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.LocalLaw

/-! # Integrating a Lie algebra endomorphism on a simply connected group -/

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
namespace Horizontal
variable {y z : X} {r s t : ℝ} {γ : ℝ → X} {a : ι → ℝ}


variable [I.Boundaryless]
variable [FiniteDimensional ℝ E]

local notation "T" => tangentSpaceCastModel I (1:X)
local notation "𝔤" => GroupLieAlgebra I X
local notation "Op" => E →L[ℝ] E
local notation "κ" => Fin (Module.finrank ℝ E)
namespace Integration
open Weighted Large
omit [Fintype ι]

variable {S A B : E →L[ℝ] E} {P Q F G : E → X} {u : E}
local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : LieGroup I (minSmoothness ℝ 3) X := LieGroup.of_le (n:=∞) (by simp)

variable {m n : X → X}

local notation "φ" => extChartAt I (1:X)
variable [IsTopologicalGroup X]


omit [I.Boundaryless] [FiniteDimensional ℝ E] [IsTopologicalGroup X] in
theorem smooth_hom {g : X →* X} (c : ContMDiffAt I I ∞ g 1) : ContMDiff I I ∞ g := by
  intro x
  have t : ContMDiffAt I I ∞ g (x⁻¹*x) := by rwa [inv_mul_cancel]
  have e : ⇑g = fun y => g x * g (x⁻¹*y) := by ext; simp
  rw [e]
  exact contMDiffAt_const.mul (t.comp x (contMDiffAt_const.mul contMDiffAt_id))

omit [I.Boundaryless] [FiniteDimensional ℝ E] [IsTopologicalGroup X] [LieGroup I ∞ X] in
theorem Realizes.congr (h : Realizes I S m) (e : n =ᶠ[𝓝 1] m) : Realizes I S n := by
  refine ⟨e.eq_of_nhds.trans h.one,h.smooth.congr_of_eventuallyEq e,?_⟩
  filter_upwards [h.law,eventually_eventually_nhds.mpr e] with x a i
  intro P z A k b
  subst x
  have j := a _ _ _ rfl b
  have l : n ∘ P =ᶠ[𝓝 z] m ∘ P := b.1.continuousAt.eventually i
  refine ⟨j.1.congr_of_eventuallyEq l,fun v => ?_⟩
  let direction : TangentSpace 𝓘(ℝ, E) z := v
  change mfderiv 𝓘(ℝ, E) I (n ∘ P) z direction = _
  rw [l.mfderiv_eq]
  change tangentSpaceCast I ((m ∘ P) z) ((n ∘ P) z)
    (mfderiv 𝓘(ℝ, E) I (m ∘ P) z direction) = _
  have derivative : mfderiv 𝓘(ℝ, E) I (m ∘ P) z direction = _ := j.2 v
  rw [derivative]
  exact cast_field _ _ l.eq_of_nhds.symm _

omit [IsTopologicalGroup X] in
theorem Realizes.derivative (h : Realizes I S m) (v : GroupLieAlgebra I X) :
    mfderiv I I m 1 v = mulInvariantVectorField ((T).symm (S (T v))) (m 1) := by
  obtain ⟨P,Q,b⟩ := frame (I:=I) (X:=X)
  have l := h.law.self_of_nhds _ _ _ b.p b.start
  have j := l.2 (T v)
  have a := mfderiv_comp_apply_of_eq 0 (h.smooth.mdifferentiableAt (by simp))
    b.start.1 b.p (T v)
  rw [a,b.start.2] at j
  erw [b.p] at j
  have i : mulInvariantVectorField ((T).symm (T v)) (1:X) = v := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    unfold mulInvariantVectorField
    rw [show (fun y : X => 1*y) = id by ext; simp,mfderiv_id]
    rfl
  change mfderiv I I m 1 (mulInvariantVectorField ((T).symm (T v)) (1:X)) = _ at j
  rw [i,Function.comp_apply,b.p,mul_one] at j
  exact j

variable [SimplyConnectedSpace X]

theorem integrate (l : Preserves I X S) : ∃ g : X →* X, ContMDiff I I ∞ g ∧ Realizes I S g := by
  let : LocallyPathConnectedSpace H := I.toHomeomorph.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace H X
  obtain ⟨m,h⟩ := realize l
  obtain ⟨U,p⟩ := h.local_law
  obtain ⟨g,e⟩ := LocalHom.global p
  have b := h.congr e
  exact ⟨g,smooth_hom b.smooth,b⟩

end Integration
end Horizontal
end
end LiYau
