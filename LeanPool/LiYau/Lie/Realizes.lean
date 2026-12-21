/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.PairInverse

/-! # Realization of a Lie algebra homomorphism in a neighbourhood of one -/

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


omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem body_unique (a : Body I P u A) (b : Body I Q u B) (e : P =ᶠ[𝓝 u] Q) : A = B := by
  ext v
  have g := a.2 v
  rw [e.mfderiv_eq] at g
  let direction : TangentSpace 𝓘(ℝ, E) u := v
  change tangentSpaceCast I (Q u) (P u) (mfderiv 𝓘(ℝ, E) I Q u direction) = _ at g
  have derivative : mfderiv 𝓘(ℝ, E) I Q u direction = _ := b.2 v
  rw [derivative] at g
  have g := (cast_field _ _ e.eq_of_nhds.symm ((T).symm (B v))).symm.trans g
  exact ((T).symm.injective (field_inj _ _ _ g)).symm

/-- A smooth map fixing the identity whose body derivative locally acts by `S`. -/
structure Realizes (I : ModelWithCorners ℝ E H) {X : Type*} [MetricSpace X] [ChartedSpace H X]
    [Group X] (S : Op) (m : X → X) : Prop where
  one : m 1 = 1
  smooth : ContMDiffAt I I ∞ m 1
  law : ∀ᶠ x in 𝓝 1, ∀ (P : E → X) (u : E) (A : Op), P u = x →
    Body I P u A → Body I (m ∘ P) u (S*A)

theorem realize (l : Preserves I X S) : ∃ m : X → X, Realizes I S m := by
  obtain ⟨P,Q,k⟩ := pair_exists l
  obtain ⟨D,d,c,e,h⟩ := smooth_inverse k.p (k.left 0) k.start
  refine ⟨Q ∘ D,by simp [d,k.q],(k.right _).comp 1 c,?_⟩
  filter_upwards [h,eventually_eventually_nhds.mpr e] with x hx ex
  intro F z A r b
  subst x
  have a := (hx.comp z b.1).hasMFDerivAt.hasFDerivAt
  obtain ⟨B,p,q⟩ := k.law (D (F z))
  have g := body_comp (φ:=D ∘ F) (z:=z) p a
  have i : P ∘ (D ∘ F) =ᶠ[𝓝 z] F := b.1.continuousAt.eventually ex
  rw [← body_unique g b i]
  exact body_comp (A:=S*B) (φ:=D ∘ F) (z:=z) q a

omit [I.Boundaryless] [FiniteDimensional ℝ E] [LieGroup I ∞ X]
theorem Realizes.comp (h : Realizes I S m) (k : Realizes I A n) :
    Realizes I (S*A) (m ∘ n) := by
  have smoothAt : ContMDiffAt I I ∞ m (n 1) := by
    rw [k.one]
    exact h.smooth
  refine ⟨by simp [h.one, k.one], smoothAt.comp 1 k.smooth, ?_⟩
  have c := k.smooth.continuousAt.tendsto
  rw [k.one] at c
  filter_upwards [k.law,c.eventually h.law] with x a b
  intro F z B e j
  rw [mul_assoc]
  exact b _ _ _ (congrArg n e) (a _ _ _ e j)

end Integration
end Horizontal
end
end LiYau
