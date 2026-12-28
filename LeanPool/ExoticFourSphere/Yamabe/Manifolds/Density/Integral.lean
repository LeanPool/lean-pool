/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Density.FrameEvaluation
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.DensityChangeOfVariables
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.BundleTangent

/-! Density integral and volume. -/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace Yamabe.Manifolds

variable (X : Type*) {E : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
variable {Y F : Type*} [TopologicalSpace Y] [Space Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F]

/-- Raw density of degree n with values in V, evaluated on ordered frames. -/
abbrev Density (n : ℕ) (V : Type*) := X → ((Fin n → ℝ) →L[ℝ] (TangentFiber X)) → V

namespace Density
variable {X} {n : ℕ} {V : Type*}

/-- Raw pullback (uses differential within s). -/
def pullWithin (ρ : Density Y n V) (f : X → Y) (s : Set X) : Density X n V :=
  fun x e => ρ (f x) ((diffWithin f s x).comp e)

/-- Strict positivity on bases. -/
def PositiveOn (ρ : Density X n ℝ) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ e : (Fin n → ℝ) →L[ℝ] E, Function.Bijective e → 0 < ρ x e

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/--
The equivariant at condition `∀ (e : (Fin n → ℝ) →L[ℝ] E) A, ρ x (e.comp A) = |A.det| • ρ x e`.
-/
def EquivariantAt (ρ : Density X n V) (x : X) : Prop :=
  ∀ (e : (Fin n → ℝ) →L[ℝ] E) A, ρ x (e.comp A) = |A.det| • ρ x e

/-- The condition `∀ x ∈ s, ρ.EquivariantAt x`. -/
def EquivariantOn (ρ : Density X n V) (s : Set X) : Prop := ∀ x ∈ s, ρ.EquivariantAt x

/-- Equivariant and continuous in tangent coordinates. -/
structure RegularOn (ρ : Density X n V) (s : Set X) : Prop where
  equivariant : ρ.EquivariantOn s
  continuous : ∀ x ∈ s, ∀ e : (Fin n → ℝ) →L[ℝ] E, ContinuousWithinAt
    (fun y => ρ y (((tangentBundle X).frame x y).toContinuousLinearMap.comp e)) s x

/-- Ratio by scalar density. -/
def ratio (ρ : Density X n V) (d : Density X n ℝ) (x : X) : V :=
  (d x (someFrame E n))⁻¹ • ρ x (someFrame E n)

/-- Is reference density defined by `d.RegularOn univ ∧ d.PositiveOn univ`. -/
def IsReferenceDensity (d : Density X n ℝ) : Prop := d.RegularOn univ ∧ d.PositiveOn univ

section
variable (X)
/-- Select den defined by `⟨Classical.epsilon IsReferenceDensity, Classical.epsilon_spec⟩`. -/
@[irreducible] noncomputable def selectDen (n : ℕ) :
    {d : Density X n ℝ // (∃ d : Density X n ℝ, d.IsReferenceDensity) → d.IsReferenceDensity} :=
  ⟨Classical.epsilon IsReferenceDensity, Classical.epsilon_spec⟩

/-- Reference density defined by `(selectDen X n).val`. -/
def referenceDensity (n : ℕ) : Density X n ℝ := (selectDen X n).val
end

variable [MeasurableSpace X]

/-- Measure transforms correctly in all plaques. -/
def IsReferenceMeasure (d : Density X n ℝ) (μ : Measure X) : Prop :=
  ∀ (f : (Fin n → ℝ) → X) (s : Set (Fin n → ℝ)),
    MeasurableSet s → UniqueDiffOnLeaves s → SmoothOn 1 f s → s.InjOn f →
    ChangeOfVariables volume μ f s (fun u => d (f u) (diffWithin f s u))

/-- Select volume defined by `⟨Classical.epsilon d.IsReferenceMeasure, Classical.epsilon_spec⟩`. -/
@[irreducible] noncomputable def selectVolume (d : Density X n ℝ) :
    {μ : Measure X // (∃ μ, d.IsReferenceMeasure μ) → d.IsReferenceMeasure μ} :=
  ⟨Classical.epsilon d.IsReferenceMeasure, Classical.epsilon_spec⟩

section
variable (X)

/-- The reference measure is `(selectVolume (referenceDensity X n)).val`. -/
def referenceMeasure (n : ℕ) : Measure X :=
  (selectVolume (referenceDensity X n)).val
end

/-- The volume paired with its defining equation, kept opaque. -/
opaque volumeWithEquation (ρ : Density X n ℝ) :
    {μ : Measure X // μ = (referenceMeasure X n).withDensity
      (fun x => ENNReal.ofReal (ρ.ratio (referenceDensity X n) x))} :=
  ⟨_, rfl⟩

/-- Positive part, as a measure. -/
def volume (ρ : Density X n ℝ) : Measure X := (volumeWithEquation ρ).val

theorem volume_def (ρ : Density X n ℝ) :
    volume ρ =
      (referenceMeasure X n).withDensity
        (fun x => ENNReal.ofReal (ρ.ratio (referenceDensity X n) x)) :=
  (volumeWithEquation ρ).property

attribute [irreducible, eqns volume_def] volume

/-- Integrability of the coefficient of a density against the associated reference measure. -/
def Integrable (ρ : Density X n V) (s : Set X) : Prop :=
  MeasureTheory.IntegrableOn (ρ.ratio (referenceDensity X n)) s (referenceMeasure X n)

/-- Integral defined by `∫ x in s, ρ.ratio (referenceDensity X n) x ∂(referenceMeasure X n)`. -/
def integral (ρ : Density X n V) (s : Set X) : V :=
  ∫ x in s, ρ.ratio (referenceDensity X n) x ∂(referenceMeasure X n)

end Density

end Yamabe.Manifolds

end

end

end ExoticFourSphere
