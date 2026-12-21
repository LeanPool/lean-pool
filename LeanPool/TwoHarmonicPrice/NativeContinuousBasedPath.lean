/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.HasLaw

/-! # A measurable native continuous-path representative

One measurable full-measure event is used for the entire original path.
Outside it the representative is the zero path.  The sample sigma algebra
is unchanged.  The representative is centered by its actual time-zero value,
and every representative path is therefore based at zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace C201.AppendixB.Path

/-- A measurable continuous based path version agreeing with increments almost surely. -/
structure NativeContinuousBasedPathVersion {Ω G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] (P : Measure Ω)
    (B : ℝ≥0 → Ω → G) where
  /-- The measurable full-measure set where the original process is continuous. -/
  good : Set Ω
  measurable_good : MeasurableSet good
  ae_good : ∀ᵐ ω ∂P, ω ∈ good
  continuous_good : ∀ ω ∈ good, Continuous (fun t => B t ω)
  /-- The measurable continuous path map with each trajectory based at zero. -/
  path : Ω → C(ℝ≥0, G)
  measurable_path : Measurable path
  based_zero : ∀ ω, path ω 0 = 0
  readback : ∀ ω ∈ good, ∀ t, path ω t = B t ω - B 0 ω

/-- The full-measure event comes from a measurable null superset of the
actual discontinuous samples.  No completion of the filtration is used. -/
def nativeContinuousBasedPathVersion {Ω G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (P : Measure Ω)
    (B : ℝ≥0 → Ω → G) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) : NativeContinuousBasedPathVersion P B := by
  classical
  let N := (exists_measurable_superset_of_null (ae_iff.mp hBc)).choose
  have hN := (exists_measurable_superset_of_null (ae_iff.mp hBc)).choose_spec
  have hc (ω : Ω) (hω : ω ∉ N) : Continuous (fun t => B t ω) := by
    by_contra h
    exact hω (hN.1 h)
  let f (ω : Ω) : C(ℝ≥0, G) :=
    if hω : ω ∈ N then 0 else ⟨fun t => B t ω - B 0 ω, (hc ω hω).sub continuous_const⟩
  have hfm : Measurable f := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    have he : (fun ω => f ω t) = N.piecewise (fun _ => 0) (fun ω => B t ω - B 0 ω) := by
      funext ω
      by_cases hω : ω ∈ N <;> simp [f, hω, Set.piecewise]
    rw [he]
    exact measurable_const.piecewise hN.2.1 ((hBm t).sub (hBm 0))
  refine
    { good := Nᶜ
      measurable_good := hN.2.1.compl
      ae_good := compl_mem_ae_iff.mpr hN.2.2
      continuous_good := fun ω hω => hc ω hω
      path := f
      measurable_path := hfm
      based_zero := ?_
      readback := ?_ }
  · intro ω
    by_cases hω : ω ∈ N <;> simp [f, hω]
  · intro ω hω t
    simp only [mem_compl_iff] at hω
    simp only [f, dite_eq_right hω, ContinuousMap.coe_mk]

/-- Literal future increment of a native continuous path. -/
def nativeContinuousFuture {G : Type*} [NormedAddCommGroup G] (f : C(ℝ≥0, G)) (s : ℝ≥0) :
    C(ℝ≥0, G) :=
  ⟨fun t => f (s + t) - f s,
    (f.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

@[simp]
theorem nativeContinuousFuture_apply {G : Type*} [NormedAddCommGroup G] (f : C(ℝ≥0, G))
    (s t : ℝ≥0) : nativeContinuousFuture f s t = f (s + t) - f s :=
  rfl

theorem nativeContinuousFuture_zero {G : Type*} [NormedAddCommGroup G] (f : C(ℝ≥0, G))
    (s : ℝ≥0) : nativeContinuousFuture f s 0 = 0 := by
  simp only [nativeContinuousFuture_apply, add_zero, sub_self]

theorem measurable_nativeContinuousFuture {G : Type*} [NormedAddCommGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] :
    Measurable (fun p : ℝ≥0 × C(ℝ≥0, G) => nativeContinuousFuture p.2 p.1) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  have h₁ : Continuous (fun p : ℝ≥0 × C(ℝ≥0, G) => p.2 (p.1 + t)) := by fun_prop
  have h₂ : Continuous (fun p : ℝ≥0 × C(ℝ≥0, G) => p.2 p.1) := by fun_prop
  exact h₁.measurable.sub h₂.measurable

/-- The native path Borel sigma algebra is exactly the pullback of the
ordinary coordinate-product sigma algebra by all evaluations. -/
theorem nativeContinuousPath_measurableSpace_comap {G : Type*} [NormedAddCommGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] :
    (inferInstance : MeasurableSpace (ℝ≥0 → G)).comap (fun f : C(ℝ≥0, G) => fun t => f t) =
      (inferInstance : MeasurableSpace C(ℝ≥0, G)) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def]

/-- A measurable-space pullback equality suffices for equality of measures;
the continuous paths need not be a measurable subset of the uncountable
coordinate product. -/
theorem native_measure_eq_of_map_eq_comap {A B : Type*} [mA : MeasurableSpace A]
    [mB : MeasurableSpace B] {f : A → B} (hσ : mB.comap f = mA) (hf : Measurable f)
    {μ ν : Measure A} (hmap : μ.map f = ν.map f) : μ = ν := by
  ext s hs
  have hs' : MeasurableSet[mB.comap f] s := hσ.symm ▸ hs
  rcases hs' with ⟨u, hu, rfl⟩
  rw [← Measure.map_apply hf hu, ← Measure.map_apply hf hu, hmap]

end C201.AppendixB.Path
