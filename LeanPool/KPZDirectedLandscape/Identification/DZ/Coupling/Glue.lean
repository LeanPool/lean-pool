/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import LeanPool.KPZDirectedLandscape.FieldProbability.Weak.Polish
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Gluing two laws along a common marginal

If `f : A → Z` and `g : B → Z` have the same law under `α` and `β`, there is a coupling of `α`
and `β` under which `f = g` almost surely (`exists_coupling_glue`): sample the common value and
then the two sides independently from their regular conditional distributions. This is how the
equality in law (25) of Dauvergne–Zhang (arXiv:2412.13032, §3.3) is realized almost surely.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace KPZIdentification.DZ.Coupling

/-- Continuous real functions on a second-countable locally compact space are standard Borel. -/
theorem standardBorelSpace_continuousMap_real (X : Type*) [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] :
    StandardBorelSpace C(X, ℝ) := by
  have : PolishSpace C(X, ℝ) :=
    KPZDirectedLandscape.FieldProbability.polishSpace_continuousMap_real X
  infer_instance

variable {A B Z : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z]

/-- Under `(law of f) ⊗ (law of the point given f)`, the first coordinate is `f` of the second. -/
private theorem ae_condDistrib_eq [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Z]
    {α : Measure A} [IsProbabilityMeasure α] {f : A → Z} (hf : Measurable f) :
    ∀ᵐ p ∂((α.map f).compProd (condDistrib id f α)), p.1 = f p.2 := by
  have hS : MeasurableSet {p : Z × A | p.1 = f p.2} :=
    measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  rw [compProd_map_condDistrib hf.aemeasurable aemeasurable_id]
  exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable hS).mpr (ae_of_all _ fun _ => rfl)

/-- **Gluing.** Two laws with a common marginal have a coupling realizing it almost surely. -/
theorem exists_coupling_glue [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace B]
    [Nonempty B] [StandardBorelSpace Z] {α : Measure A} {β : Measure B}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] {f : A → Z} {g : B → Z}
    (hf : Measurable f) (hg : Measurable g) (h : α.map f = β.map g) :
    ∃ γ : Measure (A × B), IsProbabilityMeasure γ ∧ γ.map Prod.fst = α ∧ γ.map Prod.snd = β ∧
      ∀ᵐ p ∂γ, f p.1 = g p.2 := by
  have : IsProbabilityMeasure (α.map f) := inferInstance
  set κ := condDistrib id f α
  set η := condDistrib id g β
  set θ : Measure (Z × A × B) := (α.map f).compProd (κ ×ₖ η)
  have h1 : θ.map (Prod.map id Prod.fst) = (α.map f).compProd κ := by
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
  have h2 : θ.map (Prod.map id Prod.snd) = (β.map g).compProd η := by
    rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod, h]
  have m1 : Measurable (Prod.map id Prod.fst : Z × A × B → Z × A) :=
    measurable_id.prodMap measurable_fst
  have m2 : Measurable (Prod.map id Prod.snd : Z × A × B → Z × B) :=
    measurable_id.prodMap measurable_snd
  refine ⟨θ.map Prod.snd, inferInstance, ?_, ?_, ?_⟩
  · have e : (Prod.fst ∘ Prod.snd : Z × A × B → A) = Prod.snd ∘ Prod.map id Prod.fst := rfl
    rw [Measure.map_map measurable_fst measurable_snd, e, ← Measure.map_map measurable_snd m1, h1,
      compProd_map_condDistrib hf.aemeasurable aemeasurable_id,
      Measure.map_map measurable_snd (hf.prodMk measurable_id)]
    exact Measure.map_id
  · have e : (Prod.snd ∘ Prod.snd : Z × A × B → B) = Prod.snd ∘ Prod.map id Prod.snd := rfl
    rw [Measure.map_map measurable_snd measurable_snd, e, ← Measure.map_map measurable_snd m2, h2,
      compProd_map_condDistrib hg.aemeasurable aemeasurable_id,
      Measure.map_map measurable_snd (hg.prodMk measurable_id)]
    exact Measure.map_id
  · have hS : MeasurableSet {p : A × B | f p.1 = g p.2} :=
      measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)
    refine (ae_map_iff measurable_snd.aemeasurable hS).mpr ?_
    have a1 := ae_condDistrib_eq (α := α) hf
    have a2 := ae_condDistrib_eq (α := β) hg
    rw [← h1] at a1
    rw [← h2] at a2
    filter_upwards [ae_of_ae_map m1.aemeasurable a1, ae_of_ae_map m2.aemeasurable a2]
      with p hp hq
    exact hp.symm.trans hq

end KPZIdentification.DZ.Coupling

end
