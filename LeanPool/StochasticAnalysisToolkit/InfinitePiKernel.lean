/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ProductMeasure

/-!
# The infinite product of Markov kernels

If `μ i` is a Markov kernel from `E` to `Ω i` for every `i` in an arbitrary index type, then
`z ↦ ⊗_i μ i z` (`Measure.infinitePi`) is measurable, hence a Markov kernel from `E` to
`∀ i, Ω i`. Measurability is checked on the square cylinders, which generate the product
σ-algebra and on which `Measure.infinitePi_pi` gives a finite product of measurable functions.

## Main results

* `measurable_infinitePi_kernel`: `z ↦ ⊗_i μ i z` is measurable.
* `infinitePiKernel`: the corresponding Markov kernel, with `infinitePiKernel_apply`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {E ι : Type*} [MeasurableSpace E] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **The infinite product of Markov kernels is measurable in the parameter**: if every
`z ↦ μ i z` is a Markov kernel, then `z ↦ ⊗_i μ i z` (`Measure.infinitePi`) is measurable. -/
theorem measurable_infinitePi_kernel (μ : ∀ i, Kernel E (Ω i)) [∀ i, IsMarkovKernel (μ i)] :
    Measurable fun z => Measure.infinitePi fun i => μ i z := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      fun _ => MeasurableSet.univ) ?_
  rintro _ ⟨s, t, ht, rfl⟩
  have hm (i : ι) : MeasurableSet (t i) := ht i (Set.mem_univ i)
  simp_rw [Measure.infinitePi_pi _ (fun i _ => hm i)]
  exact Finset.measurable_prod _ fun i _ => Kernel.measurable_coe _ (hm i)

/-- The infinite product `z ↦ ⊗_i μ i z` of Markov kernels, as a kernel. -/
noncomputable def infinitePiKernel (μ : ∀ i, Kernel E (Ω i)) [∀ i, IsMarkovKernel (μ i)] :
    Kernel E (∀ i, Ω i) where
  toFun z := Measure.infinitePi fun i => μ i z
  measurable' := measurable_infinitePi_kernel μ

theorem infinitePiKernel_apply (μ : ∀ i, Kernel E (Ω i)) [∀ i, IsMarkovKernel (μ i)] (z : E) :
    infinitePiKernel μ z = Measure.infinitePi fun i => μ i z :=
  rfl

instance (μ : ∀ i, Kernel E (Ω i)) [∀ i, IsMarkovKernel (μ i)] :
    IsMarkovKernel (infinitePiKernel μ) :=
  ⟨fun z => by rw [infinitePiKernel_apply]; infer_instance⟩

end ProbabilityTheory
