/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.HoeffdingDecompositionL2

/-!
# The two Hoeffding decompositions agree on a finite index set

`HoeffdingDecompositionPi` defines, for a finite index set `ι` and the law
`P = Measure.pi μ`, the conditional expectation `condOn μ S F` (integrate out the coordinates in
`S`) and the Hoeffding components `hoeffding μ S F = ∑_{T ⊆ S} (-1)^{|S \ T|} E_{Tᶜ} F`.
`HoeffdingDecompositionL2` defines, for an arbitrary index set and `P = Measure.infinitePi μ`,
`condKeep μ A F` (keep the coordinates in `A`, integrate out the others) and the components
`hoeffdingKeep μ S F = ∑_{T ⊆ S} (-1)^{|S \ T|} E[F | X_T]`.

For a finite index set the two agree, for every functional `F` (no measurability or
integrability is needed): `Measure.infinitePi μ = Measure.pi μ` (Mathlib's
`Measure.infinitePi_eq_pi`) and `Tᶜ.piecewise y x = T.piecewise x y`.

## Main results

* `condKeep_eq_condOn_compl`: `condKeep μ A F = condOn μ Aᶜ F`.
* `hoeffdingKeep_eq_hoeffding`: `hoeffdingKeep μ S F = hoeffding μ S F`.
-/

@[expose] public section

open MeasureTheory Finset ProbabilityTheory.ProductMalliavin

namespace ProbabilityTheory.ProductMalliavin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- On a finite index set, keeping the coordinates in `A` is integrating out those in `Aᶜ`:
`condKeep μ A F = condOn μ Aᶜ F`. -/
theorem condKeep_eq_condOn_compl (A : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    condKeep μ A F = condOn μ Aᶜ F := by
  funext x
  have h : ∀ y : ∀ i, Ω i, Aᶜ.piecewise y x = A.piecewise x y := fun y => by
    ext i
    by_cases hi : i ∈ A <;> simp [hi]
  simp only [condKeep, condOn, h, Measure.infinitePi_eq_pi]

/-- **Comparison of the two settings**: on a finite index set, the Hoeffding components of
`HoeffdingDecompositionL2` (built on `Measure.infinitePi`) are those of
`HoeffdingDecompositionPi` (built on `Measure.pi`), for every functional `F`. -/
theorem hoeffdingKeep_eq_hoeffding (S : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    hoeffdingKeep μ S F = hoeffding μ S F := by
  simp only [hoeffdingKeep, hoeffding, condKeep_eq_condOn_compl]

end ProbabilityTheory.ProductMalliavin
