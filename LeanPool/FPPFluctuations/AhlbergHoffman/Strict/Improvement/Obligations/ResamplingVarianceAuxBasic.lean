/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Helpers for `resampling_variance_bound`: resampling one coordinate of a product law

If `τ` has the law `Measure.pi (fun _ => ν)` and `u` is an independent draw of `ν`, then
`Function.update τ i u` has
again the law `Measure.pi (fun _ => ν)`. Consequently the integral of an integrable function is the
iterated integral
over the old configuration and the independent draw (`integral_resample`).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.ResamplingVarianceAux

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace α]

/-- Resampling coordinate `i` of an i.i.d. sample by an independent draw of the common law keeps the
law.
-/
theorem map_update_prod (ν : Measure α) [IsProbabilityMeasure ν] (i : ι) :
    ((Measure.pi fun _ : ι => ν).prod ν).map
        (fun p : (ι → α) × α => Function.update p.1 i p.2) = Measure.pi fun _ : ι => ν := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hmeas : Measurable (fun p : (ι → α) × α => Function.update p.1 i p.2) := measurable_update'
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → α) × α => Function.update p.1 i p.2) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (Function.update s i Set.univ) ×ˢ s i := by
    ext ⟨τ, u⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj
        simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj
        simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have h1 : ∀ j, ν (Function.update s i Set.univ j) = Function.update (fun j => ν (s j)) i 1 j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  simp_rw [h1]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), one_mul, mul_comm,
    Finset.sdiff_singleton_eq_erase,
    Finset.mul_prod_erase _ (fun j => ν (s j)) (Finset.mem_univ i)]

/-- The resampling identity: an integrable function of an i.i.d. sample has the same integral as its
iterated integral
over the sample and an independent redraw of coordinate `i`. -/
theorem integral_resample (ν : Measure α) [IsProbabilityMeasure ν] (i : ι) {F : (ι → α) → ℝ}
    (hF : Integrable F (Measure.pi fun _ : ι => ν)) :
    ∫ τ, F τ ∂(Measure.pi fun _ : ι => ν) =
      ∫ τ, ∫ u, F (Function.update τ i u) ∂ν ∂(Measure.pi fun _ : ι => ν) := by
  have hmp : MeasurePreserving (fun p : (ι → α) × α => Function.update p.1 i p.2)
      ((Measure.pi fun _ : ι => ν).prod ν) (Measure.pi fun _ : ι => ν) :=
    ⟨measurable_update', map_update_prod ν i⟩
  have hint : Integrable (fun p : (ι → α) × α => F (Function.update p.1 i p.2))
      ((Measure.pi fun _ : ι => ν).prod ν) := hmp.integrable_comp_of_integrable hF
  calc ∫ τ, F τ ∂(Measure.pi fun _ : ι => ν)
      = ∫ p, F (Function.update p.1 i p.2) ∂((Measure.pi fun _ : ι => ν).prod ν) := by
        have := integral_map (μ := (Measure.pi fun _ : ι => ν).prod ν) (f := F)
          hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)
        rw [hmp.map_eq] at this
        exact this
    _ = _ := integral_prod _ hint

end AhlbergHoffman.Strict.Improvement.ResamplingVarianceAux
