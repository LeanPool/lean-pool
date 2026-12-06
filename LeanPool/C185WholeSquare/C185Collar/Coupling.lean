/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Poisson.Distance
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Finite-output coupling

A total variation bound from agreement off a measurable failure event.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace C185Collar

/-- The real mass assigned to an output by the observation map. -/
def law {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → T) (t : T) :=
  μ.real (f ⁻¹' {t})

theorem tv_coupled {Ω T : Type*} [MeasurableSpace Ω] [Finite T] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f g : Ω → T)
    (hf : ∀ y, MeasurableSet (f ⁻¹' {y})) (hg : ∀ y, MeasurableSet (g ⁻¹' {y}))
    {D : Set Ω} (hD : MeasurableSet D) (he : ∀ x ∉ D, f x = g x) :
    C185Poisson.tv (law μ f) (law μ g) ≤ μ.real D := by
  classical
  let _ := Fintype.ofFinite T
  have bound (y : T) : |law μ f y - law μ g y| ≤
      (μ.restrict D).real (f ⁻¹' {y}) + (μ.restrict D).real (g ⁻¹' {y}) := by
    have eq : (f ⁻¹' {y}) \ D = (g ⁻¹' {y}) \ D := by
      ext x; by_cases h : x ∈ D <;> simp [h, he x]
    have hf' := measureReal_inter_add_sdiff (μ := μ) (s := f ⁻¹' {y}) hD
    have hg' := measureReal_inter_add_sdiff (μ := μ) (s := g ⁻¹' {y}) hD
    rw [eq] at hf'
    simp only [law,measureReal_restrict_apply (hf y),measureReal_restrict_apply (hg y)]
    have hn₁ : 0 ≤ μ.real ((f ⁻¹' {y}) ∩ D) := measureReal_nonneg
    have hn₂ : 0 ≤ μ.real ((g ⁻¹' {y}) ∩ D) := measureReal_nonneg
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have total (h : Ω → T) (hm : ∀ y, MeasurableSet (h ⁻¹' {y})) :
      (∑ y, (μ.restrict D).real (h ⁻¹' {y})) = μ.real D := by
    simpa using sum_measureReal_preimage_singleton (μ := μ.restrict D)
      Finset.univ (f := h) (fun y _ => hm y)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_add_distrib,total f hf,total g hg] at ht
  rw [C185Poisson.tv,tsum_fintype]; linarith

end C185Collar
