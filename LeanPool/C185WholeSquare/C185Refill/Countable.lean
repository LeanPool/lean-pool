/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Collar.Coupling

/-!
# Coupling countable observations

Atomic mass and coupling estimates for countable outputs.
-/

@[expose] public section

/-! Coupling on the countable alphabet of actual Poisson count vectors;
the previous finite histogram coupling did not apply to this alphabet. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace C185Refill

theorem countable_atom_mass {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Countable T] [MeasurableSingletonClass T] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : Ω → T} (hf : Measurable f) :
    HasSum (C185Collar.law μ f) (μ.real univ) := by
  have hsum : ∑' y : T, μ (f ⁻¹' {y}) = μ univ := by
    have hs := Measure.tsum_indicator_apply_singleton (μ.map f) Set.univ MeasurableSet.univ
    simpa only [Set.indicator_univ,Measure.map_apply hf (measurableSet_singleton _),
      Measure.map_apply hf MeasurableSet.univ,preimage_univ] using hs
  have h := ENNReal.hasSum_toReal (f := fun y : T => μ (f ⁻¹' {y}))
    (by rw [hsum]; exact measure_ne_top _ _)
  rw [←ENNReal.tsum_toReal_eq (fun _=>measure_ne_top _ _),hsum] at h
  exact h

theorem countable_tv_coupled {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [Countable T] [MeasurableSingletonClass T] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f g : Ω → T} (hf : Measurable f) (hg : Measurable g)
    {D : Set Ω} (hD : MeasurableSet D) (he : ∀ x ∉ D, f x = g x) :
    C185Poisson.tv (C185Collar.law μ f) (C185Collar.law μ g) ≤ μ.real D := by
  have bd (y : T) : |C185Collar.law μ f y-C185Collar.law μ g y| ≤
      C185Collar.law (μ.restrict D) f y+C185Collar.law (μ.restrict D) g y := by
    have eq : (f ⁻¹' {y}) \ D = (g ⁻¹' {y}) \ D := by
      ext x;by_cases h : x∈D <;> simp [h,he x]
    have pf := measureReal_inter_add_sdiff (μ := μ) (s := f ⁻¹' {y}) hD
    have pg := measureReal_inter_add_sdiff (μ := μ) (s := g ⁻¹' {y}) hD
    rw [eq] at pf
    simp only [C185Collar.law,measureReal_restrict_apply (hf (measurableSet_singleton y)),
      measureReal_restrict_apply (hg (measurableSet_singleton y))]
    exact abs_le.mpr
      ⟨by linarith only [pf,pg,measureReal_nonneg (μ:=μ) (s:=(f ⁻¹' {y})∩D)],
       by linarith only [pf,pg,measureReal_nonneg (μ:=μ) (s:=(g ⁻¹' {y})∩D)]⟩
  have sh := ((countable_atom_mass (μ.restrict D) hf).add (countable_atom_mass (μ.restrict D) hg))
  have sl := Summable.of_nonneg_of_le (fun y=>abs_nonneg _) bd sh.summable
  have u := sl.tsum_le_tsum bd sh.summable
  rw [sh.tsum_eq,measureReal_restrict_apply MeasurableSet.univ,univ_inter] at u
  unfold C185Poisson.tv
  linarith

end C185Refill
