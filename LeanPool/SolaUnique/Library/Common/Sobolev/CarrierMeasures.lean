/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integration and smooth tests on problem carriers
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology
open scoped ContDiff

/-- A function continuous on an open set and essentially bounded there is bounded there. -/
theorem abs_le_of_continuousOn_memLp_top {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hφc : ContinuousOn φ (Ω : Set (Fin n → ℝ)))
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ C : ℝ, ∀ x ∈ (Ω : Set (Fin n → ℝ)), |φ x| ≤ C := by
  set C := lpNorm φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))
  refine ⟨C, fun x hx => ?_⟩
  by_contra hlt'
  have hlt : C < |φ x| := not_le.1 hlt'
  obtain ⟨V, hVo, hV⟩ := continuousOn_iff'.1 hφc {y | C < |y|}
    (isOpen_lt continuous_const continuous_abs)
  have hxV : x ∈ V ∩ (Ω : Set (Fin n → ℝ)) := by
    have : x ∈ φ ⁻¹' {y | C < |y|} ∩ (Ω : Set (Fin n → ℝ)) := ⟨hlt, hx⟩
    rwa [hV] at this
  have hpos : 0 < volume (V ∩ (Ω : Set (Fin n → ℝ))) :=
    (hVo.inter Ω.isOpen).measure_pos volume ⟨x, hxV⟩
  have hnull : volume (V ∩ (Ω : Set (Fin n → ℝ))) = 0 := by
    have hae := ae_le_lpNorm_exponent_top hφb
    rw [ae_iff, Measure.restrict_apply' Ω.isOpen.measurableSet] at hae
    refine measure_mono_null (fun y hy => ?_) hae
    have hy' : y ∈ φ ⁻¹' {y | C < |y|} ∩ (Ω : Set (Fin n → ℝ)) := by
      rw [hV]
      exact hy
    refine ⟨?_, hy.2⟩
    change ¬ ‖φ y‖ ≤ C
    rw [Real.norm_eq_abs, not_le]
    exact hy'.1
  exact hpos.ne' hnull

/-- A function continuous on the open `Ω` and essentially bounded there is integrable against a
finite measure on the carrier `Ω`. -/
theorem integrable_dirichletCarrier_of_memLp_top {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {φ : (Fin n → ℝ) → ℝ} (hφc : ContinuousOn φ (Ω : Set (Fin n → ℝ)))
    (hφb : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (m : FiniteMeasure ↥(Problem.dirichlet.carrier Ω)) :
    Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x)
      (m : Measure ↥(Problem.dirichlet.carrier Ω)) := by
  obtain ⟨C, hC⟩ := abs_le_of_continuousOn_memLp_top hφc hφb
  have hcont : Continuous (fun x : ↥(Problem.dirichlet.carrier Ω) => φ x) :=
    continuousOn_iff_continuous_domRestrict.1 hφc
  refine Integrable.of_bound hcont.aestronglyMeasurable C (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hC x x.property

end

section

open MeasureTheory Filter Topology
open scoped ContDiff ZeroAtInfty ENNReal
variable {n : ℕ}

/-- Every element of the span of the smooth tests in `C₀(Ω)` is the restriction of a smooth
test. -/
theorem exists_smoothTest_of_mem_smoothTestSubmodule {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (f : C₀(↥(Problem.dirichlet.carrier Ω), ℝ))
    (hf : f ∈ smoothTestSubmodule Problem.dirichlet Ω hΩ) :
    ∃ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω φ ∧
      ∀ x : ↥(Problem.dirichlet.carrier Ω), f x = φ x := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, fun x => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨φ, hφ, hφx⟩ := hf
    obtain ⟨ψ, hψ, hψx⟩ := hg
    refine ⟨fun z => φ z + ψ z, ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
      (tsupport_add φ ψ).trans (Set.union_subset hφ.2.2 hψ.2.2)⟩, fun x => ?_⟩
    rw [add_apply, hφx, hψx]
  | smul c f _ hf =>
    obtain ⟨φ, hφ, hφx⟩ := hf
    refine ⟨fun z => c * φ z, ⟨contDiff_const.mul hφ.1, hφ.2.1.mul_left,
      tsupport_mul_subset_right.trans hφ.2.2⟩, fun x => ?_⟩
    rw [smul_apply, hφx, smul_eq_mul]

end

section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

/-- The zero extension of a class agreeing on `D` with a test supported in `D` agrees with the
test almost everywhere in `ℝⁿ`. -/
theorem indicator_ae_eq_of_tsupport_subset {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ))
    {u φ : (Fin n → ℝ) → ℝ} (hs : tsupport φ ⊆ (D : Set (Fin n → ℝ)))
    (hu : u =ᵐ[volume.restrict (D : Set (Fin n → ℝ))] φ) :
    (D : Set (Fin n → ℝ)).indicator u =ᵐ[volume] φ := by
  have h := (ae_restrict_iff' D.isOpen.measurableSet).1 hu
  filter_upwards [h] with x hx
  by_cases hxD : x ∈ (D : Set (Fin n → ℝ))
  · rw [Set.indicator_of_mem hxD]
    exact hx hxD
  · rw [Set.indicator_of_notMem hxD, image_eq_zero_of_notMem_tsupport (fun h => hxD (hs h))]

end

end PLaplace

end
