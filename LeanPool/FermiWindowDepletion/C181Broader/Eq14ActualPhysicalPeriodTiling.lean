/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualPhysicalSincTensorTail
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14AngularCovarianceOverlapIntegral
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Eq14 Actual Physical Period Tiling -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Function

namespace C181Broader

/-- Actual centered fundamental cell of a physical period L. -/
@[expose] def eq14PhysicalPeriodFundamental {d : ℕ} (L : ℝ) (c : PhysicalSpace d) :
    Set (PhysicalSpace d) := c +ᵥ frequencyCell L 0

private theorem eq14_physical_period_cell_origin {d : ℕ} (L : ℝ) (j : Fin d → ℤ) :
    frequencyCell L j = eq14PhysicalPeriodTranslate L j +ᵥ frequencyCell L 0 := by
  ext x
  rw [eq14_mem_translated_aperture]
  constructor
  · intro hx i hi
    have h := hx i hi
    change (j i : ℝ) * L-L / 2 ≤ x.ofLp i ∧ x.ofLp i < (j i : ℝ) * L + L / 2 at h
    change (↑((0 : Fin d → ℤ) i) : ℝ) * L-L / 2 ≤ x.ofLp i-L * (j i : ℝ) ∧
      x.ofLp i-L * (j i : ℝ) < (↑((0 : Fin d → ℤ) i) : ℝ) * L + L / 2
    simp only [Pi.zero_apply, Int.cast_zero]
    constructor <;> linarith only [h.1, h.2, mul_comm (j i : ℝ) L]
  · intro hx i hi
    have h := hx i hi
    change (↑((0 : Fin d → ℤ) i) : ℝ) * L-L / 2 ≤ x.ofLp i-L * (j i : ℝ) ∧
      x.ofLp i-L * (j i : ℝ) < (↑((0 : Fin d → ℤ) i) : ℝ) * L + L / 2 at h
    simp only [Pi.zero_apply, Int.cast_zero] at h
    change (j i : ℝ) * L-L / 2 ≤ x.ofLp i ∧ x.ofLp i < (j i : ℝ) * L + L / 2
    constructor <;> linarith only [h.1, h.2, mul_comm (j i : ℝ) L]

/-- The period copies partition the true Euclidean plane, including half-open
boundary ties, with no truncation of the integer lattice. -/
theorem eq14_physical_period_tiling {d : ℕ} {L : ℝ} (hL : 0 < L) (c : PhysicalSpace d) :
    (⋃ j : Fin d → ℤ, eq14PhysicalPeriodTranslate L j +ᵥ eq14PhysicalPeriodFundamental L c) =
      univ ∧
      Pairwise (Disjoint on fun j : Fin d → ℤ =>
        eq14PhysicalPeriodTranslate L j +ᵥ eq14PhysicalPeriodFundamental L c) := by
  have he (j : Fin d → ℤ) :
      eq14PhysicalPeriodTranslate L j +ᵥ eq14PhysicalPeriodFundamental L c =
        c +ᵥ frequencyCell L j := by
    rw [eq14_physical_period_cell_origin]
    unfold eq14PhysicalPeriodFundamental
    ext x
    rw [eq14_mem_translated_aperture, eq14_mem_translated_aperture, eq14_mem_translated_aperture,
      eq14_mem_translated_aperture]
    abel_nf
  constructor
  · ext x
    constructor
    · intro _
      exact mem_univ _
    · intro _
      refine mem_iUnion.2 ⟨eq14PhysicalMeshFloor L (x-c), ?_⟩
      rw [he, eq14_mem_translated_aperture]
      exact eq14_native_mesh_floor_mem hL (x-c)
  · intro i j hij
    rw [Function.onFun, he, he]
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact Set.disjoint_left.mp (disjoint_frequencyCell hL hij)
      ((eq14_mem_translated_aperture _ _ _).1 hxi) ((eq14_mem_translated_aperture _ _ _).1 hxj)

private theorem eq14_translate_measurable {d : ℕ} {U : Set (PhysicalSpace d)} (hU : MeasurableSet
  U)
    (c : PhysicalSpace d) : MeasurableSet (c +ᵥ U) := by
  have hEq : c +ᵥ U = (fun x : PhysicalSpace d => x-c) ⁻¹' U := by
    ext x
    exact eq14_mem_translated_aperture U x c
  rw [hEq]
  exact hU.preimage (measurable_id.sub measurable_const)

private theorem eq14_lintegral_translate {d : ℕ} {U : Set (PhysicalSpace d)}
    (hU : MeasurableSet U) (z : PhysicalSpace d) (f : PhysicalSpace d → ℝ≥0∞) :
    (∫⁻ x in z +ᵥ U, f x) = ∫⁻ x in U, f (z + x) := by
  rw [← lintegral_indicator (eq14_translate_measurable hU z), ← lintegral_indicator hU]
  calc
    _ = ∫⁻ x, (z +ᵥ U).indicator f (z + x) :=
      (lintegral_add_left_eq_self ((z +ᵥ U).indicator f) z).symm
    _ = _ := by
      apply lintegral_congr
      intro x
      have he : z + x ∈ z +ᵥ U ↔ x ∈ U := by
        rw [eq14_mem_translated_aperture, add_comm z x, add_sub_cancel_right]
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, indicator_of_mem (he.2 hx)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (he.1 h))]

/-- Literal full Euclidean periodization of the physical integral, which
keeps all integer copies and the true physical Haar normalization. -/
theorem eq14_physical_lintegral_periodize {d : ℕ} {L : ℝ} (hL : 0 < L)
    (c : PhysicalSpace d) (f : PhysicalSpace d → ℝ≥0∞) :
    (∫⁻ x, f x) =
      ∑' j : Fin d → ℤ, ∫⁻ x in eq14PhysicalPeriodFundamental L c,
        f (eq14PhysicalPeriodTranslate L j + x) := by
  let Q := eq14PhysicalPeriodFundamental L c
  let U (j : Fin d → ℤ) := eq14PhysicalPeriodTranslate L j +ᵥ Q
  obtain ⟨hUnion, hDisj⟩ := eq14_physical_period_tiling hL c
  have hm : MeasurableSet Q := eq14_translate_measurable (frequencyCell_measurable L 0) c
  calc
    _ = ∫⁻ x in ⋃ j, U j, f x := by rw [hUnion, Measure.restrict_univ]
    _ = ∑' j, ∫⁻ x in U j, f x :=
      lintegral_iUnion (fun j => eq14_translate_measurable hm (eq14PhysicalPeriodTranslate L j))
        hDisj f
    _ = _ := tsum_congr fun j => eq14_lintegral_translate hm (eq14PhysicalPeriodTranslate L j) f

end C181Broader
