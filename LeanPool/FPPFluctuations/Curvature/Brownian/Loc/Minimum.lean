/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Data.Fintype.Order

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith

/-! The truncated grid minimum is attained, and a coercive lower bound locates its minimizers. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPCurvature

private theorem loc_finite_window (T : ℝ) : Finite {i : ℤ // |(i : ℝ)| ≤ T} := by
  let J := Finset.Icc (-⌈T⌉) ⌈T⌉
  have hJ (i : {i : ℤ // |(i : ℝ)| ≤ T}) : i.val ∈ J := by
    have hu := i.property.trans (Int.le_ceil T)
    have h₁ : i.val ≤ ⌈T⌉ := by exact_mod_cast (abs_le.mp hu).2
    have h₂ : -⌈T⌉ ≤ i.val := by exact_mod_cast (abs_le.mp hu).1
    exact Finset.mem_Icc.mpr ⟨h₂, h₁⟩
  exact Finite.of_injective (fun i => (⟨i.val, hJ i⟩ : ↥J))
    (fun _ _ h => Subtype.ext (congrArg (fun x : ↥J => x.val) h))

theorem loc_measurable_grid_minimum {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℤ → ℝ) (hf : ∀ i, Measurable fun z => f z i) (T : ℝ) :
    Measurable fun z => ⨅ i : {i : ℤ // |(i : ℝ)| ≤ T}, f z i :=
  Measurable.iInf fun i => hf i

theorem loc_grid_minimum_bounds (f : ℤ → ℝ) {W : ℝ} (hW : 0 < W)
    {D R R' : ℝ} (hR : 0 ≤ R) (hRR' : R ≤ R')
    (h₀ : |f 0| ≤ D) (hco : ∀ i : ℤ, |(i : ℝ)| / W - D ≤ f i) :
    let V := fun S : ℝ => ⨅ i : {i : ℤ // |(i : ℝ)| ≤ S * W}, f i
    |V R| ≤ D ∧ |V R' - V R| ≤ 2 * D ∧ (2 * D ≤ R → V R' = V R) := by
  classical
  let V := fun S : ℝ => ⨅ i : {i : ℤ // |(i : ℝ)| ≤ S * W}, f i
  have hmin (S : ℝ) (hS : 0 ≤ S) :
      ∃ j : {i : ℤ // |(i : ℝ)| ≤ S * W}, V S = f j := by
    let I := {i : ℤ // |(i : ℝ)| ≤ S * W}
    let j₀ : I := ⟨0, by simpa only [Int.cast_zero, abs_zero] using mul_nonneg hS hW.le⟩
    let : Nonempty I := ⟨j₀⟩
    let : Finite I := loc_finite_window _
    let : Fintype I := Fintype.ofFinite I
    obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image (fun i : I => f i)
      (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty)
    exact ⟨j, le_antisymm (ciInf_le (Finite.bddBelow_range _) j)
      (le_ciInf fun i => hj i (Finset.mem_univ _))⟩
  have hle {S : ℝ} (j : {i : ℤ // |(i : ℝ)| ≤ S * W}) : V S ≤ f j := by
    let : Finite {i : ℤ // |(i : ℝ)| ≤ S * W} := loc_finite_window _
    exact ciInf_le (Finite.bddBelow_range _) j
  have hbounds (S : ℝ) (hS : 0 ≤ S) : |V S| ≤ D := by
    obtain ⟨j, hj⟩ := hmin S hS
    have hu := hle (S := S) ⟨0, by simpa only [Int.cast_zero, abs_zero] using mul_nonneg hS hW.le⟩
    have hl := hco j
    rw [← hj] at hl
    have hn := div_nonneg (abs_nonneg (j.val : ℝ)) hW.le
    exact abs_le.mpr ⟨by linarith, hu.trans (abs_le.mp h₀).2⟩
  change |V R| ≤ D ∧ |V R' - V R| ≤ 2 * D ∧ (2 * D ≤ R → V R' = V R)
  refine ⟨hbounds R hR, (abs_sub _ _).trans (by linarith [hbounds R hR, hbounds R' (hR.trans
    hRR')]), ?_⟩
  intro hRD
  obtain ⟨i, hi⟩ := hmin R hR
  obtain ⟨j, hj⟩ := hmin R' (hR.trans hRR')
  apply le_antisymm
  · rw [hi]
    exact hle (S := R') ⟨i.val, i.property.trans (mul_le_mul_of_nonneg_right hRR' hW.le)⟩
  · rw [hj]
    have hco' := hco j
    rw [← hj] at hco'
    have hju := (abs_le.mp (hbounds R' (hR.trans hRR'))).2
    have hjR : |(j.val : ℝ)| ≤ R * W := (div_le_iff₀ hW).1 (by linarith)
    exact hle (S := R) ⟨j.val, hjR⟩

end FPPCurvature
