/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.LabelMeasure
import Mathlib.Tactic

/-! Resampling two distinct endpoint coordinates preserves the product label law. -/

@[expose] public section
open Finset MeasureTheory
open scoped ENNReal
namespace IrregularRegular

/-- Replace the labels at the two endpoints while retaining all other labels. -/
noncomputable def fillEndpoints {V : Type*} [DecidableEq V] (u v : V)
    (p : (ℝ × ℝ) × (V → ℝ)) (i : V) : ℝ :=
  if i = u then p.1.1 else if i = v then p.1.2 else p.2 i

theorem measurable_fillEndpoints {V : Type*} [DecidableEq V] (u v : V) :
    Measurable (fillEndpoints u v) := by
  apply Measurable.of_eval
  intro i
  by_cases hu : i = u
  · simpa only [fillEndpoints, ite_eq_left hu, Function.comp_def] using (measurable_fst.comp
    measurable_fst :
      Measurable fun p : (ℝ × ℝ) × (V → ℝ) => p.1.1)
  · by_cases hv : i = v
    · simpa only [fillEndpoints, ite_eq_right hu, ite_eq_left hv, Function.comp_def] using
      (measurable_snd.comp measurable_fst :
        Measurable fun p : (ℝ × ℝ) × (V → ℝ) => p.1.2)
    · simpa only [fillEndpoints, ite_eq_right hu, ite_eq_right hv, Function.comp_def] using
        ((measurable_pi_apply i).comp measurable_snd : Measurable fun p : (ℝ × ℝ) × (V → ℝ) => p.2
          i)

theorem fillEndpoints_map {V : Type*} [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    ((uniformUnit.prod uniformUnit).prod (labelMeasure V)).map (fillEndpoints u v) = labelMeasure V
      := by
  let T : Finset V := (univ.erase u).erase v
  have huT : u ∉ T := by simp [T, huv]
  have hvT : v ∉ T := by simp [T]
  have hU : insert u (insert v T) = (univ : Finset V) := by
    ext i
    by_cases hu : i = u
    · simp [hu]
    by_cases hv : i = v
    · simp [hv]
    simp [T, hu, hv]
  symm
  unfold labelMeasure
  apply Measure.pi_eq
  intro A hA
  have hpre : fillEndpoints u v ⁻¹' Set.pi Set.univ A =
      (A u ×ˢ A v) ×ˢ {z : V → ℝ | ∀ i ∈ T, z i ∈ A i} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨by simpa [fillEndpoints] using h u, by simpa [fillEndpoints, huv.symm] using h v⟩,
        fun i hi => by
          have hi' := mem_erase.mp hi
          simpa only [fillEndpoints, ite_eq_right hi'.1, ite_eq_right (mem_erase.mp hi'.2).1] using
            h i⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩ i
      by_cases hi : i = u
      · subst i; simpa [fillEndpoints] using h₁
      by_cases hj : i = v
      · subst i; simpa [fillEndpoints, huv.symm] using h₂
      simpa only [fillEndpoints, ite_eq_right hi, ite_eq_right hj] using h₃ i (by simp [T, hi, hj])
  rw [Measure.map_apply (measurable_fillEndpoints u v) (MeasurableSet.univ_pi hA), hpre,
    Measure.prod_prod, Measure.prod_prod]
  change uniformUnit (A u) * uniformUnit (A v) *
    (Measure.pi fun _ : V => uniformUnit) (Set.pi (↑T : Set V) A) = _
  rw [Measure.pi_pi_finset (fun _ : V => uniformUnit) A T]
  conv_rhs => rw [← hU, prod_insert (by simp [huv, huT]), prod_insert hvT]
  exact mul_assoc _ _ _

end IrregularRegular
