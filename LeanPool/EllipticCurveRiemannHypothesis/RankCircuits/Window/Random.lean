/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Window.Integral
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Random pairs from product measures -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

variable {ι : Type*} [Fintype ι]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

lemma mp_eval_pair {i j : ι} (h : i ≠ j) :
    MeasurePreserving (fun x => (x i, x j)) (Measure.pi μ) ((μ i).prod (μ j)) := by
  classical
  suffices ∀ P : ι → Prop, P i → ¬ P j →
      MeasurePreserving (fun x => (x i, x j)) (Measure.pi μ) ((μ i).prod (μ j))
    from this (i = ·) rfl h
  intro P hi hj
  exact ((measurePreserving_eval (fun k : {k // P k} => μ k) ⟨i, hi⟩).prod
    (measurePreserving_eval (fun k : {k // ¬ P k} => μ k) ⟨j, hj⟩)).comp
    (measurePreserving_piEquivPiSubtypeProd μ P)

omit [Fintype ι] in
lemma random_pairs [Finite ι] {α : Type*} (s : Finset α) (i j : α → ι)
    (hne : ∀ a ∈ s, i a ≠ j a)
    (F : (a : α) → Ω (i a) × Ω (j a) → ℝ)
    (hf : ∀ a ∈ s, Integrable (F a) ((μ (i a)).prod (μ (j a))))
    {C : ℝ} (h : ∀ x : ∀ k, Ω k, ∑ a ∈ s, F a (x (i a), x (j a)) ≤ C) :
    ∑ a ∈ s, ∫ z, F a z ∂((μ (i a)).prod (μ (j a))) ≤ C := by
  cases nonempty_fintype ι
  have hi : ∀ a ∈ s, Integrable (fun x => F a (x (i a), x (j a))) (Measure.pi μ) :=
    fun a ha => (mp_eval_pair μ (hne a ha)).integrable_comp_of_integrable (hf a ha)
  calc
    _ = ∑ a ∈ s, ∫ x, F a (x (i a), x (j a)) ∂Measure.pi μ :=
      Finset.sum_congr rfl fun a ha =>
        (int_map (mp_eval_pair μ (hne a ha)) _ (hf a ha).aestronglyMeasurable).symm
    _ ≤ ∫ _, C ∂Measure.pi μ := by
      rw [← integral_finsetSum s hi]
      exact integral_mono (integrable_finsetSum _ hi) (integrable_const _) h
    _ = C := by simp

end OAI.NumberTheory.RankCircuits.Window
