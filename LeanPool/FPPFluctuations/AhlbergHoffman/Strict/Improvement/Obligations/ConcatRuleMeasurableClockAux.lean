/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleClockAux
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Measurability of patch labels and affine clocks

The start labels are measurable by integer induction from their length increments.
Evaluation of the clock is measurable by a countable cover by patch intervals.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Improvement.ConcatRuleMeasurableClockAux

/-- A countably valued patch selector with measurable fibers has measurable shifted lengths. -/
theorem measurable_length {z : ℤ × ℤ} (γ : Config → grid.Walk 0 z)
    (hγ : ∀ w, MeasurableSet {ω : Config | γ ω = w}) (v : ℤ × ℤ) :
    Measurable (fun ω : Config => (γ (ω ∘ Bridge.edgeShift v)).length) := by
  let : Countable (grid.Walk 0 z) := SimpleGraph.Walk.support_injective.countable
  let : MeasurableSpace (grid.Walk 0 z) := ⊤
  have hg : Measurable γ := measurable_to_countable' hγ
  have hs : Measurable (fun ω : Config => ω ∘ Bridge.edgeShift v) :=
    Measurable.of_eval fun e => measurable_pi_apply (Bridge.edgeShift v e)
  exact ((measurable_of_countable (fun w : grid.Walk 0 z => w.length)).comp hg).comp hs

/-- Labels normalized at zero are measurable when their increments are measurable. -/
theorem measurable_labels {Ω : Type*} [MeasurableSpace Ω] (S : Ω → ℤ → ℤ)
    (L : ℤ → Ω → ℕ) (hL : ∀ k, Measurable (L k))
    (hzero : ∀ ω, S ω 0 = 0)
    (hstep : ∀ ω k, S ω (k + 1) = S ω k + (L k ω : ℤ)) (k : ℤ) :
    Measurable (fun ω => S ω k) := by
  induction k using Int.induction_on with
  | zero =>
    simpa only [hzero] using (measurable_const : Measurable (fun _ : Ω => (0 : ℤ)))
  | succ n ih =>
    have he : (fun ω => S ω ((n : ℤ) + 1)) =
        (fun ω => S ω n + (L n ω : ℤ)) := funext fun ω => hstep ω n
    rw [he]
    exact ih.add ((measurable_of_countable (fun j : ℕ => (j : ℤ))).comp (hL n))
  | pred n ih =>
    have he : (fun ω => S ω (-(n : ℤ) - 1)) =
        (fun ω => S ω (-n) - (L (-n - 1) ω : ℤ)) := by
      funext ω
      have h := hstep ω (-n - 1)
      have hi : -(n : ℤ) - 1 + 1 = -n := by omega
      rw [hi] at h
      omega
    rw [he]
    exact ih.sub ((measurable_of_countable (fun j : ℕ => (j : ℤ))).comp (hL (-n - 1)))

/-- Measurable affine formulas on a countable cover by patches give measurable evaluations. -/
theorem measurable_eval {Ω : Type*} [MeasurableSpace Ω] (S : Ω → ℤ → ℤ)
    (L : ℤ → Ω → ℕ) (c : Ω → C(ℝ, ℝ)) (m : ℕ)
    (hS : ∀ k, Measurable (fun ω => S ω k)) (hL : ∀ k, Measurable (L k))
    (hcover : ∀ ω u, ∃ k, (S ω k : ℝ) ≤ u ∧ u ≤ (S ω (k + 1) : ℝ))
    (hc : ∀ ω k u, (S ω k : ℝ) ≤ u → u ≤ (S ω (k + 1) : ℝ) →
      c ω u = ((k : ℝ) + (u - S ω k) / (L k ω : ℝ)) / m) :
    Measurable c := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  have hs (k : ℤ) : Measurable (fun ω => (S ω k : ℝ)) :=
    (measurable_of_countable (fun j : ℤ => (j : ℝ))).comp (hS k)
  have hl (k : ℤ) : Measurable (fun ω => (L k ω : ℝ)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp (hL k)
  have hf (k : ℤ) :
      Measurable (fun ω => ((k : ℝ) + (u - S ω k) / (L k ω : ℝ)) / m) :=
    (measurable_const.add ((measurable_const.sub (hs k)).div (hl k))).div_const m
  intro t ht
  have he : (fun ω => c ω u) ⁻¹' t =
      ⋃ k : ℤ, {ω | (S ω k : ℝ) ≤ u ∧ u ≤ (S ω (k + 1) : ℝ)} ∩
        (fun ω => ((k : ℝ) + (u - S ω k) / (L k ω : ℝ)) / m) ⁻¹' t := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨k, ha, hb⟩ := hcover ω u
      exact ⟨k, ⟨ha, hb⟩, (hc ω k u ha hb) ▸ h⟩
    · rintro ⟨k, ⟨ha, hb⟩, h⟩
      rw [hc ω k u ha hb]
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun k =>
    ((measurableSet_le (hs k) measurable_const).inter
      (measurableSet_le measurable_const (hs (k + 1)))).inter (hf k ht)

end AhlbergHoffman.Strict.Improvement.ConcatRuleMeasurableClockAux
