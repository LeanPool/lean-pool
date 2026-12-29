/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

/-
Adapted for Lean Pool from djalilchafai/ginibre-
poincare/GinibrePoincare/Analysis/GinibreDrivenPathClosedHittingTime.lean.
Module paths, interfaces, and proofs are ported to the pool's toolchain and gates.
The original source is MIT licensed; its notice follows.

MIT License

Copyright (c) 2026 Djalil Chafai

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import LeanPool.GinibrePoincare.Analysis.GinibreStochasticCausalFlowAdaptation
public import Mathlib.Probability.Process.HittingTime

/-! Actual first hitting times of closed sets along continuous paths attain their boundary. -/

@[expose] public section
open Set MeasureTheory
open scoped Topology NNReal
namespace GinibrePoincare
noncomputable section

theorem drivenContinuous_closed_hitting_mem {Ω E : Type*} [TopologicalSpace E]
    (u : ℝ≥0 → Ω → E) (S : Set E) (hS : IsClosed S) (T : ℝ≥0) (ω : Ω)
    (hu : Continuous (fun t => u t ω)) (hHit : ∃ j ∈ Icc 0 T, u j ω ∈ S) :
    u (Function.hittingBtwn (u · ω) S 0 T) ω ∈ S := by
  classical
  have hne : (Icc 0 T ∩ {j | u j ω ∈ S}).Nonempty := by
    obtain ⟨j, hj, hSj⟩ := hHit
    exact ⟨j, hj, hSj⟩
  have hb : BddBelow (Icc 0 T ∩ {j | u j ω ∈ S}) := ⟨0, fun j hj => hj.1.1⟩
  have hm := (isClosed_Icc.inter (hS.preimage hu)).csInf_mem hne hb
  change u (if ∃ j ∈ Icc 0 T, u j ω ∈ S then sInf (Icc 0 T ∩ {j | u j ω ∈ S}) else T) ω ∈ S
  rw [ite_eq_left hHit]
  exact hm.2

theorem drivenContinuous_closed_hitting_le_iff {Ω E : Type*} [TopologicalSpace E]
    (u : ℝ≥0 → Ω → E) (S : Set E) (hS : IsClosed S) (T t : ℝ≥0) (ω : Ω)
    (hu : Continuous (fun t => u t ω)) :
    Function.hittingBtwn (u · ω) S 0 T ≤ t ↔ T ≤ t ∨ ∃ j ∈ Icc 0 t, u j ω ∈ S := by
  classical
  constructor
  · intro hτ
    by_cases hT : T ≤ t
    · exact Or.inl hT
    · right
      have hHit : ∃ j ∈ Icc 0 T, u j ω ∈ S := by
        by_contra hn
        change (if ∃ j ∈ Icc 0 T, u j ω ∈ S then sInf (Icc 0 T ∩ {j | u j ω ∈ S}) else T) ≤ t at hτ
        rw [ite_eq_right hn] at hτ
        exact hT hτ
      exact ⟨Function.hittingBtwn (u · ω) S 0 T, ⟨bot_le, hτ⟩,
        drivenContinuous_closed_hitting_mem u S hS T ω hu hHit⟩
  · rintro (hT | ⟨j, hj, hSj⟩)
    · exact (Function.hittingBtwn_le (u · ω) S 0 T).trans hT
    · by_cases hT : T ≤ t
      · exact (Function.hittingBtwn_le (u · ω) S 0 T).trans hT
      · exact (Function.hittingBtwn_le_of_mem' (f := (u · ω)) (A := S) hj.1
          (hj.2.trans (le_of_not_ge hT)) hSj).trans hj.2

theorem drivenContinuous_closed_hitting_pos {Ω E : Type*} [TopologicalSpace E]
    (u : ℝ≥0 → Ω → E) (S : Set E) (hS : IsClosed S) (T : ℝ≥0) (hT : 0 < T)
    (ω : Ω) (hu : Continuous (fun t => u t ω)) (h0 : u 0 ω ∉ S) :
    0 < Function.hittingBtwn (u · ω) S 0 T := by
  classical
  by_contra hn
  have hz : Function.hittingBtwn (u · ω) S 0 T = 0 := le_antisymm (le_of_not_gt hn) (bot_le)
  have h := (drivenContinuous_closed_hitting_le_iff u S hS T 0 ω hu).mp hz.le
  rcases h with h | ⟨j, hj, hSj⟩
  · exact (not_le_of_gt hT) h
  · have hj0 : j = 0 := le_antisymm hj.2 (bot_le)
    exact h0 (hj0 ▸ hSj)

theorem drivenContinuous_norm_le_until_hitting {Ω E : Type*} [NormedAddCommGroup E]
    (u : ℝ≥0 → Ω → E) (r : ℝ) (T : ℝ≥0) (ω : Ω)
    (hu : Continuous (fun t => u t ω)) (h0 : ‖u 0 ω‖ ≤ r)
    (t : ℝ≥0) (ht : t ≤ Function.hittingBtwn (u · ω) {x | r ≤ ‖x‖} 0 T) : ‖u t ω‖ ≤ r := by
  by_contra hn
  have hrt : r < ‖u t ω‖ := lt_of_not_ge hn
  obtain ⟨j, hj, hjr⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ t)
    hu.norm.continuousOn ⟨h0, hrt.le⟩
  have hjt : j < t := lt_of_le_of_ne hj.2 (by intro he; rw [he] at hjr; linarith)
  have hjT : j ≤ T := hj.2.trans (ht.trans 
    (Function.hittingBtwn_le (u · ω) {x | r ≤ ‖x‖} 0 T))
  have hτj := Function.hittingBtwn_le_of_mem' (f := (u · ω)) (A := {x | r ≤ ‖x‖})
    (t₀ := 0) (t₁ := T) (t := j) hj.1 hjT (show u j ω ∈ {x | r ≤ ‖x‖} from hjr.ge)
  exact (not_lt_of_ge (ht.trans hτj)) hjt

end
end GinibrePoincare
