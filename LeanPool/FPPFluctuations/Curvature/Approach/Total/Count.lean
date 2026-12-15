/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Counting a finite set covered by successful tests at multiple radii. -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace FPPCurvature

open Classical in
theorem encounter_count_cover_le {α ι β : Type*}
    (E : Finset α) (R : Finset ι) (Z : ι → Finset β) (z : ι → α → β)
    (test : ι → β → Prop) (M : ι → ℕ)
    (hcover : ∀ o ∈ E, ∃ r ∈ R, z r o ∈ Z r ∧ test r (z r o))
    (hM : ∀ r ∈ R, ∀ b ∈ Z r, (E.filter fun o => z r o = b).card ≤ M r) :
    E.card ≤ ∑ r ∈ R, M r * ((Z r).filter (test r)).card := by
  let T (r : ι) := E.filter fun o => z r o ∈ Z r ∧ test r (z r o)
  have hc : E ⊆ R.biUnion T := by
    intro o ho
    obtain ⟨r, hr, hz, ht⟩ := hcover o ho
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨ho, hz, ht⟩⟩
  refine ((Finset.card_le_card hc).trans Finset.card_biUnion_le).trans ?_
  refine Finset.sum_le_sum fun r hr => ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := z r) (t := (Z r).filter (test r)) (fun o ho =>
    Finset.mem_filter.mpr (Finset.mem_filter.mp ho).2)]
  calc
    _ ≤ ∑ _b ∈ (Z r).filter (test r), M r := by
      refine Finset.sum_le_sum fun b hb => ?_
      refine (Finset.card_le_card ?_).trans (hM r hr b (Finset.mem_filter.mp hb).1)
      intro o ho
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp ho
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, he⟩
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

open Classical in
theorem encounter_test_count_eq_sum {Ω β : Type*} (Z : Finset β) (A : β → Set Ω) (ω : Ω) :
    (((Z.filter fun z => ω ∈ A z).card : ℕ) : ℝ≥0∞) =
      ∑ z ∈ Z, (A z).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : ω ∈ A z <;> simp [h]

end FPPCurvature
