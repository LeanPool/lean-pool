/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.NormNum.Basic

/-! Finite-field sample spaces and a probability bound for indexed covers. -/

@[expose] public section

noncomputable section
namespace Thresholds.Clean

/-- An affine point with two separately indexed coordinate blocks. -/
abbrev Point (K : Type*) (L B : ℕ) := (Fin L → K) × (Fin B → K)

variable {Ω : Type*}

/-- Uniform probability of an event in a finite sample space. -/
def prob (s : Set Ω) : ℝ := (s.ncard : ℝ) / Nat.card Ω

end Thresholds.Clean
end

namespace Thresholds.Geo

open Thresholds.Clean

theorem prob_cover {α ι : Type*} [Finite α] [Nonempty α] [Fintype ι]
    (S : Set α) (T : ι → Set α) (hc : ∀ x ∈ S, ∃ i, x ∈ T i) :
    prob S ≤ ∑ i, prob (T i) := by
  choose w hw using fun x : S => hc x.val x.property
  let f (x : S) : Σ i, ↥(T i) := ⟨w x, x.val, hw x⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun z : Σ i, ↥(T i) => z.2.val) h)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma] at h
  simp only [Nat.card_coe_set_eq] at h
  unfold prob
  rw [← Finset.sum_div]
  have ha : (0 : ℝ) < Nat.card α := by exact_mod_cast Nat.card_pos
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) ha.le

end Thresholds.Geo

noncomputable section
namespace Thresholds.Geo
open Thresholds.Clean

theorem prob_mono {α : Type*} [Finite α] {S T : Set α} (h : S ⊆ T) : prob S ≤ prob T :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard h)) (Nat.cast_nonneg _)

end Thresholds.Geo
end

noncomputable section
namespace Thresholds.Geo
open Thresholds.Clean

variable {α β γ : Type*}

theorem prob_equiv (e : α ≃ β) (S : Set β) :
    prob (e ⁻¹' S) = prob S := by
  unfold prob
  rw [Nat.card_congr e, ← Set.ncard_image_of_injective _ e.injective,
    Set.image_preimage_eq _ e.surjective]

end Thresholds.Geo
end

noncomputable section
namespace Thresholds.Geo

open Thresholds.Clean
variable {α β ι : Type*}

theorem prob_many [Finite α] [Nonempty α] [Finite ι]
    (S : Set α) (T : ι → Set α) {r : ℝ} (hc : ∀ x ∈ S, ∃ i, x ∈ T i)
    (he : ∀ i, prob (T i) ≤ r) : prob S ≤ (Nat.card ι : ℝ) * r := by
  let _ := Fintype.ofFinite ι
  refine (prob_cover S T hc).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

end Thresholds.Geo
end
