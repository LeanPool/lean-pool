/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Deletion.Young
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Summing the scalar charges over pairs of monomials -/

public section

namespace Lieb.Deletion

open Finset
open scoped ComplexConjugate

/-- The pair of monomial degrees in the two distinguished Gaussian directions. -/
abbrev Index := ℕ × ℕ

/-- The degree transfer by two units that can contribute a cross term to the plane integral. -/
abbrev Adjacent (i j : Index) : Prop := i.1 + 2 = j.1 ∧ i.2 = j.2 + 2

/-- The real off-diagonal contribution of a pair of adjacent monomials. -/
@[expose] noncomputable def cross (z : ℝ) (c : Index → ℂ) (i j : Index) : ℝ :=
  2 * leftWeight z * rightWeight z * weight (i.1+2,i.2) * (c i * conj (c j)).re

variable {z : ℝ} {i j : Index}

theorem cross_le (hz : 0 ≤ z) (hu : z ≤ 1) (c : Index → ℂ) (h : Adjacent i j) :
    cross z c i j ≤ weight i * forward z i.1 i.2 * ‖c i‖^2 +
      weight j * backward z j.1 * ‖c j‖^2 := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨d,e⟩
  change a+2 = d ∧ b = e+2 at h
  obtain ⟨rfl, rfl⟩ := h
  simpa only [cross, Nat.cast_add, Nat.cast_ofNat] using
    transfer_weight hz hu a e (c (a,e+2)) (c (a+2,e))

theorem cross_sum_le (hz : 0 ≤ z) (hu : z ≤ 1) (c : Index → ℂ) (s : Finset Index) :
    ∑ i ∈ s, ∑ j ∈ s, (if Adjacent i j then cross z c i j else 0) ≤
      ∑ i ∈ s, weight i * diagonal z i.1 i.2 * ‖c i‖^2 := by
  let t := (s ×ˢ s).filter fun q => Adjacent q.1 q.2
  let F := fun i : Index => weight i * forward z i.1 i.2 * ‖c i‖^2
  let G := fun i : Index => weight i * backward z i.1 * ‖c i‖^2
  have hmem (x : Index × Index) (hx : x ∈ t) : x.1 ∈ s ∧ x.2 ∈ s ∧ Adjacent x.1 x.2 := by
    obtain ⟨h, he⟩ := mem_filter.mp hx
    exact ⟨(mem_product.mp h).1, (mem_product.mp h).2, he⟩
  have hF : ∑ x ∈ t, F x.1 ≤ ∑ i ∈ s, F i := by
    apply sum_le_sum_of_injOn Prod.fst
    · intro x hx y hy he
      obtain ⟨hx₁,hx₂⟩ := (hmem x hx).2.2
      obtain ⟨hy₁,hy₂⟩ := (hmem y hy).2.2
      exact Prod.ext he (Prod.ext (by rw [← hx₁, ← hy₁, he])
        (Nat.add_right_cancel (by rw [← hx₂, ← hy₂, he])))
    · exact image_subset_iff.mpr fun x hx => (hmem x hx).1
    · exact fun _ _ => le_rfl
    · exact fun i _ _ => mul_nonneg (mul_nonneg (weight_nonneg i)
        (forward_nonneg hz _ _)) (sq_nonneg _)
  have hG : ∑ x ∈ t, G x.2 ≤ ∑ i ∈ s, G i := by
    apply sum_le_sum_of_injOn Prod.snd
    · intro x hx y hy he
      obtain ⟨hx₁,hx₂⟩ := (hmem x hx).2.2
      obtain ⟨hy₁,hy₂⟩ := (hmem y hy).2.2
      exact Prod.ext (Prod.ext (Nat.add_right_cancel (by rw [hx₁, hy₁, he]))
        (by rw [hx₂, hy₂, he])) he
    · exact image_subset_iff.mpr fun x hx => (hmem x hx).2.1
    · exact fun _ _ => le_rfl
    · exact fun i _ _ => mul_nonneg (mul_nonneg (weight_nonneg i)
        (backward_nonneg hz _)) (sq_nonneg _)
  have hsum : ∑ i ∈ s, ∑ j ∈ s, (if Adjacent i j then cross z c i j else 0) =
      ∑ x ∈ t, cross z c x.1 x.2 := by unfold t; rw [sum_filter, sum_product]
  rw [hsum]
  refine le_trans (sum_le_sum (fun x hx => cross_le hz hu c (hmem x hx).2.2)) ?_
  change ∑ x ∈ t, (F x.1 + G x.2) ≤ _
  rw [sum_add_distrib]
  apply (add_le_add hF hG).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold F G
  rw [← add_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (row_bound hz hu (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (weight_nonneg _)) (sq_nonneg _)

end Lieb.Deletion
