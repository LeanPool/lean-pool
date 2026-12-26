/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Cover28

/-!
# From two translates to a subgroup

When the support contains zero, adjoining the difference of the two representatives
to the subgroup of order 32 yields a subgroup of order 64 containing the support.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Low.Cubic28
open Finset

noncomputable section

variable {G : Type} [AddCommGroup G]

variable (e : ∀ x : G, x + x = 0)

include e

open scoped Classical in
theorem doubleCoset (H : Finset G) (hc : closed H) (d : G) (nd : d ∉ H) :
    ∃ K : Finset G, closed K ∧ K.card = H.card + H.card ∧
      ∀ x, x ∈ K ↔ x ∈ H ∨ x + d ∈ H := by
  let B := H.image (fun x => x + d)
  let K := H ∪ B
  have hit (x : G) : x ∈ K ↔ x ∈ H ∨ x + d ∈ H := by
    rw [show K = H ∪ B from rfl, mem_union]
    apply or_congr_right
    constructor
    · intro hx
      obtain ⟨y, hy, eq⟩ := mem_image.mp hx
      rw [← eq, inv e]
      exact hy
    · intro h
      exact mem_image.mpr ⟨x + d, h, inv e x d⟩
  have dj : Disjoint H B := by
    refine disjoint_left.mpr ?_
    intro x hx hb
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    apply nd
    have l := hc.2 _ hy _ hx
    simpa only [← add_assoc, e, zero_add] using l
  refine ⟨K, ⟨(hit 0).mpr (Or.inl hc.1), ?_⟩, ?_, hit⟩
  · intro x hx y hy
    apply (hit _).mpr
    rcases (hit x).mp hx with xh | xh <;> rcases (hit y).mp hy with yh | yh
    · exact Or.inl (hc.2 _ xh _ yh)
    · exact Or.inr (by rw [add_assoc]; exact hc.2 _ xh _ yh)
    · exact Or.inr (by rw [add_right_comm]; exact hc.2 _ xh _ yh)
    · have eq : x + d + (y + d) = x + y := by
        rw [← add_assoc, add_right_comm x d y, inv e]
      exact Or.inl (eq ▸ hc.2 _ xh _ yh)
  · have b : B.card = H.card := card_image_of_injective _ (fun _ _ eq => add_right_cancel eq)
    rw [show K = H ∪ B from rfl, card_union_of_disjoint dj, b]

open scoped Classical in
/-- The support of a weight-28 cubic containing zero, with no nonzero
period, lies in a subgroup of order 64. -/
theorem hyperplane28 [Fintype G] (size : Fintype.card G = 128) (f : G → Bool)
    (q : cube f) (w : wt univ f = 28) (fz : f 0 = true)
    (ap : ∀ u ∈ Per univ f, u = 0) :
    ∃ K : Finset G, closed K ∧ K.card = 64 ∧ ∀ x : G, f x = true → x ∈ K := by
  obtain ⟨H, t, r, hc, sz, nd, cover⟩ := twoCover e size f q w ap
  obtain ⟨K, ck, sk, hit⟩ := doubleCoset e H hc (t + r) nd
  obtain ⟨z, hz, h⟩ := cover 0 fz
  have hr : t ∈ H ∨ r ∈ H := by
    rcases h with h | h
    · left
      have eq : t = z := by rw [← inv e t z, ← h, zero_add]
      rwa [eq]
    · right
      have eq : r = z := by rw [← inv e r z, ← h, zero_add]
      rwa [eq]
  have tk : t ∈ K := by
    rw [hit, ← add_assoc, e, zero_add]
    exact hr
  have rk : r ∈ K := by
    rw [hit, add_comm t r, ← add_assoc, e, zero_add]
    exact hr.symm
  refine ⟨K, ck, by omega, ?_⟩
  intro y hy
  obtain ⟨x, hx, eq⟩ := cover y hy
  have xk := (hit x).mpr (Or.inl hx)
  rcases eq with eq | eq
  · exact eq.symm ▸ ck.2 _ tk _ xk
  · exact eq.symm ▸ ck.2 _ rk _ xk

end

end LeanPool.ColumnGeometry.Low.Cubic28
