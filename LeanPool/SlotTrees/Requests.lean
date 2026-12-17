/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Cuts

/-!
# Requests for the converse inequality

Scan the slots of one node from right to left, taking the last and
then every t-th slot. A partial row owes r slots on the left of its
first completed block. A complete row has r = 0. For a cut, at most
one child per depth contributes a nonzero rounding remainder.
-/
@[expose] public section

namespace SlotTree
noncomputable section

open scoped Classical in
/-- The job's duration is at most the given threshold. -/
def short (u : ℕ) (x : Slot) := x.duration ≤ u

open scoped Classical in
/-- A selection of representative requests with rounded duration and event counts. -/
structure Requests (t n r L : ℕ) (R Q : Rows) : Prop where
  subset : Q ⊆ R
  total : t * Q.length = R.length + r
  lengths : ∀ u, t * count Q (short u) =
    count R (short u) + (if L ≤ u then r else 0)
  event : ∀ (f : Slot → ℕ), (∀ x, x.start ≤ f x ∧ f x ≤ x.finish) → ∀ u,
    let p := fun x => f x ≤ u
    t * count Q p ≤ count R p + r ∧
      count R p + r ≤ t * count Q p + n * (t - 1)

open scoped Classical in
/-- Existence of a selection of representative requests with no remainder. -/
def Complete (t n : ℕ) (R : Rows) := 0 < t → ∃ Q, Requests t n 0 0 R Q
open scoped Classical in
/-- Existence of a selection whose one incomplete block has a bounded remainder. -/
def PartialRow (t n L : ℕ) (R : Rows) :=
  0 < t → ∃ r Q, r < t ∧ Requests t (n + 1) r L R Q

variable {t n r L a : ℕ} {R S U V : Rows}

open scoped Classical in
theorem no_requests (t n L : ℕ) : Requests t n 0 L [] [] := by
  constructor <;> simp

open scoped Classical in
theorem finish_row (h : PartialRow t n L R) (div : t ∣ R.length) :
    Complete t (n + 1) R := by
  intro ht
  obtain ⟨r, Q, hr, H⟩ := h ht
  have dv : t ∣ r := (Nat.dvd_add_right div).mp (H.total ▸ dvd_mul_right t Q.length)
  have hz : r = 0 := by
    by_contra! hne
    exact hr.not_ge (Nat.le_of_dvd (by omega) dv)
  subst r
  exact ⟨Q, H.subset, H.total, fun u => by simpa using H.lengths u, H.event⟩

open scoped Classical in
/-- Prepending a slot either reduces the debt by one or starts a block. -/
theorem prepend_row (hl : Complete t n R) (hr : PartialRow t n L S)
    (left : ∀ x ∈ R, a ≤ x.start ∧ x.finish ≤ a + L)
    (right : ∀ x ∈ S, a + L < x.start) :
    PartialRow t n L (slot a L :: (R ++ S)) := by
  intro ht
  obtain ⟨U, hu⟩ := hl ht
  obtain ⟨r, V, rv, hv⟩ := hr ht
  let d := if r = 0 then t - 1 else r - 1
  let D : Rows := if r = 0 then [slot a L] else []
  have debt : 1 + d = t * D.length + r := by
    unfold D d; split <;> simp <;> omega
  have small : d < t := by unfold d; split <;> omega
  have yes (p : Slot → Prop) (h : p (slot a L)) : count D p = D.length := by
    unfold D; split <;> simp [h]
  have no (p : Slot → Prop) (h : ¬ p (slot a L)) : count D p = 0 := by
    unfold D; split <;> simp [h]
  refine ⟨d, D ++ (U ++ V), small, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append] at hx
    simp only [List.mem_cons, List.mem_append]
    rcases hx with hx | hx | hx
    · left
      unfold D at hx
      split at hx
      · exact List.mem_singleton.mp hx
      · exact (List.not_mem_nil hx).elim
    · exact Or.inr (Or.inl (hu.subset hx))
    · exact Or.inr (Or.inr (hv.subset hx))
  · simp only [List.length_append, List.length_cons, Nat.mul_add, hu.total, hv.total]
    omega
  · intro u
    simp only [count_append, count_cons, Nat.mul_add, hu.lengths, hv.lengths]
    by_cases h : L ≤ u
    · have h' : short u (slot a L) := h
      rw [yes _ h']
      split_ifs <;> omega
    · have h' : ¬ short u (slot a L) := h
      rw [no _ h']
      split_ifs <;> omega
  · intro f hf u
    let p := fun x => f x ≤ u
    have H := hu.event f hf u
    have K := hv.event f hf u
    change t * count U p ≤ count R p + 0 ∧ count R p + 0 ≤ t * count U p + n * (t - 1) at H
    change t * count V p ≤ count S p + r ∧ count S p + r ≤ t * count V p + (n + 1) * (t - 1) at K
    change t * count _ p ≤ count _ p + d ∧ count _ p + d ≤ t * count _ p + (n + 1) * (t - 1)
    simp only [count_cons, count_append, Nat.mul_add, Nat.succ_mul] at K ⊢
    by_cases h : a + L ≤ u
    · have he : p (slot a L) := (hf _).2.trans h
      have all : ∀ x ∈ R, p x := fun x hx => (hf _).2.trans ((left x hx).2.trans h)
      rw [yes p he, count_all all, count_all (R := U) (p := p) (fun x hx => all x (hu.subset hx))]
      have := hu.total
      split_ifs; omega
    · have none : ∀ x ∈ S, ¬p x := fun x hx hu' =>
        h ((right x hx).le.trans ((hf _).1.trans hu'))
      rw [count_zero none, count_zero (R := V) (p := p) (fun x hx => none x (hv.subset hx))]
      by_cases he : p (slot a L)
      · rw [yes p he]
        split_ifs; simp only [Nat.mul_zero]; omega
      · rw [no p he]
        split_ifs; simp only [Nat.mul_zero]; omega

end
end SlotTree
