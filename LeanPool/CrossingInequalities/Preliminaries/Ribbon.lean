/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib.Combinatorics.RibbonGraph.Contraction
at a83cc06f548cf3e81555fba2de928e8d66fbe8e5 (Apache-2.0).
Imports and scope adjusted for the crossing bounds.
See the source and attribution links in the project entry.
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Dart Euler characteristic under edge contraction and deletion

## References

* Markus Chimani, Ivo Hedtke, Tilo Wiedera, *Exact Algorithms for the Maximum Planar Subgraph
  Problem: New Models and Experiments*, arXiv:1804.07143 (2018) (source licensed under CC BY
  4.0).
-/

public section

open Equiv Equiv.Perm MulAction

namespace TauCeti

/-! ### Active Edge Count and Dart Euler Characteristic -/

section DartEulerCharacteristic

variable {X Y : Type*}

/-- The **active edge count** of a permutation `α` on a finite set `X` of darts, defined as
`Fintype.card X - orbitCount α`. When `α` is an involution, fixed points cancel and each `2`-element
orbit `{x, α x}` contributes one active edge; in general this equals the reflection length of
`α`. -/
noncomputable def involutionEdgeCount [Fintype X] (α : Perm X) : ℕ :=
  Fintype.card X - orbitCount α

/-- Defining formula for `TauCeti.involutionEdgeCount`. -/
theorem involutionEdgeCount_def [Fintype X] (α : Perm X) :
    involutionEdgeCount α = Fintype.card X - orbitCount α := (rfl)

/-- Because every permutation has at most `Fintype.card X` orbits, the active edge count and the
orbit count sum to `Fintype.card X` without subtraction truncation. -/
theorem involutionEdgeCount_add_orbitCount [Fintype X] (α : Perm X) :
    involutionEdgeCount α + orbitCount α = Fintype.card X := by
  have hle : orbitCount α ≤ Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using α.orbitCount_le_card
  rw [involutionEdgeCount_def]
  exact Nat.sub_add_cancel hle

/-- The identity permutation has zero active edges. -/
@[simp] theorem involutionEdgeCount_one [Fintype X] :
    involutionEdgeCount (1 : Perm X) = 0 := by
  rw [involutionEdgeCount_def, orbitCount_one, Nat.card_eq_fintype_card, Nat.sub_self]

/-- Transporting a permutation along an equivalence of finite types preserves its active edge
count. -/
theorem involutionEdgeCount_permCongr [Fintype X] [Fintype Y] (e : X ≃ Y) (α : Perm X) :
    involutionEdgeCount (e.permCongr α) = involutionEdgeCount α := by
  rw [involutionEdgeCount_def, involutionEdgeCount_def, Fintype.card_congr e.symm,
    Equiv.orbitCount_permCongr]

/-- **Moved-dart pairing identity.** For an involution `α` on a finite type `X`, twice the active
edge count equals the number of moved darts `{x : X // α x ≠ x}`. -/
theorem two_mul_involutionEdgeCount [Fintype X] [DecidableEq X] {α : Perm X}
    (hα : Function.Involutive α) :
    2 * involutionEdgeCount α = Fintype.card {x : X // α x ≠ x} := by
  let αM : Perm {x : X // α x ≠ x} :=
    α.subtypePerm fun x ↦ by rw [hα x]; exact ne_comm
  have hpm : IsPerfectMatching αM := by
    rw [isPerfectMatching_iff]
    exact ⟨fun a ↦ Subtype.ext (hα a.val), fun a h ↦ a.property (congrArg Subtype.val h)⟩
  have htwo : 2 * orbitCount αM = Fintype.card {x : X // α x ≠ x} := by
    simpa only [Nat.card_eq_fintype_card] using hpm.two_mul_orbitCount
  have hcard : Fintype.card {x : X // α x = x} + Fintype.card {x : X // α x ≠ x} =
      Fintype.card X := by
    simp only [Fintype.card_subtype]
    simpa only [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : X ↦ α x = x)
  have hscM (a b : {x : X // α x ≠ x}) : αM.SameCycle a b ↔ α.SameCycle a.val b.val := by
    rw [hpm.involutive.sameCycle_iff, hα.sameCycle_iff, Subtype.ext_iff, Subtype.ext_iff]
    rfl
  let φ : Quotient (SameCycle.setoid αM) ⊕ {x : X // α x = x} →
      Quotient (SameCycle.setoid α) :=
    Sum.elim (Quotient.map Subtype.val fun a b hab ↦ (hscM a b).mp hab)
      (fun x ↦ Quotient.mk (SameCycle.setoid α) x.val)
  have hinj : Function.Injective φ := by
    rintro (q₁ | x₁) (q₂ | x₂) h
    · induction q₁ using Quotient.inductionOn with | _ a =>
      induction q₂ using Quotient.inductionOn with | _ b =>
      exact congrArg Sum.inl (Quotient.sound ((hscM a b).mpr (Quotient.exact h)))
    · induction q₁ using Quotient.inductionOn with | _ a =>
      rcases (hα.sameCycle_iff a.val x₂.val).mp (Quotient.exact h) with hax | hax
      · exact (a.property (hax ▸ x₂.property)).elim
      · rw [x₂.property] at hax
        exact (a.property (hax ▸ x₂.property)).elim
    · induction q₂ using Quotient.inductionOn with | _ b =>
      rcases (hα.sameCycle_iff x₁.val b.val).mp (Quotient.exact h) with hxb | hxb
      · exact (b.property (hxb ▸ x₁.property)).elim
      · have hbx : b.val = x₁.val :=
        (by rw [hxb, hα b.val] : α x₁.val = b.val).symm.trans x₁.property
        exact (b.property (hbx ▸ x₁.property)).elim
    · rcases (hα.sameCycle_iff x₁.val x₂.val).mp (Quotient.exact h) with hxx | hxx
      · exact congrArg Sum.inr (Subtype.ext hxx)
      · rw [x₂.property] at hxx
        exact congrArg Sum.inr (Subtype.ext hxx)
  have hsurj : Function.Surjective φ := by
    intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    by_cases hx : α x = x
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inl (Quotient.mk (SameCycle.setoid αM) ⟨x, hx⟩), rfl⟩
  have horb : orbitCount αM + Fintype.card {x : X // α x = x} = orbitCount α := by
    have heq := Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
    rwa [Nat.card_sum, ← orbitCount_def, ← orbitCount_def, Nat.card_eq_fintype_card] at heq
  have hedge := involutionEdgeCount_add_orbitCount α
  omega

/-- For a fixed-point-free involution (perfect matching), twice the active edge count equals the
total number of darts. -/
theorem two_mul_involutionEdgeCount_of_isPerfectMatching [Fintype X] {α : Perm X}
    (hα : IsPerfectMatching α) :
    2 * involutionEdgeCount α = Fintype.card X := by
  have htwo : 2 * orbitCount α = Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using hα.two_mul_orbitCount
  have hsum := involutionEdgeCount_add_orbitCount α
  omega

/-- The **dart Euler characteristic** `V - E + F` of a pair of permutations `(ρ, α)` on a finite
type `X`, defined as `(orbitCount ρ : ℤ) - involutionEdgeCount α + orbitCount (α * ρ)`. -/
noncomputable def dartEulerChar [Fintype X] (ρ α : Perm X) : ℤ :=
  (orbitCount ρ : ℤ) - involutionEdgeCount α + orbitCount (α * ρ)

/-- Defining formula for `TauCeti.dartEulerChar`. -/
theorem dartEulerChar_def [Fintype X] (ρ α : Perm X) :
    dartEulerChar ρ α = (orbitCount ρ : ℤ) - involutionEdgeCount α + orbitCount (α * ρ) := (rfl)

/-- Symmetric three-orbit-count formula: `dartEulerChar ρ α` equals the sum of the orbit counts of
`ρ`, `α`, and `α * ρ` minus `Fintype.card X`. -/
theorem dartEulerChar_eq_sum_sub_card [Fintype X] (ρ α : Perm X) :
    dartEulerChar ρ α =
      (orbitCount ρ : ℤ) + orbitCount α + orbitCount (α * ρ) - Fintype.card X := by
  have h := involutionEdgeCount_add_orbitCount α
  rw [dartEulerChar_def]
  omega

/-- With no active edges (`α = 1`), each vertex orbit contributes a sphere of Euler characteristic
`2`. -/
@[simp] theorem dartEulerChar_one_right [Fintype X] (ρ : Perm X) :
    dartEulerChar ρ 1 = 2 * (orbitCount ρ : ℤ) := by
  rw [dartEulerChar_def, involutionEdgeCount_one, one_mul]
  ring

/-- Transporting both permutations along an equivalence of finite types preserves
`dartEulerChar`. -/
theorem dartEulerChar_permCongr [Fintype X] [Fintype Y] (e : X ≃ Y) (ρ α : Perm X) :
    dartEulerChar (e.permCongr ρ) (e.permCongr α) = dartEulerChar ρ α := by
  rw [dartEulerChar_def, dartEulerChar_def, involutionEdgeCount_permCongr,
    ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr]

/-- **Universal parity.** For arbitrary permutations `ρ` and `α` on a finite type `X`,
`dartEulerChar ρ α` is an even integer. -/
theorem even_dartEulerChar [Fintype X] (ρ α : Perm X) :
    Even (dartEulerChar ρ α) := by
  classical
  have hsign : Perm.sign (α * ρ) * Perm.sign α * Perm.sign ρ = 1 := by
    rw [mul_assoc, ← Perm.sign_mul]
    exact Int.units_mul_self (Perm.sign (α * ρ))
  rw [Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
    Perm.sign_eq_neg_one_pow_card_sub_orbitCount, ← pow_add, ← pow_add] at hsign
  obtain ⟨k, hk⟩ := (neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide)).mp hsign
  have hρ : orbitCount ρ ≤ Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using ρ.orbitCount_le_card
  have hα : orbitCount α ≤ Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using α.orbitCount_le_card
  have hαρ : orbitCount (α * ρ) ≤ Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using (α * ρ).orbitCount_le_card
  refine ⟨(Fintype.card X : ℤ) - k, ?_⟩
  rw [dartEulerChar_eq_sum_sub_card]
  omega

/-- **Universal component bound.** For arbitrary permutations `ρ` and `α` on a finite type `X`,
`dartEulerChar ρ α` is at most twice the number of `<ρ, α>`-orbits. -/
theorem dartEulerChar_le_two_mul_orbits [Fintype X] (ρ α : Perm X) :
    dartEulerChar ρ α ≤
      2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) X) : ℤ) := by
  have hbound := ρ.orbitCount_add_orbitCount_add_orbitCount_mul_le α
  rw [Nat.card_eq_fintype_card] at hbound
  rw [dartEulerChar_eq_sum_sub_card]
  omega

end DartEulerCharacteristic

/-! ### Single-edge deletion and contraction -/

section EdgeDeletionContraction

variable {X : Type*} [DecidableEq X]

/-- **Single-edge contracted rotation.** Contracting the edge `{x, α x}` replaces the vertex
rotation `ρ` by `Equiv.swap x (α x) * ρ`. -/
def contractRot (ρ α : Perm X) (x : X) : Perm X :=
  Equiv.swap x (α x) * ρ

/-- Defining formula for `TauCeti.contractRot`. -/
theorem contractRot_def (ρ α : Perm X) (x : X) :
    contractRot ρ α x = Equiv.swap x (α x) * ρ := (rfl)

/-- **Single-edge deleted involution.** Deleting the edge `{x, α x}` replaces `α` by
`Equiv.swap x (α x) * α`, turning `x` and `α x` into fixed points. -/
def deleteInvolution (α : Perm X) (x : X) : Perm X :=
  Equiv.swap x (α x) * α

/-- Defining formula for `TauCeti.deleteInvolution`. -/
theorem deleteInvolution_def (α : Perm X) (x : X) :
    deleteInvolution α x = Equiv.swap x (α x) * α := (rfl)

/-- At a fixed point `α x = x`, `deleteInvolution` leaves `α` unchanged. -/
theorem deleteInvolution_of_apply_eq_self {α : Perm X} {x : X} (hx : α x = x) :
    deleteInvolution α x = α := by
  rw [deleteInvolution_def, hx, Equiv.swap_self, ← Perm.one_def, one_mul]

/-- Deleting an edge from an involution leaves an involution. -/
theorem involutive_deleteInvolution {α : Perm X} (hα : Function.Involutive α) (x : X) :
    Function.Involutive (deleteInvolution α x) := by
  rw [deleteInvolution_def]
  exact hα.swap_mul x

/-- Deleting the edge at `x` fixes `x`. -/
@[simp] theorem deleteInvolution_apply_self (α : Perm X) (x : X) :
    deleteInvolution α x x = x := by
  rw [deleteInvolution_def, Perm.mul_apply, Equiv.swap_apply_right]

/-- Deleting the edge `{x, α x}` of an involution `α` fixes its partner `α x`. -/
@[simp] theorem deleteInvolution_apply_partner {α : Perm X} (hα : Function.Involutive α) (x : X) :
    deleteInvolution α x (α x) = α x := by
  rw [deleteInvolution_def, Perm.mul_apply, hα x, Equiv.swap_apply_left]

/-- Away from `{x, α x}`, `deleteInvolution α x` agrees with `α`. -/
theorem deleteInvolution_apply_of_ne {α : Perm X} (hα : Function.Involutive α) {x y : X}
    (hyx : y ≠ x) (hyα : y ≠ α x) :
    deleteInvolution α x y = α y := by
  rw [deleteInvolution_def, Perm.mul_apply]
  refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · exact fun h ↦ hyα (by rw [← h, hα y])
  · exact fun h ↦ hyx (α.injective h)

/-- **Face conservation under contraction.** Contracting any dart `x` of an involution `α`
preserves the boundary face permutation `α * ρ` identically. -/
@[simp] theorem deleteInvolution_mul_contractRot {α : Perm X} (hα : Function.Involutive α)
    (ρ : Perm X) (x : X) :
    deleteInvolution α x * contractRot ρ α x = α * ρ := by
  rw [deleteInvolution_def, contractRot_def, ← mul_assoc, hα.swap_mul_mul_swap]

/-- Deleting a non-fixed dart `α x ≠ x` splits its cycle in `α`, increasing `orbitCount` by `1`. -/
theorem orbitCount_deleteInvolution [Finite X] {α : Perm X} {x : X} (hx : α x ≠ x) :
    orbitCount (deleteInvolution α x) = orbitCount α + 1 := by
  rw [deleteInvolution_def]
  exact orbitCount_swap_mul_of_sameCycle hx.symm ⟨1, rfl⟩

section FintypeStepLaws

variable [Fintype X]

/-- Deleting an active dart `α x ≠ x` decreases `involutionEdgeCount` by `1`. -/
theorem involutionEdgeCount_deleteInvolution {α : Perm X} {x : X} (hx : α x ≠ x) :
    involutionEdgeCount (deleteInvolution α x) + 1 = involutionEdgeCount α := by
  have h1 := involutionEdgeCount_add_orbitCount (deleteInvolution α x)
  have h2 := involutionEdgeCount_add_orbitCount α
  have h3 := orbitCount_deleteInvolution hx
  omega

/-- **Non-loop contraction step law.** Contracting `{x, α x}` across distinct vertex cycles of `ρ`
preserves `dartEulerChar`. -/
theorem dartEulerChar_contract_of_not_sameCycle {ρ α : Perm X} (hα : Function.Involutive α)
    {x : X} (hx : ¬ ρ.SameCycle x (α x)) :
    dartEulerChar (contractRot ρ α x) (deleteInvolution α x) = dartEulerChar ρ α := by
  have hne : α x ≠ x := fun h ↦ hx (by rw [h])
  have hrot : orbitCount (contractRot ρ α x) + 1 = orbitCount ρ := by
    rw [contractRot_def]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle hx
  have hedge := involutionEdgeCount_deleteInvolution hne
  rw [dartEulerChar_def, dartEulerChar_def, deleteInvolution_mul_contractRot hα]
  omega

/-- **Face-merging edge deletion step law.** Deleting `{x, α x}` whose two sides lie in distinct
boundary face cycles of `α * ρ` preserves `dartEulerChar`. -/
theorem dartEulerChar_delete_of_not_sameCycle_face {ρ α : Perm X} {x : X}
    (hx : ¬ (α * ρ).SameCycle x (α x)) :
    dartEulerChar ρ (deleteInvolution α x) = dartEulerChar ρ α := by
  have hne : α x ≠ x := fun h ↦ hx (by rw [h])
  have hedge := involutionEdgeCount_deleteInvolution hne
  have hface : orbitCount (deleteInvolution α x * ρ) + 1 = orbitCount (α * ρ) := by
    rw [deleteInvolution_def, mul_assoc]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle hx
  rw [dartEulerChar_def, dartEulerChar_def]
  omega

/-- **Face-splitting edge deletion step law.** Deleting an active edge `{x, α x}` (`α x ≠ x`) whose
two sides lie in the same boundary face cycle of `α * ρ` increases `dartEulerChar` by `2`. -/
theorem dartEulerChar_delete_of_sameCycle_face {ρ α : Perm X} {x : X} (hne : α x ≠ x)
    (hx : (α * ρ).SameCycle x (α x)) :
    dartEulerChar ρ (deleteInvolution α x) = dartEulerChar ρ α + 2 := by
  have hedge := involutionEdgeCount_deleteInvolution hne
  have hface : orbitCount (deleteInvolution α x * ρ) = orbitCount (α * ρ) + 1 := by
    rw [deleteInvolution_def, mul_assoc]
    exact orbitCount_swap_mul_of_sameCycle hne.symm hx
  rw [dartEulerChar_def, dartEulerChar_def]
  omega

end FintypeStepLaws

end EdgeDeletionContraction

end TauCeti
