/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Pairing.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Counting pairings

A pairing of a finite set is a fixed-point-free involution. We prove the extension
principle (pairings agreeing with a prescribed partial pairing `τ` on a `σ`-closed set
correspond to pairings of the complement) and deduce the classical count
`#pairings(α) = (|α| - 1)!!` for `|α|` even (and `0` for `|α|` odd).
-/

@[expose] public section

namespace SharpSingularity

open Finset

/-- `σ` is a fixed-point-free involution. -/
def IsFPFInv {α : Type*} (σ : Equiv.Perm α) : Prop :=
  ∀ x, σ (σ x) = x ∧ σ x ≠ x

/-- The number of pairings of an `m`-element set. -/
def pairCount (m : ℕ) : ℕ := if Even m then (m - 1).doubleFactorial else 0

theorem pairCount_zero : pairCount 0 = 1 := by simp [pairCount]

theorem pairCount_one : pairCount 1 = 0 := by simp [pairCount]

theorem pairCount_add_two (m : ℕ) : pairCount (m + 2) = (m + 1) * pairCount m := by
  unfold pairCount
  have he : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
  by_cases h : Even m
  · rw [ite_eq_left (he.mpr h), ite_eq_left h]
    rcases m with _ | m
    · simp
    · change (m + 2).doubleFactorial = (m + 2) * m.doubleFactorial
      exact Nat.doubleFactorial_add_two m
  · rw [ite_eq_right (fun h' => h (he.mp h')), ite_eq_right h, mul_zero]

section Extension

variable {α : Type*} (p : α → Prop) [DecidablePred p]

omit [DecidablePred p] in
/-- A pairing agreeing with `τ` on `{p}` maps the complement `{¬p}` to itself. -/
theorem not_p_apply {τ : Equiv.Perm {x // p x}} {σ : Equiv.Perm α}
    (hσ : IsFPFInv σ ∧ ∀ x (hx : p x), σ x = τ ⟨x, hx⟩) {x : α} (hx : ¬ p x) : ¬ p (σ x) := by
  intro hp
  have h1 := hσ.2 (σ x) hp
  rw [(hσ.1 x).1] at h1
  exact hx (h1 ▸ (τ ⟨σ x, hp⟩).2)

/-- Restriction of an extension of `τ` to the complement. -/
def restrictFun {τ : Equiv.Perm {x // p x}} (σ : {σ : Equiv.Perm α //
    IsFPFInv σ ∧ ∀ x (hx : p x), σ x = τ ⟨x, hx⟩}) (x : {x // ¬ p x}) : {x // ¬ p x} :=
  ⟨σ.1 x.1, not_p_apply p σ.2 x.2⟩

omit [DecidablePred p] in
theorem restrictFun_involutive {τ : Equiv.Perm {x // p x}} (σ : {σ : Equiv.Perm α //
    IsFPFInv σ ∧ ∀ x (hx : p x), σ x = τ ⟨x, hx⟩}) : Function.Involutive (restrictFun p σ) :=
  fun x => Subtype.ext (σ.2.1 x.1).1

/-- Gluing `τ` on `{p}` with a pairing `ρ` of `{¬p}`. -/
def glueFun (τ : Equiv.Perm {x // p x}) (ρ : Equiv.Perm {x // ¬ p x}) (x : α) : α :=
  if hx : p x then (τ ⟨x, hx⟩).1 else (ρ ⟨x, hx⟩).1

variable {p}

theorem glueFun_involutive {τ : Equiv.Perm {x // p x}} (hτ : IsFPFInv τ)
    {ρ : Equiv.Perm {x // ¬ p x}} (hρ : IsFPFInv ρ) : Function.Involutive (glueFun p τ ρ) := by
  intro x
  unfold glueFun
  by_cases hx : p x
  · rw [dite_eq_left hx, dite_eq_left (τ ⟨x, hx⟩).2]
    simp only [Subtype.coe_eta]
    rw [(hτ _).1]
  · rw [dite_eq_right hx, dite_eq_right (ρ ⟨x, hx⟩).2]
    simp only [Subtype.coe_eta]
    rw [(hρ _).1]

theorem glueFun_ne {τ : Equiv.Perm {x // p x}} (hτ : IsFPFInv τ)
    {ρ : Equiv.Perm {x // ¬ p x}} (hρ : IsFPFInv ρ) (x : α) : glueFun p τ ρ x ≠ x := by
  unfold glueFun
  by_cases hx : p x
  · rw [dite_eq_left hx]
    exact fun h => (hτ ⟨x, hx⟩).2 (Subtype.ext h)
  · rw [dite_eq_right hx]
    exact fun h => (hρ ⟨x, hx⟩).2 (Subtype.ext h)

variable (p)

/-- **Extension principle.** Pairings of `α` agreeing with a pairing `τ` of `{p}` are in
bijection with the pairings of `{¬p}`. -/
def extensionEquiv (τ : Equiv.Perm {x // p x}) (hτ : IsFPFInv τ) :
    {σ : Equiv.Perm α // IsFPFInv σ ∧ ∀ x (hx : p x), σ x = τ ⟨x, hx⟩} ≃
      {ρ : Equiv.Perm {x // ¬ p x} // IsFPFInv ρ} where
  toFun σ := ⟨(restrictFun_involutive p σ).toPerm,
    fun x => ⟨restrictFun_involutive p σ x, fun h => (σ.2.1 x.1).2 (congrArg Subtype.val h)⟩⟩
  invFun ρ := ⟨(glueFun_involutive hτ ρ.2).toPerm,
    fun x => ⟨glueFun_involutive hτ ρ.2 x, glueFun_ne hτ ρ.2 x⟩,
    fun x hx => by
      change glueFun p τ ρ.1 x = _
      unfold glueFun
      rw [dite_eq_left hx]⟩
  left_inv σ := by
    apply Subtype.ext
    ext x
    change glueFun p τ _ x = σ.1 x
    unfold glueFun
    by_cases hx : p x
    · rw [dite_eq_left hx, σ.2.2 x hx]
    · rw [dite_eq_right hx]
      rfl
  right_inv ρ := by
    apply Subtype.ext
    ext x
    change (glueFun p τ ρ.1 x.1) = (ρ.1 x).1
    unfold glueFun
    rw [dite_eq_right x.2]

end Extension

section Count

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The transposition of two distinct points, as a pairing of `{x // x = a ∨ x = b}`. -/
def pairSwap {a b : α} : Equiv.Perm {x // x = a ∨ x = b} :=
  Equiv.swap ⟨a, Or.inl rfl⟩ ⟨b, Or.inr rfl⟩

omit [Fintype α] in
theorem pairSwap_isFPFInv {a b : α} (hab : a ≠ b) : IsFPFInv (pairSwap (a := a) (b := b)) := by
  rintro ⟨x, hx | hx⟩
  · subst hx
    refine ⟨Equiv.swap_apply_self _ _ _, ?_⟩
    unfold pairSwap
    rw [Equiv.swap_apply_left]
    exact fun h => hab (congrArg Subtype.val h).symm
  · subst hx
    refine ⟨Equiv.swap_apply_self _ _ _, ?_⟩
    unfold pairSwap
    rw [Equiv.swap_apply_right]
    exact fun h => hab (congrArg Subtype.val h)

/-- Pairings sending `a` to `b` correspond to pairings of the complement of `{a, b}`. -/
def fixPairEquiv {a b : α} (hab : a ≠ b) :
    {σ : Equiv.Perm α // IsFPFInv σ ∧ σ a = b} ≃
      {ρ : Equiv.Perm {x // ¬ (x = a ∨ x = b)} // IsFPFInv ρ} :=
  (Equiv.subtypeEquivRight fun σ => by
      constructor
      · rintro ⟨hσ, hab'⟩
        refine ⟨hσ, fun x hx => ?_⟩
        rcases hx with rfl | rfl
        · simp [pairSwap, hab']
        · have : σ x = a := by rw [← hab', (hσ a).1]
          simp [pairSwap, this]
      · rintro ⟨hσ, h⟩
        refine ⟨hσ, ?_⟩
        rw [h a (Or.inl rfl)]
        simp [pairSwap]).trans
    (extensionEquiv (fun x => x = a ∨ x = b) pairSwap (pairSwap_isFPFInv hab))

open Classical in
theorem card_fpfInv_eq_sum (a : α) :
    Fintype.card {σ : Equiv.Perm α // IsFPFInv σ} =
      ∑ b : {b // b ≠ a}, Fintype.card {ρ : Equiv.Perm {x // ¬ (x = a ∨ x = b.1)} // IsFPFInv ρ}
        := by
  classical
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr ?_
  refine (Equiv.sigmaFiberEquiv (fun σ : {σ : Equiv.Perm α // IsFPFInv σ} =>
    (⟨σ.1 a, (σ.2 a).2⟩ : {b // b ≠ a}))).symm.trans ?_
  refine Equiv.sigmaCongrRight fun b => ?_
  refine Equiv.trans ?_ (fixPairEquiv b.2.symm)
  exact {
    toFun := fun σ => ⟨σ.1.1, σ.1.2, congrArg Subtype.val σ.2⟩
    invFun := fun σ => ⟨⟨σ.1, σ.2.1⟩, Subtype.ext σ.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem card_compl_pair {a b : α} (hab : b ≠ a) :
    Fintype.card {x // ¬ (x = a ∨ x = b)} = Fintype.card α - 2 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_or_disjoint]
  · simp
  · intro s h1 h2 x hx
    exact hab ((h2 x hx).symm.trans (h1 x hx))

open Classical in
/-- **The number of pairings** of a finite set of size `m` is `pairCount m`, i.e.
`(m - 1)!!` for `m` even and `0` for `m` odd. -/
theorem card_fpfInv : ∀ (m : ℕ) (β : Type*) [Fintype β] [DecidableEq β],
    Fintype.card β = m → Fintype.card {σ : Equiv.Perm β // IsFPFInv σ} = pairCount m
  | 0, β, _, _, h => by
    rw [pairCount_zero]
    have : IsEmpty β := Fintype.card_eq_zero_iff.mp h
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨1, fun x => isEmptyElim x⟩, fun σ => Subtype.ext (Equiv.ext fun x => isEmptyElim x)⟩
  | 1, β, _, _, h => by
    rw [pairCount_one, Fintype.card_eq_zero_iff]
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp h
    refine ⟨fun σ => (σ.2 x).2 ?_⟩
    rw [hx (σ.1 x), hx x]
  | m + 2, β, _, _, h => by
    have : Nonempty β := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a⟩ := this
    rw [card_fpfInv_eq_sum a, pairCount_add_two]
    have hterm : ∀ b : {b // b ≠ a},
        Fintype.card {ρ : Equiv.Perm {x // ¬ (x = a ∨ x = b.1)} // IsFPFInv ρ} = pairCount m :=
      fun b => card_fpfInv m _ (by rw [card_compl_pair b.2, h]; rfl)
    rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_const, Finset.card_univ,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, h, smul_eq_mul]
    rfl

end Count

/-- `#pairings(n, d) = (dn - 1)!!` (or `0` if `dn` is odd). -/
theorem card_pairings (n d : ℕ) : (pairings n d).card = pairCount (n * d) := by
  classical
  rw [← card_fpfInv (n * d) (Fin n × Fin d) (by simp)]
  unfold pairings
  rw [← Fintype.card_subtype]
  rfl

end SharpSingularity
