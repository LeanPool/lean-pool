/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import Mathlib.Logic.Equiv.Fintype
public import LeanPool.EffectiveBGT.Translation

/-! # Actions and finite partial products in approximate groups -/

@[expose] public section
namespace BGT.Local
variable {G : Type} {L : Local G} {K : Budget} {A : Finset G}
open Classical in
/-- The carrier of the seventy-second local power of the generating set. -/
abbrev Window (L : Local G) (A : Finset G) := {x // x ∈ L.power A 72}

open Classical in
/-- A permutation that agrees with left multiplication on the sixtieth local power. -/
def Extends (g : G) (σ : Equiv.Perm (Window L A)) : Prop :=
  ∀ x : Window L A, x.val ∈ L.power A 60 → L.mul g x.val (σ x).val

variable (h : L.Covered K A)
include h

open Classical in
theorem pad {m n : ℕ} {x : G} (hx : x ∈ L.power A m) (le : m ≤ n) (hn : n ≤ 200) :
    x ∈ L.power A n := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero le] using hx
  | succ n ih =>
    by_cases eq : m = n + 1
    · rwa [← eq]
    exact joined h (ih (by omega) (by omega)) (letter h.1.1 h) hn (L.right _)

open Classical in
theorem cancel_shift {g x y : G} (hg : g ∈ L.power A 12)
    (hy : y ∈ L.power A 72) (p : L.mul g x y) : L.mul (L.inv g) y x := by
  obtain ⟨z, _, q⟩ := join h (inverse_power h hg (by decide)) hy (by decide)
  rwa [L.assoc (L.leftInv g) p (L.left _) q]

open Classical in
theorem extend_shift [Finite (Window L A)] {g : G} (hg : g ∈ L.power A 12) :
    ∃ σ : Equiv.Perm (Window L A), Extends g σ := by
  let _ : Fintype (Window L A) := Fintype.ofFinite _
  let p : Window L A → Prop := fun x => x.val ∈ L.power A 60
  have ex : ∀ x : Subtype p, ∃ y : Window L A, L.mul g x.val.val y.val := by
    intro x
    obtain ⟨z, hz, m⟩ := join h hg x.property (by decide)
    exact ⟨⟨z, pad h hz (by decide) (by decide)⟩, m⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y e
    have a := cancel_shift h hg (f x).property (hf x)
    rw [e] at a
    exact Subtype.ext (Subtype.ext (L.unique a (cancel_shift h hg (f y).property (hf y))))
  let e := Equiv.ofInjective f inj
  refine ⟨e.extendSubtype,?_⟩
  intro x hx
  rw [e.extendSubtype_apply_of_mem x hx]
  exact hf ⟨x, hx⟩

open Classical in
theorem back_active {g : G} {σ : Equiv.Perm (Window L A)}
    (hg : g ∈ L.power A 12) (ext : Extends g σ)
    {x : Window L A} (hx : (σ x).val ∈ L.power A 36) : x.val ∈ L.power A 60 := by
  obtain ⟨z, hz, q⟩ := join h (inverse_power h hg (by decide)) hx (by decide)
  let y : Window L A := ⟨z, pad h hz (by decide) (by decide)⟩
  have m := ext y (pad h hz (by decide) (by decide))
  have e : σ x = σ y := Subtype.ext (L.assoc (L.rightInv g) q (L.left _) m)
  rw [σ.injective e]
  exact pad h hz (by decide) (by decide)

open Classical in
theorem edge_shift {g : G} {σ : Equiv.Perm (Window L A)}
    (hg : g ∈ L.power A 12) (ext : Extends g σ) (x y : Window L A)
    (hx : (σ x).val ∈ L.power A 36) (hy : y.val ∈ L.power A 36) :
    L.Edge A x y ↔ L.Edge A (σ x) (σ y) := by
  have px := ext x (back_active h hg ext hx)
  have py := ext y (pad h hy (by decide) (by decide))
  constructor
  · rintro ⟨b, hb, m⟩
    obtain ⟨z, _, q⟩ := join h (σ x).property (letter hb h) (by decide)
    exact ⟨b, hb, L.assoc px m q py ▸ q⟩
  · rintro ⟨b, hb, m⟩
    obtain ⟨z, _, q⟩ := join h x.property (letter hb h) (by decide)
    have a := cancel_shift h hg (σ x).property px
    have c := cancel_shift h hg (σ y).property py
    exact ⟨b, hb, L.assoc a m q c ▸ q⟩
end BGT.Local
