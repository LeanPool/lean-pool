/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Choose.Multinomial

/-! # Partitions and registers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open Finset

variable {σ I : Type}

open scoped Classical in
/-- Weak composition. -/
@[ext] structure Parts (I : Type) [Fintype I] (n : ℕ) where
  /-- The natural number assigned to each index, that is, the parts of the weak composition of `n`.
  -/
  val : I → ℕ
  total : ∑ i, val i = n

variable [Fintype I]

namespace Parts

variable {n : ℕ}

open scoped Classical in
instance : CoeFun (Parts I n) (fun _ => I → ℕ) := ⟨val⟩

open scoped Classical in
/-- The equivalence between `Parts I n` and the subtype of functions `I → ℕ` with sum `n`. -/
def subtypeEquiv : Parts I n ≃ {f : I → ℕ // ∑ i, f i = n} :=
  ⟨fun p => ⟨p.val, p.total⟩, fun f => ⟨f.val, f.property⟩, fun _ => rfl, fun _ => rfl⟩

open scoped Classical in
/-- The equivalence from `Sym I n` to `Parts I n` obtained from `Sym.equivNatSumOfFintype`. -/
def symEquiv : Sym I n ≃ Parts I n :=
  (Sym.equivNatSumOfFintype I n).trans subtypeEquiv.symm

open scoped Classical in
instance : Fintype (Parts I n) := Fintype.ofEquiv _ symEquiv

open scoped Classical in
lemma card : Fintype.card (Parts I n) = (Fintype.card I + n - 1).choose n := by
  rw [← Fintype.card_congr symEquiv, Sym.card_sym_eq_choose]

open scoped Classical in
/-- The partition of `n` that assigns `n` to `o` and `0` to every other index. -/
def whole (o : I) (n : ℕ) : Parts I n where
  val i := if o = i then n else 0
  total := by simp

open scoped Classical in
lemma whole_self (o : I) : whole o n o = n := ite_eq_left rfl

open scoped Classical in
lemma whole_ne {o i : I} (h : o ≠ i) : whole o n i = 0 := ite_eq_right h

open scoped Classical in
instance [Nonempty I] : Nonempty (Parts I n) := ⟨whole (Classical.ofNonempty) n⟩

end Parts

open scoped Classical in
/-- Register: assign numbers to slots σ repeated in copies I, with
totals D per slot. -/
abbrev Reg (I : Type) [Fintype I] (D : σ → ℕ) := ∀ s, Parts I (D s)

namespace Reg

variable {D : σ → ℕ}

open scoped Classical in
/-- Multidegree concentrated in one copy. -/
def pure (D : σ → ℕ) (o : I) : Reg I D := fun _ => .whole o _

open scoped Classical in
/-- Row restricted to one copy. -/
def copy (m : Reg I D) (i : I) : σ → ℕ := fun s => m s i

variable [Fintype σ]

open scoped Classical in
/-- Product of multinomial coefficients (valuation will control loss
in averaging). -/
def mult (m : Reg I D) : ℕ := ∏ s, Nat.multinomial univ (m s)

open scoped Classical in
lemma mult_pos (m : Reg I D) : 0 < m.mult := prod_pos fun _ _ => Nat.multinomial_pos ..

open scoped Classical in
/-- Exponents identifying register elements as monomials. -/
def expo (m : Reg I D) : (I × σ) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => m j.2 j.1

open scoped Classical in
@[simp] lemma expo_apply (m : Reg I D) (i : I) (s : σ) : m.expo (i,s) = m s i := by
  simp [expo]

open scoped Classical in
lemma expo_inj : Function.Injective (expo (I := I) (D := D)) := by
  intro a b h
  ext s i
  rw [← expo_apply, ← expo_apply, h]

end Reg
end OAI.NumberTheory.EllipticRank.Apex
