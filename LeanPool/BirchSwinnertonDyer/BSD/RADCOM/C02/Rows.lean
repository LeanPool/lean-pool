/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-! # Rows of finite labels and gates between them -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- A family over `ι` of finite nonempty types. -/
structure Rows (ι : Type*) where
  /-- The type at each index. -/
  carrier : ι → Type
  [fin : ∀ i, Fintype (carrier i)]
  [ne : ∀ i, Nonempty (carrier i)]

attribute [instance] Rows.fin Rows.ne

namespace Rows

variable {ι : Type*}

instance : CoeFun (Rows ι) (fun _ => ι → Type) := ⟨carrier⟩

/-- Make a constant row set. -/
abbrev const (ι : Type*) (X : Type) [Fintype X] [Nonempty X] : Rows ι where
  carrier _ := X

/-- The rows with a one-element type at every index. -/
abbrev unit (ι : Type*) : Rows ι := const ι Unit

/-- The indexwise product of rows. -/
abbrev prod (A B : Rows ι) : Rows ι where
  carrier i := A i × B i

/-- The indexwise disjoint sum of rows. -/
abbrev sum (A B : Rows ι) : Rows ι where
  carrier i := A i ⊕ B i

/-- A family of equivalences between the types of two rows. -/
abbrev Gate (A B : Rows ι) := ∀ i, A i ≃ B i

namespace Gate

variable {A B C D : Rows ι}

/-- The identity gate. -/
abbrev refl (A : Rows ι) : A.Gate A := fun _ => .refl _
/-- The inverse gate. -/
abbrev symm (e : A.Gate B) : B.Gate A := fun i => (e i).symm
/-- Composition of gates. -/
abbrev trans (e : A.Gate B) (f : B.Gate C) : A.Gate C := fun i => (e i).trans (f i)

/-- The product of two gates. -/
abbrev prod (e : A.Gate B) (f : C.Gate D) : (A.prod C).Gate (B.prod D) :=
  fun i => .prodCongr (e i) (f i)

/-- The sum of two gates. -/
abbrev sum (e : A.Gate B) (f : C.Gate D) : (A.sum C).Gate (B.sum D) :=
  fun i => .sumCongr (e i) (f i)

/-- The gate exchanging the factors of a product. -/
abbrev swap (A B : Rows ι) : (A.prod B).Gate (B.prod A) := fun _ => .prodComm _ _

/-- The associativity gate for products. -/
abbrev assoc (A B C : Rows ι) : ((A.prod B).prod C).Gate (A.prod (B.prod C)) :=
  fun _ => .prodAssoc _ _ _

/-- The right unit gate for products. -/
abbrev runit (A : Rows ι) : (A.prod (unit ι)).Gate A :=
  fun _ => .prodPUnit _

end Gate

end Rows
end OAI.NumberTheory.BSD.RADCOM
