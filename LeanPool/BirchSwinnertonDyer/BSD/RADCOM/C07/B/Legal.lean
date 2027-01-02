/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Rect
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Diag.HullDefs

/-!
# Legal widths

A test is legal when its level is strictly less than the harmonic cap for
each pair it involves, everywhere in the **closed** frequency band. We
use this on diagonal widths, where the ratio of the level to the cap
measures the fraction that could be occupied by that coordinate.

The natural tail of widths for such a test, or an event involving several
tests, is the upward closure of the legal diagonal widths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones

variable {Λ : Type*}

/-- Common axis index for vertical or horizontal axis. -/
def sumAxis : ℕ ⊕ ℕ → ℕ := Sum.elim id id
@[simp] lemma sumAxis_inl (i) : sumAxis (.inl i) = i := rfl
@[simp] lemma sumAxis_inr (i) : sumAxis (.inr i) = i := rfl

/-- On each of its axes the rectangle's depth is less than the corresponding diagonal entry of `A`.
-/
def Rect.Legal (r : Rect Λ) (A : HMat ℕ) : Prop :=
  ∀ i ∈ r.axes, r.d i < A.diagonal (sumAxis i)

/-- The price level stays strictly below the cap of each pair's diagonal widths on the closed band.
-/
def Test.Legal (q : Test) (B : Box) (p : Pairing Λ) (A : HMat ℕ) : Prop :=
  ∀ i ∈ q.s, ∀ t ∈ B.cc, q.price.level t < cap (A.diagonal i) (A.diagonal (p.j i)) t

/-- Box atoms are always legal; a cone atom is legal if its test is. -/
def Atom.Legal (v : Atom) (B : Box) (p : Pairing Λ) (A : HMat ℕ) : Prop :=
  match v with
  | .box _ => True
  | .cone q => q.Legal B p A

/-- Every atom occurring in the event is legal for `A`. -/
def Event.Legal (e : Event) (B : Box) (p : Pairing Λ) (A : HMat ℕ) : Prop :=
  ∀ v ∈ e.vars, v.Legal B p A

/-- The `Pen.dpHull` on `s` of the widths at which the rectangle is legal. -/
abbrev Rect.tail (r : Rect Λ) (s : Finset ℕ) : Set (HMat ℕ) :=
  Pen.dpHull s r.Legal

/-- The `Pen.dpHull` on `s` of the widths at which the event is legal. -/
abbrev Event.tail (e : Event) (s : Finset ℕ) (B : Box) (p : Pairing Λ) : Set (HMat ℕ) :=
  Pen.dpHull s (e.Legal B p)

end OAI.NumberTheory.BSD.RADCOM.Cones
