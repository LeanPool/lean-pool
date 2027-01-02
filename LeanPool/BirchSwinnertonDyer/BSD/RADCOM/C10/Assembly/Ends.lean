/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Pairs of endpoints and narrow collection

Ungraded syntax. The "collect" of intervals [lᵢ,hᵢ] has new upper
endpoint H=∩hᵢ and lower endpoint ∑(H∩lᵢ). This is good when grouping in
independent axes; not associative for dependent factors.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- A pair of lower and upper endpoints in `L`. -/
@[ext] structure Ends (L : Type*) where
  /-- The lower endpoint of the pair. -/
  lo : L
  /-- The upper endpoint of the pair. -/
  hi : L

namespace Ends

variable {L M N : Type*}

open scoped Classical in
/-- The endpoint pair obtained by applying `f` to both endpoints. -/
def map (e : Ends L) (f : L → M) : Ends M := ⟨f e.lo, f e.hi⟩

open scoped Classical in
@[simp] theorem map_lo (e : Ends L) (f : L → M) : (e.map f).lo = f e.lo := rfl
open scoped Classical in
@[simp] theorem map_hi (e : Ends L) (f : L → M) : (e.map f).hi = f e.hi := rfl

open scoped Classical in
@[simp] theorem map_id (e : Ends L) : e.map id = e := rfl
open scoped Classical in
theorem map_map (e : Ends L) (f : L → M) (g : M → N) :
    (e.map f).map g = e.map (g ∘ f) := rfl

open scoped Classical in
/-- The property that the endpoint pair is ordered and its upper endpoint is at most `a`. -/
structure Valid [LE L] (e : Ends L) (a : L) : Prop where
  le : e.lo ≤ e.hi
  hi : e.hi ≤ a

open scoped Classical in
/-- Narrow pair, given product. -/
def box [Max N] (e : Ends L) (f : Ends M) (g : L → M → N) : Ends N :=
  ⟨g e.lo f.hi ⊔ g e.hi f.lo, g e.hi f.hi⟩

open scoped Classical in
instance [Max L] [Mul L] : Mul (Ends L) := ⟨fun e f => e.box f (· * ·)⟩

open scoped Classical in
@[simp] theorem box_lo [Max N] (e : Ends L) (f : Ends M) (g : L → M → N) :
    (e.box f g).lo = g e.lo f.hi ⊔ g e.hi f.lo := rfl
open scoped Classical in
@[simp] theorem box_hi [Max N] (e : Ends L) (f : Ends M) (g : L → M → N) :
    (e.box f g).hi = g e.hi f.hi := rfl
open scoped Classical in
@[simp] theorem mul_lo [Max L] [Mul L] (e f : Ends L) :
    (e * f).lo = e.lo * f.hi ⊔ e.hi * f.lo := rfl
open scoped Classical in
@[simp] theorem mul_hi [Max L] [Mul L] (e f : Ends L) :
    (e * f).hi = e.hi * f.hi := rfl

variable [Lattice L] [OrderBot L]

open scoped Classical in
/-- The collection of intervals under `a`: upper endpoint the meet of the upper ends, lower endpoint
the join of the lower ends met with it. -/
def collect (a : L) (s : Finset (Ends L)) : Ends L :=
  let H := (insert a (s.image hi)).inf' (Finset.insert_nonempty ..) id
  ⟨s.sup fun i => H ⊓ i.lo, H⟩

open scoped Classical in
theorem collect_lo (a : L) (s : Finset (Ends L)) :
    (collect a s).lo = s.sup fun i => (collect a s).hi ⊓ i.lo := rfl

open scoped Classical in
theorem le_collect_hi {a b : L} {s : Finset (Ends L)} :
    b ≤ (collect a s).hi ↔ b ≤ a ∧ ∀ e ∈ s, b ≤ e.hi := by
  simp [collect, Finset.le_inf'_iff]

open scoped Classical in
theorem collect_valid (a : L) (s : Finset (Ends L)) : (collect a s).Valid a where
  le := Finset.sup_le fun _ _ => inf_le_left
  hi := (le_collect_hi.mp le_rfl).1

end Ends
end OAI.NumberTheory.BSD.RADCOM.C10
