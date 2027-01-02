/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Jet.Chart

/-!
# Splitting compatibility of pairs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

variable {L : Type*} [Lattice L] [OrderBot L]

/-- Pair of disjoint cuts spanning a fixed cut. -/
structure Duo (z : L) where
  /-- The first cut of the disjoint pair. -/
  l : L
  /-- The second cut of the disjoint pair. -/
  r : L
  disj : Disjoint l r
  total : l ⊔ r = z

namespace Duo
variable {z : L}

/-- Two pairs split each other (one direction suffices). -/
def Fits (a b : Duo z) : Prop :=
  Split a.l a.r b.l ∧ Split a.l a.r b.r

/-- The splitting with its left and right parts exchanged. -/
def swap (a : Duo z) : Duo z :=
  ⟨a.r, a.l, a.disj.symm, (sup_comm ..).trans a.total⟩

lemma l_le (a : Duo z) : a.l ≤ z := le_sup_left.trans_eq a.total
lemma r_le (a : Duo z) : a.r ≤ z := le_sup_right.trans_eq a.total

variable [IsModularLattice L] {a b : Duo z}

lemma fits_of_nested (hl : a.l ≤ b.l) (hr : b.r ≤ a.r) : a.Fits b :=
  ⟨.above hl (b.l_le.trans a.total.ge), .right hr⟩

lemma Fits.reverse_left (h : a.Fits b) : Split b.l b.r a.l := by
  rw [Split, inf_comm a.l, inf_comm a.l, ← h.1.proj_sup h.2 a.disj, b.total]
  exact le_inf a.l_le le_rfl

lemma Fits.symm (h : a.Fits b) : b.Fits a :=
  ⟨h.reverse_left, Fits.reverse_left (a := a.swap) ⟨h.1.symm, h.2.symm⟩⟩

end Duo

end OAI.NumberTheory.BSD.RADCOM.Jet
