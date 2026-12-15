/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call35ColoredWick
public import LeanPool.C173.C173Call32StaticSelection

/-! Literal I/A/J covariance selection and identity-quotient semantics. -/

@[expose] public section

namespace C173.Call35

open Lean.Grind

variable {L V R : Type} [CommRing R]

/-- The literal covariance contribution of a chosen color on a site assignment.
Identity is a Kronecker constraint; free is the J factor, with no test. -/
def selectedCov [DecidableEq V] (a : V → V → Bool) (site : L → V)
    (u b c : R) : Color → L → L → R
  | .identity, i, j => if site i = site j then u else 0
  | .adjacency, i, j => if a (site i) (site j) then b else 0
  | .free, _, _ => c

/-- Common scalar factor before any site or graph constraint. -/
def scalarCov (u b c : R) : Color → L → L → R
  | .identity, _, _ => u
  | .adjacency, _, _ => b
  | .free, _, _ => c

/-- The exact feasibility test for one selected factor. -/
def feasibleAtom [DecidableEq V] (a : V → V → Bool) (f : L → V) : Atom L → Bool
  | .mean _ => true
  | .pair .identity i j => decide (f i = f j)
  | .pair .adjacency i j => a (f i) (f j)
  | .pair .free _ _ => true

/-- A literal I/A/J row evaluates to its common scalar weight on precisely
its admissible site assignments, and vanishes on all other assignments. -/
theorem selected_row_factor [DecidableEq V] (a : V → V → Bool) (f : L → V)
    (μ : L → R) (u b c : R) (r : Row L) :
    rowValue μ (selectedCov a f u b c) r =
      if r.all (feasibleAtom a f) then rowValue μ (scalarCov u b c) r else 0 := by
  induction r with
  | nil => rfl
  | cons z zs ih =>
    cases z with
    | mean i =>
      simp only [rowValue, ih, List.all_cons, feasibleAtom, Bool.true_and]
      cases hz : zs.all (feasibleAtom a f) <;> simp <;> grind
    | pair k i j =>
      cases k with
      | identity =>
        by_cases hij : f i = f j <;> cases hz : zs.all (feasibleAtom a f) <;>
          simp [rowValue, selectedCov, scalarCov, feasibleAtom, ih, hij, hz] <;> grind
      | adjacency =>
        cases he : a (f i) (f j) <;> cases hz : zs.all (feasibleAtom a f) <;>
          simp [rowValue, selectedCov, scalarCov, feasibleAtom, ih, he, hz] <;> grind
      | free =>
        cases hz : zs.all (feasibleAtom a f) <;>
          simp [rowValue, selectedCov, scalarCov, feasibleAtom, ih, hz] <;> grind

/-- Checked Boolean-row interpretation. The two relations retain the actual
tuple of endpoints; adjacency is never an injective site-map condition. -/
theorem feasible_row_iff [DecidableEq V] (a : V → V → Bool) (f : L → V) (r : Row L) :
    r.all (feasibleAtom a f) = true ↔
      (∀ i j, Atom.pair .identity i j ∈ r → f i = f j) ∧
      (∀ i j, Atom.pair .adjacency i j ∈ r → a (f i) (f j) = true) := by
  rw [List.all_eq_true]
  constructor
  · intro h
    exact ⟨fun i j hij ↦ of_decide_eq_true (h _ hij), fun i j hij ↦ h _ hij⟩
  · rintro ⟨hI,hA⟩ z hz
    cases z with
    | mean i => rfl
    | pair k i j =>
      cases k with
      | identity => exact decide_eq_true (hI i j hz)
      | adjacency => exact hA i j hz
      | free => rfl

/-- The literal relation selected by identity-colored occurrences. -/
def identityPairs (r : Row L) (i j : L) : Prop := Atom.pair .identity i j ∈ r

/-- Native site maps satisfying all identity and adjacency tests in the row. -/
abbrev RawAssignments (a : V → V → Bool) (r : Row L) :=
  {f : L → V // (∀ i j, identityPairs r i j → f i = f j) ∧
    ∀ i j, Atom.pair .adjacency i j ∈ r → a (f i) (f j) = true}

/-- Maps on the identity quotient carrying the original adjacency tests. -/
abbrev QuotAssignments (a : V → V → Bool) (r : Row L) :=
  {f : Quot (identityPairs r) → V // ∀ i j, Atom.pair .adjacency i j ∈ r →
    a (f (Quot.mk _ i)) (f (Quot.mk _ j)) = true}

/-- Descend an admissible assignment through the identity quotient. -/
def descendAssignment (a : V → V → Bool) (r : Row L)
    (f : RawAssignments a r) : QuotAssignments a r :=
  ⟨Quot.lift f.val (f.property.1), fun i j h ↦ f.property.2 i j h⟩

/-- Pull an admissible quotient assignment back to the original centers. -/
def pullAssignment (a : V → V → Bool) (r : Row L)
    (f : QuotAssignments a r) : RawAssignments a r :=
  ⟨fun i ↦ f.val (Quot.mk _ i), fun _ _ h ↦ congrArg f.val (Quot.sound h), f.property⟩

/-- No raw assignment is lost when quotienting the selected identities. -/
theorem pull_descend_assignment (a : V → V → Bool) (r : Row L) (f : RawAssignments a r) :
    pullAssignment a r (descendAssignment a r f) = f := by
  apply Subtype.ext
  rfl

/-- Every quotient assignment corresponds to one literal assignment.
Repeated adjacency tests remain the same feasibility restriction. -/
theorem descend_pull_assignment (a : V → V → Bool) (r : Row L) (f : QuotAssignments a r) :
    descendAssignment a r (pullAssignment a r f) = f := by
  apply Subtype.ext
  funext x
  induction x using Quot.ind
  rfl

/-- A row with surviving all-six adjacency flags cannot contain a distinct
identity-colored pair. This uses adjacency irreflexivity, not an assumption
of distinct images on general rows. -/
theorem complete_row_no_distinct_identity [DecidableEq V] (a : V → V → Bool)
    (hdiag : ∀ v, a v v = false) (f : Fin 4 → V) (r : Row (Fin 4))
    (hfeas : r.all (feasibleAtom a f) = true)
    (hfull : ∀ i j, i ≠ j → a (f i) (f j) = true) {i j : Fin 4}
    (hij : i ≠ j) : Atom.pair .identity i j ∉ r := by
  intro hi
  exact Call32.complete_forbids_identification a hdiag f hfull hij
    ((feasible_row_iff a f r).1 hfeas |>.1 i j hi)

/-- The fixed n-center occurrence list for the native quartic statistic.
Its center labels are bounded by construction, not by a property of a
chosen assignment of the center variables to physical sites. -/
def quarticCenters (n : Nat) : List (Fin n) :=
  (List.finRange n).flatMap (fun i ↦ List.replicate 4 i)

/-- Following any Wick row of an order below four cannot yield four distinct
quotient centers. The selected colors do not create endpoints. -/
theorem strict_lower_order_no_K4 {n : Nat} (hn : n < 4)
    (center : Fin 4 → Fin n) : ¬ ∀ i j, i ≠ j → center i ≠ center j :=
  fun h ↦ (Nat.not_le_of_gt hn) (Call32.four_slots_require_four center h)

/-- Actual repeated occurrence polynomial with the printed covariance split.
The moment recurrence is an explicit input with mean and covariance exactly
in the original physical site assignments, not in a surrogate graph. -/
theorem static_colored_conditional_moment [DecidableEq V] (a : V → V → Bool)
    (n : Nat) (site : Fin n → V) (m u b c : R) (M : List (Fin n) → R)
    (h0 : M [] = 1)
    (hstep : ∀ i is, M (i :: is) = m * M is +
      ((Call17.chooseOne is).map (fun p ↦
        ((if site i = site p.1 then u else 0) +
          (if a (site i) (site p.1) then b else 0) + c) * M p.2)).sum) :
    M (quarticCenters n) =
      sumRows (fun r ↦ if r.all (feasibleAtom a site) then
        rowValue (fun _ ↦ m) (scalarCov u b c) r else 0)
        (coloredRows (quarticCenters n).length (quarticCenters n)) := by
  rw [← coloredRows_uses_moment (fun _ ↦ m) (selectedCov a site u b c) M h0 hstep]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  exact selected_row_factor a site _ _ _ _ _

end C173.Call35
