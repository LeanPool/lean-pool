/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Pattern
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FinCases

/-! A marked base is an injection of the nine base labels together with a new
vertex. A bad mark has too many extensions with the very same colour vector. -/

@[expose] public section

noncomputable section
open Finset
namespace Apex

open scoped Classical in
/-- The three edges of the loose triangle in order, on its nine labelled vertices. -/
def row : Fin 3 → Finset (Fin 9) := ![{0, 1, 3, 4}, {0, 2, 5, 6}, {1, 2, 7, 8}]

open scoped Classical in
theorem row_mem (i : Fin 3) : row i ∈ triangle := by revert i; decide +kernel
open scoped Classical in
theorem row_card (i : Fin 3) : (row i).card = 4 := by revert i; decide +kernel

variable {n : ℕ} {K : Type}

open scoped Classical in
/-- Assignment of a colour to each finite subset of host vertices. -/
abbrev Colouring (n : ℕ) (K : Type) := Finset (Fin n) → K

open scoped Classical in
/-- The three edge colours seen by adjoining an apex to an embedded loose triangle. -/
def colours (χ : Colouring n K) (f : Fin 9 ↪ Fin n) (a : Fin n) (i : Fin 3) : K :=
  χ (insert a ((row i).image f))

open scoped Classical in
/-- An apex lies outside the image of the embedded base triangle. -/
def outside (f : Fin 9 ↪ Fin n) (a : Fin n) : Prop := ∀ i, f i ≠ a

open scoped Classical in
/-- Outside vertices whose incidence with the fixed triangle has the prescribed colours. -/
def copiesOf (χ : Colouring n K) (f : Fin 9 ↪ Fin n) (c : Fin 3 → K) : Finset (Fin n) :=
  univ.filter fun a => outside f a ∧ colours χ f a = c

open scoped Classical in
/-- An embedded loose triangle together with a candidate apex. -/
abbrev Mark (n : ℕ) := (Fin 9 ↪ Fin n) × Fin n

open scoped Classical in
/-- The candidate is outside and belongs to a colour class of size greater than 3375. -/
def bad (χ : Colouring n K) (p : Mark n) : Prop :=
  outside p.1 p.2 ∧ 3375 < (copiesOf χ p.1 (colours χ p.1 p.2)).card

open scoped Classical in
/-- The finite set of marks that require edge deletion. -/
def badMarks (χ : Colouring n K) : Finset (Mark n) :=
  univ.filter (bad χ)

open scoped Classical in
/-- The first of the three edges associated with a marked candidate apex. -/
def markEdge (p : Mark n) : Finset (Fin n) := insert p.2 ((row 0).image p.1)

open scoped Classical in
/-- The complete five-uniform host with all marked edges removed. -/
def clean (χ : Colouring n K) : Host n :=
  powersetCard 5 univ \ (badMarks χ).image markEdge

end Apex
