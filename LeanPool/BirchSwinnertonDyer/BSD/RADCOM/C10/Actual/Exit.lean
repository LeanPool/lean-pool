/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.AtomLaw

/-! # Exit arrows and interval changes for atom boards -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit
open Sheet

variable (s : Kit) {I : Type} [Fintype I]

open scoped Classical in
/-- The plates of all pins except `j`. -/
def plateErase (P : Pins I) (c : P.J ↪ Shade) (j : P.J) : s.N.Ob :=
  s.plateOn P c (Finset.univ.filter (· ≠ j))

open scoped Classical in
/-- The trays of all indices of `A` except `k`. -/
def trayErase (A : Atom I) (k : A.K) : s.N.Ob :=
  s.trayOn A (Finset.univ.filter (· ≠ k))

open scoped Classical in
/-- The board of `A` with the tray at index `k` removed. -/
def restInd (t : I ↪ ℕ) (A : Atom I) (k : A.K) : s.N.Ob :=
  s.anc t * (s.plate A.spr A.tint * s.trayErase A k)

open scoped Classical in
/-- The board of `A` with the plate at pin `j` removed. -/
def restSpr (t : I ↪ ℕ) (A : Atom I) (j : A.spr.J) : s.N.Ob :=
  s.anc t * (s.plateErase A.spr A.tint j * s.tray A)

open scoped Classical in
/-- The projection of index tray `k` to the window `[l, r]`, tensored with the identity on the rest
of the board. -/
def exitInd (t : I ↪ ℕ) (A : Atom I) (k : A.K) (l r : ℝ) : s.N.Arr :=
  s.project (A.ind k) (A.ink k) l r * (s.restInd t A k).id

open scoped Classical in
/-- The exit arrow of pin plate `j` from parameter `1` to `r`, tensored with the identity on the
rest of the board. -/
def exitSpr (t : I ↪ ℕ) (A : Atom I) (j : A.spr.J) (r : ℝ) : s.N.Arr :=
  s.exit (.spr (A.tint j)) (s.sprPlug A.spr j 1) (s.sprPlug A.spr j r) * (s.restSpr t A j).id

open scoped Classical in
/-- The exit arrow at position `k` from the index plug with window `(l, r)` to that with `(l', r')`.
-/
def between (v : Ind I) (k : ℕ) (l r l' r' : ℝ) : s.N.Arr :=
  s.exit (.ind k) (s.indPlug v l r) (s.indPlug v l' r')

open scoped Classical in
/-- The tensor over all indices of `A` of the exit arrows from windows `(l, r)` to `(l', r')`. -/
def trayBetween (A : Atom I) (l r l' r' : A.K → ℝ) : s.N.Arr :=
  Finset.univ.ten fun k => s.between (A.ind k) (A.ink k) (l k) (r k) (l' k) (r' k)

open scoped Classical in
/-- The tensor over all pins of the exit arrows from parameters `r` to `r'`. -/
def pinBetween (P : Pins I) (c : P.J ↪ Shade) (r r' : P.J → ℝ) : s.N.Arr :=
  Finset.univ.ten fun j =>
    s.exit (.spr (c j)) (s.sprPlug P j (r j)) (s.sprPlug P j (r' j))

open scoped Classical in
/-- The tensor of retaggings moving the windowed index trays of `A` to the positions `d'`. -/
def trayWindowsRetag (A : Atom I) (d' : A.K ↪ ℕ) (l r : A.K → ℝ) : s.N.Arr :=
  Finset.univ.ten fun k =>
    s.retag (.ind (A.ink k)) (.ind (d' k)) (s.indPlug (A.ind k) (l k) (r k))

open scoped Classical in
/-- The tensor of retaggings moving the pin plates with parameters `r` from shades `c` to `c'`. -/
def pinWindowsRetag (P : Pins I) (c c' : P.J ↪ Shade) (r : P.J → ℝ) : s.N.Arr :=
  Finset.univ.ten fun j => s.retag (.spr (c j)) (.spr (c' j)) (s.sprPlug P j (r j))

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
