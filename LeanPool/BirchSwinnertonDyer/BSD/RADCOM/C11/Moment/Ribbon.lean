/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Chart.Defs

/-!
# A category-level incidence diagram

A *ribbon* presents the middle frame in two positive directions (two
epimorphisms from subobjects) and two negative directions (two
monomorphisms to quotients). Every composite through the middle is also
via the ambient objects, by an incidence matrix `c`. All presentations
are tight; the incidence matrices just need to be filtration-preserving
in the later comparison.

The ambient frames are `P` (positive) and `N` (negative). Shape:

* P ← S → Y → Q ← N
  (arrows a, f, g, b respectively)
* P → N (arrow c); bca = gf
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet

/-- An incidence diagram presenting a middle frame by two positive and two negative directions. -/
structure Ribbon (C : Sheet) (F : Type 1) where
  /-- The middle frame of the ribbon. -/
  Y : F
  /-- The two frames presenting the positive directions. -/
  P : Bool → F
  /-- The two frames presenting the negative directions. -/
  N : Bool → F
  /-- The family `S` of two auxiliary frames in the ribbon diagram. -/
  S : Bool → F
  /-- The family `Q` of two auxiliary frames in the ribbon diagram. -/
  Q : Bool → F
  /-- The first family of arrows `a` in the ribbon diagram, one per boolean. -/
  a : Bool → C.Arr
  /-- The family of arrows `f` in the ribbon diagram, one per boolean. -/
  f : Bool → C.Arr
  /-- The family of arrows `g` in the ribbon diagram, one per boolean. -/
  g : Bool → C.Arr
  /-- The family of arrows `b` in the ribbon diagram, one per boolean. -/
  b : Bool → C.Arr
  /-- The arrows `c` in the ribbon diagram, indexed by a pair of booleans. -/
  c : Bool → Bool → C.Arr

namespace Ribbon

variable {C : Sheet} {W : Shell C}

/-- Presentations in a scalar chart. -/
structure Exact (R : Ribbon C W.F) (d : Chart W ℝ) : Prop where
  mono_a (p) : (R.a p).Mono
  epi_f (p) : (R.f p).Epi
  mono_g (n) : (R.g n).Mono
  epi_b (n) : (R.b n).Epi
  tight_a (p) : d.Tight (R.S p) (R.P p) (R.a p)
  tight_f (p) : d.Tight (R.S p) R.Y (R.f p)
  tight_g (n) : d.Tight R.Y (R.Q n) (R.g n)
  tight_b (n) : d.Tight (R.N n) (R.Q n) (R.b n)
  on_c (p n) : R.c p n :ₒ W.η (R.P p) ⟶ W.η (R.N n)
  eq (p n) : R.g n ⊚ R.f p = R.b n ⊚ R.c p n ⊚ R.a p

end Ribbon
end OAI.NumberTheory.BSD.RADCOM.C11.Moment
