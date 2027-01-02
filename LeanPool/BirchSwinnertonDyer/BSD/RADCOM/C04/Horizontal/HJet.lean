/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Jet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Local.Grid

/-!
# Horizontal packets on diagonal widths

Use `W.hjet` on diagonal widths and axes of the designated color.
`W.hdy` is notation for restriction to dyadic sites.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

open Sheet
variable (W : Coh) [W.Coords] (E : Curve) (a : Color)

/-- Axis jet packet. -/
def hjet (A : HMat ℕ) (i : ℕ) (P : (a.curve E).Point KB) (b : ℝ) : W.G.Cut :=
  W.jet (a.curve E) i (A.diagonal i) P b *
    (W.η.ob (W.horiz E (A - A.diagonal i • HMat.diagId {i}))).full

/-- The horizontal jet packet `W.hjet` restricted to a dyadic point `g`. -/
abbrev hdy (A : HMat ℕ) (i : ℕ) (g : (a.curve E).dyadic) : ℝ → W.G.Cut :=
  W.hjet E a A i g

/-- The specialization at place `p` and depth `h` of the horizontal jet packet at `P` with parameter
`b`. -/
abbrev hjetAt (p : Nat.Primes) (h : ℝ) (A : HMat ℕ) (i : ℕ)
    (P : (a.curve E).Point KB) (b : ℝ) : W.C.Cut :=
  (W.place p).spec h (W.horiz E A) (W.hjet E a A i P b)

/-- The specialized horizontal jet packet at a dyadic point. -/
abbrev hdyAt (p : Nat.Primes) (h : ℝ) (A : HMat ℕ) (i : ℕ)
    (g : (a.curve E).dyadic) : ℝ → W.C.Cut :=
  W.hjetAt E a p h A i g

end OAI.NumberTheory.BSD.RADCOM.Coh
