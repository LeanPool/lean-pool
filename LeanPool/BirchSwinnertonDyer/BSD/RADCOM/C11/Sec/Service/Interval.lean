/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Degree.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Defs

/-! # Interval call bounds for sections -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet C11EC AG AG.Space OAI.NumberTheory.HeckeWeil.AR

/-- Theorem interface for a bound on calls over an interval `X ≤ Y` of regular cuts of the grid
degree. -/
class SectionInterval : Prop where
  call_bound
    {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Ab]
    {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (g : Grid V I Λ) (A : Atlas I Λ)
    {X Y : C.Cut} (le : X ≤ Y) (hx : (g.d A).Reg X) (hy : (g.d A).Reg Y)
    (x : I → ℤ) (a : I → Γ) {H : Line M} {h} (hH : IsTwist H h)
    (S : Finset Γ)
    (m : ℝ) (hm : 0 < m) (y : I → ℝ) (ex : ∀ i, (x i : ℝ) = m * y i)
    (t : ℝ) (ht : m^2 * t ≤ S.card - (h : ℝ)) :
    let s := g.curve A x a H
    len (s.through Y ⊓ s.via S X) - len (s.through X) ≤
      m^2 * (((g.d A).test ((1 : Beta).sq y)).interval X Y).H t +
        2 * (len Y - len X)

end OAI.NumberTheory.BSD.RADCOM.C11
