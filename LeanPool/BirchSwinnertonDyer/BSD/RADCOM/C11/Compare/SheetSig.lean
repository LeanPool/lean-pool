/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Compare
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Graded.Degree

/-!
# Graded comparison on the graded object's cut lattice
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

/-- Task class asserting that a degree comparison passes to the graded object of a filtration on a
sheet. -/
class CompareSheet : Prop where
  gradeFil
    {C : Sheet} [C.Ab] [C.Length] [C.Complete]
    {γ : Type} [Fintype γ] [LinearOrder γ] {f : C.Fil γ}
    {d h : Deg C.Cut ℝ} {vis vis' : Set C.Cut} {β c : ℝ}
    (q : Compare (L := Iic f.base.full) (d.comap Subtype.val) (h.comap Subtype.val)
      (Subtype.val ⁻¹' vis) β c)
    (hb : 0 < β)
    (hc : f.Chain)
    (hd : d.Law) (hh : h.Law)
    (rd : d.Filters f) (rh : h.Filters f)
    (hv : ∀ x, d.Reg x → x ∈ vis)
    (he : ∀ x, d.Reg x → d.deg x = h.deg x)
    (hv' : ∀ x, x ∈ vis' → x ≤ f.gr.full →
      f.stack.box (fun i => (f.stack.pr i).map x) = x ∧ ∀ i, f.pull i x ∈ vis)
    (s : γ → ℝ) :
      Compare (L := Iic f.gr.full)
        ((d.gradeFil f s).comap Subtype.val)
        ((h.gradeFil f s).comap Subtype.val)
        (Subtype.val ⁻¹' vis') β
        (c + (1-β) * ∑ i, (2 * s i * (d.deg (f.hi i) - d.deg (f.lo i))
          + s i ^ 2 * (len (f.hi i) - len (f.lo i))))

end OAI.NumberTheory.BSD.RADCOM.Deg
