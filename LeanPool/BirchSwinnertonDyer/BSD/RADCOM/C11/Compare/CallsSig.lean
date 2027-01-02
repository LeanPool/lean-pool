/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Compare.CallsDef
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.Bundles

/-!
# From comparison to calls
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
universe u

/-- Task class deducing agreement of calls from a degree comparison with equal top degrees. -/
class CompareCalls : Prop where
  callsAgree
    {L : Type u} [RankLat L] {d h : Deg L ℝ} {vis : Set L} {β c : ℝ}
    (q : d.Compare h vis β c)
    (hb : 0 < β)
    (hd : d.EFin) (hh : h.EBase)
    (hu : UpperSemicontinuousOn d.deg {x | d.Reg x})
    (hv : IsSublattice vis)
    (hle : ∀ x, d.Reg x → x ∈ vis ∧ h.Reg x ∧ d.deg x ≤ h.deg x)
    (ht : d.deg ⊤ = h.deg ⊤) :
      d.CallsAgree h vis

end OAI.NumberTheory.BSD.RADCOM.Deg
