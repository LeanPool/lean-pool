/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Batch
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Lens
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! Cursor quadratures from a lens by cells and stacks. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

/-- The hypothesis that a lens and a program yield a batch of quadrature rows. -/
class MakeBatch : Prop where
  make
    {W V D : Coh} [W.Here] [V.Here] [D.Here]
    {κ : Type} {U : Ultrafilter κ} [FreeUl U]
    {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L]
    {G : QGroup} {ρ : CoreAction W G} [ρ.Optimal] {N : Rig F L ρ}
    {s : Kit} [s.Law]
    {Φ : s.N.Map D.G} [Φ.Total] [Φ.PP] [Φ.Sym] [Φ.LengthPreserving]
    {ext : Φ.Link → Pack F L}
    (lens : Lens ext N) (Ω : Samples) (g : Prog s Ω) :
    Nonempty (Batch ext N g)

end OAI.NumberTheory.BSD.RADCOM.C10
