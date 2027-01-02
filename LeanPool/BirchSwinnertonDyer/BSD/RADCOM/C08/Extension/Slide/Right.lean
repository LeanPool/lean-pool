/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Bare
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Slice.TensorDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
Slide tensor with an NL pack.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet
namespace Diag
universe u

section
variable {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D}

/-- The slide tensored on the right with the pack `Q`. -/
def Slide.right (s : Slide F L G) (Q : Pack F L) : Slide F L G where
  host i := s.host i * Q.n i
  clear i := s.clear i * (Q.n i).whole
  slice z i := s.slice z i * (Q.n i).whole
  shadow := s.shadow * Q
  link z := s.link z * Q.b

end

/-- Theorem interface: a showing slide stays showing after tensoring with a pack satisfying `NL`. -/
class RightTheory : Prop where
  shows {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here]
    {G : QGroup} {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L]
    {Φ : CoreAction W G} [Φ.Optimal]
    {s : Slide F L G} {c A B} {Q : Pack F L} :
    s.Shows Φ c A B → Q.NL → (s.right Q).Shows Φ c (A*Q) (fun z => B z * Q.tgt)

end Diag

end OAI.NumberTheory.BSD.RADCOM
