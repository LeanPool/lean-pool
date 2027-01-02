/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.PadSupply
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Section.OptimalDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.Diag.Bare
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-! # Neutral padding packs -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Filter

universe u

section
variable {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here]
variable {F : W.Strong V} {L : Joint U V D} {G : QGroup}

/-- A pack of pads: unit ranks and, after every nonnegative shift, a showing seed with neutral
targets. -/
structure Pads (Φ : CoreAction W G) (P : Pack F L) : Prop where
  nl : P.NL
  term_rank : ∀ᶠ i in U, W.r (P.n i) = 1
  rank : D.r P.tgt = 1
  at_shift (c : ι → ℝ) (nn : ∀ i, 0 ≤ c i) :
    ∃ B p, Seed.Shows p Φ c P B ∧ ∀ z, D.Neutral (B z)

end

/-- Theorem interface: a pad supply for the action yields a pack of pads. -/
class PadTheory : Prop where
  exists_pads {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here]
    (F : W.Strong V) (L : Joint U V D)
    {G : QGroup} (Φ : CoreAction W G) [Φ.Optimal] (supply : Φ.PadSupply) :
    ∃ P : Pack F L, Pads Φ P

end OAI.NumberTheory.BSD.RADCOM.Diag
