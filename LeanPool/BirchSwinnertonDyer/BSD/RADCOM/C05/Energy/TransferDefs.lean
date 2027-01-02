/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.DegDefs
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Maps

/-!
# Exact transfer of degrees by an embedding up to scaling

`d.Transfer e c f`: the map `f` of rank lattices is an embedding up
to scaling (`OAI.NumberTheory.ShaFiniteness.Embed`) by positive `c`; identifies the regular
cuts, with no extra regular cuts on the target; degrees are scaled
likewise by `c`.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
variable {L M V : Type*} [RankLat L] [RankLat M] [SMul ℝ V]

/-- An embedding `f` up to scaling by `c > 0` that preserves and exhausts regular cuts and
multiplies degrees by `c`. -/
structure Transfer (d : Deg L V) (e : Deg M V) (c : ℝ) (f : L → M) : Prop extends
    Embed c f where
  pos : 0 < c
  iff (x : L) : e.Reg (f x) ↔ d.Reg x
  deg {x : L} : d.Reg x → e.deg (f x) = c • d.deg x
  range {y : M} : e.Reg y → y ∈ Set.range f

end OAI.NumberTheory.BSD.RADCOM.Deg
