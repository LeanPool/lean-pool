/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Interval
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.World.Compare

/-!
# Agreement and interval calls between vertical and horizontal
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Set
variable {L : Type*} [RankLat L]

/-- `d`-regular implies `h`-regular of same degree, and on such intervals
the calls for `d` agree with those of `h` restricted to visible cuts.
Both relative and absolute units. -/
structure CallsAgree (d h : Deg L ℝ) (vis : Set L) : Prop where
  reg {x} : d.Reg x → h.Reg x
  deg {x} : d.Reg x → d.deg x = h.deg x
  interval {a b} (ha : d.Reg a) (hb : d.Reg b) (hab : a ≤ b) :
    letI : Fact (a ≤ b) := ⟨hab⟩
    (d.interval a b).H = ((h.restrict (· ∈ vis)).interval a b).H
  absolute {a b} (ha : d.Reg a) (hb : d.Reg b) (hab : a ≤ b) :
    (d.restrict (· ∈ Icc a b)).H =
      ((h.restrict (· ∈ vis)).restrict (· ∈ Icc a b)).H

end OAI.NumberTheory.BSD.RADCOM.Deg
