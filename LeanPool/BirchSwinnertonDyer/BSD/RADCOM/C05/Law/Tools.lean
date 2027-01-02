/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.EI.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.Width

/-! # Tool statements for the two laws -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open OAI.NumberTheory.HeckeWeil.AR Energy

universe u

/-- Geometry inputs for extracting the regular-cut chain, from the
width and EI APIs. -/
class Tools : Prop where
  width_nonneg {L : Type u} [RankLat L] {ι : Type} [Fintype ι]
    (b : OAI.NumberTheory.ShaFiniteness.Blocks L ι) (x : OAI.NumberTheory.ShaFiniteness.F L) (s :
      ι → ℝ) : 0 ≤ b.width x s
  opt {B : Blocks} {v : Dims B} {L : Type u} [RankLat L]
    {d : Deg L (Form v)} {e : Euler v} (h : d.EIGood e)
    (k : B) : Continuous fun x => (d.test (Form.sq v k x)).opt

end OAI.NumberTheory.BSD.RADCOM.C05.Law
