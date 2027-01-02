/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Gray
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Result
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Ladder
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Drop.Grow
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Garden
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Harvest
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Plot.Bound
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Raise.Optimal

/-! # Consequences of `Transfer` -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge
open OAI.NumberTheory.HeckeWeil.G C02

instance provideEnlargeAPI :
    EnlargeAPI where
  enlarge h := by
    obtain ⟨k, hs, hr⟩ := Raising.fixed h
    obtain ⟨p⟩ := Planting.plant h hs
    obtain ⟨g, hf, hseed⟩ := Combining.combine k p.D p.seed p.fixed p.capped
    obtain ⟨s, recipes⟩ := Assignment.build h.center h.tight h.win h.fuse g
    exact Transfer.extend h hr p g hf hseed s recipes

end OAI.NumberTheory.BSD.RADCOM.Enlarge
