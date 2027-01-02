/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.Pattern
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Realization
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Freshness
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.PrintPower
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Make.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Win.Trial
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.AssemblyTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.FreshProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Freshness.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Carpet.Win.Trial.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.AssemblyTask.Consequences

/-! # Reductions for casting -/

namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

public instance theory :
    Theory where
  cast S h := by
    obtain ⟨U, P, D, pat⟩ := PatternTheory.produce S h
    obtain ⟨W, strict, metric, dense, trimmed, free, compat, ⟨p⟩⟩ := D.printExists S.pos
    obtain ⟨lin⟩ := p.hasLinear
    exact ⟨W, { free := free
                toTiltCompat := Coh.Freshness.tilt (.of_infinite p.place p.coprime) },
      lin, p.place, dense, trimmed, p.scaled, p.weight, p.coprime, p.supply pat⟩

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
