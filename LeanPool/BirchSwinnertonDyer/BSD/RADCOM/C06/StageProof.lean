/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Stage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Paired.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Theory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.InputTask
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.NTheory
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.Seed
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.NeutralScale
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Coupling.InputProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Paired.Proof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Close
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Rounds
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.SeedProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Hub.Sat.NProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Orientation.Theory.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Rounds.Consequences

/-! # Proof of the stage construction -/

namespace OAI.NumberTheory.BSD.RADCOM.C06

public instance stage :
    Stage where
  build T _ _ _ W P _ _ _ _ _ _ _ sep input := by
    obtain ⟨_, sep⟩ := sep
    have := C05.CouplingInputTheory.input T
    have := Coh.NSatTheory.sat W
    have := SplittingTheory.splitting W
    constructor
    · apply Ori.Orientation.tests
      refine Paired.Theory.seed T W P (fun h => (input h).1) ?_
      intro h y _ hy
      obtain ⟨good, K, q, hK, hq⟩ := input h
      obtain ⟨a,m,f,mk⟩ := Transfer.Service.lift T good sep hq .M y hy
      exact ⟨K,a.vmark y m,hK, f.vmark_strong mk⟩
    · obtain ⟨good, K, q, hK, hq⟩ := input .E
      exact ⟨K,hK,fun s _ => Transfer.Service.lift T good sep hq .E s⟩

end OAI.NumberTheory.BSD.RADCOM.C06
