/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Core.InputDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Extension.PadSupply

/-!
# Pad supply for the canonical action

Service. We use computed kernel bounds on the unit-width tape from
`CoreTheory`: choose a good focus F at identity with error δ small.
Let `q` be comass. For desired `b > 0`, translate kernel to frequency
`b/q`; call this code X. Thus translated profile has comass b.
Inside X all regular subcuts have objective (degree plus b times rank)
nonpositive, so call at -b is zero on the prefix. Put at -b is
therefore the negative objective of X, which by degree scaling and
good focus is at most `(b/q) * δ * F.mass ≤ 2bδ`. Rank loss ≤ δ.
At b=0 take full cut.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Theorem interface: every lawful rotor with tapes and scaling has a pad supply. -/
class C08.PadTheory : Prop where
  padSupply {W : Coh} [W.Core] {G : QGroup} (R : Rotor W G)
    [R.Law] [R.HasTapes] [R.action.Scaling] :
    R.action.PadSupply

namespace Rotor
export C08.PadTheory (padSupply)
end Rotor

end OAI.NumberTheory.BSD.RADCOM
