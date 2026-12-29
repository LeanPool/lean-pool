/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.AtomLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.RankLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PP.Ranks

namespace OAI.NumberTheory.BSD.RADCOM.C10

public class PPTheory : Prop where
  law (s : Kit) [s.AtomLaw] : s.PPLaw
  rank (s : Kit) [s.AtomLaw] [s.RankLaw] : s.PPRank
  ll (s : Kit) [s.AtomLaw] [s.RankLaw] : s.PPLL

end OAI.NumberTheory.BSD.RADCOM.C10
