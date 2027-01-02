/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.AtomLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.RankLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.PP.Ranks

/-! # The PP theory class -/

namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- The hypothesis that kits with the atom law, and rank law where needed, satisfy `PPLaw`, `PPRank`
and `PPLL`. -/
public class PPTheory : Prop where
  law (s : Kit) [s.AtomLaw] : s.PPLaw
  rank (s : Kit) [s.AtomLaw] [s.RankLaw] : s.PPRank
  ll (s : Kit) [s.AtomLaw] [s.RankLaw] : s.PPLL

end OAI.NumberTheory.BSD.RADCOM.C10
