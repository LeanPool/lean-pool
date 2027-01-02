/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.StarLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.RankLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.KernelLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Actual.AtomLaw

/-! # The combined law of a kit -/

namespace OAI.NumberTheory.BSD.RADCOM.C10.Kit

/-- A kit satisfying the atom, rank, kernel, PP and star laws together. -/
public class Law (s : Kit) : Prop where
  toAtomLaw : AtomLaw s
  toRankLaw : RankLaw s
  toKernelLaw : KernelLaw s
  toPPLaw : PPLaw s
  toPPRank : PPRank s
  toPPLL : PPLL s
  toStarLaw : StarLaw s

attribute [instance 100] Law.toAtomLaw
attribute [instance 100] Law.toRankLaw
attribute [instance 100] Law.toKernelLaw
attribute [instance 100] Law.toPPLaw
attribute [instance 100] Law.toPPRank
attribute [instance 100] Law.toPPLL
attribute [instance 100] Law.toStarLaw

end OAI.NumberTheory.BSD.RADCOM.C10.Kit
