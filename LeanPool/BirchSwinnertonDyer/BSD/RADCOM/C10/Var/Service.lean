/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Qry.Law
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Stage.Variation
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Rec.WingReturn
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Rec.FreezeLaw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Var.Law

/-! # Recovery and variational services -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

/-- The hypothesis that every lawful kit satisfies positive return and wing return. -/
class ReturnService : Prop where
  pos (s : Kit) [s.Law] : s.PosReturn
  wing (s : Kit) [s.Law] : s.WingReturn

/-- The hypothesis that every lawful kit with first variation satisfies the freeze property. -/
class FreezeService : Prop where
  out (s : Kit) [s.Law] [s.FirstVar] : s.Freeze

/-- The hypothesis that lawful kits with first variation and wing lifts satisfy recovery. -/
class RecoveryService : Prop where
  out (s : Kit) [s.Law] [s.FirstVar] [s.WingLift] : s.Recovery

/-- The hypothesis that lawful kits with cost limits satisfy the endpoint law. -/
class EndpointService : Prop where
  out (s : Kit) [s.Law] [s.CostLimit] : s.EndpointLaw

/-- The hypothesis that lawful kits with first variation and recovery satisfy the variational law.
-/
class VarService : Prop where
  out (s : Kit) [s.Law] [s.FirstVar] [s.Recovery] : s.Var

end OAI.NumberTheory.BSD.RADCOM.C10
