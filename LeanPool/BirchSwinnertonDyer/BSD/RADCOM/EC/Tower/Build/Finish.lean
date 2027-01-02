/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Bridge
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.WidthRank
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Build.Core
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Build.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Build.FullBridge
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.Build.Laws
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.RankProof
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofCover
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.Cover.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare.Consequences

/-! # Completion of the division tower construction -/

namespace OAI.NumberTheory.BSD.RADCOM.Tower.Construction

public instance existence :
    Tower.Existence := by
  constructor
  intro E
  obtain ⟨T,hE,c,s⟩ := Raw.exists_seeds E
  have hl : T.Levels := levels
  have : T.BasicLaws := basic
  exact ⟨T,hE,laws,hl,full_bridge⟩

end OAI.NumberTheory.BSD.RADCOM.Tower.Construction
