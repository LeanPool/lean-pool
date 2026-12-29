/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Service
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.State
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Blocks
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Rounds
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Exit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.Optimize
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Transfer.PromotionProof

/-! # Consequences of `Exit`, `Optimize`, `Promotion` -/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

public instance by_rounds : Service where
  lift := by
    intro T _ _ W _ _ _ _ _ _ P _ E K D q good sep q_ok _ _ hc
    obtain ⟨b,-,hs⟩ := Blocks.covering hc
    obtain ⟨_,promo⟩ := Promotion.promote T b good sep
    obtain ⟨_,_,full,hybrid⟩ := Optimize.optimize good promo q_ok
    exact Exit.exit good full hybrid hs

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
