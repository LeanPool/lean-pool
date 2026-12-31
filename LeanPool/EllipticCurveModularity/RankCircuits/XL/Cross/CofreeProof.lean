/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.CofreeAPI
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Ihara
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Cross.CofreeLaws
import LeanPool.EllipticCurveModularity.RankCircuits.XL.Cross.Seen

/-! # Proof of the cofreeness property -/

public section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto

instance cofree : Cofree where
  laws := by
    intro p odd t d
    have hp : 3 ≤ p.val := by
      have := p.property.two_le
      obtain ⟨_,_⟩ := odd
      omega
    have := width
    have := ihara
    obtain ⟨C⟩ := exists_columns hp d
    exact C.cofree_laws d

end OAI.NumberTheory.RankCircuits.XL.Cross
