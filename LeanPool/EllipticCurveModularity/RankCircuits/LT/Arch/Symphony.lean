/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Arch.Law
import LeanPool.EllipticCurveModularity.RankCircuits.LT.Arch.Refraction
import LeanPool.EllipticCurveModularity.RankCircuits.LT.Arch.Synchrony

/-!
# Archimedean matching and annihilation laws, proved

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

namespace Arch

instance law : Law where
  match_nonsplit := match_nonsplit
  annihilate _ ac _ _ gf ge _ aux := Chimes.synchronize aux ac gf ge

end Arch
end OAI.NumberTheory.RankCircuits.LT
