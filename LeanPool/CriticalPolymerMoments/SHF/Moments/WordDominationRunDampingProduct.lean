/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalPolymerMoments.SHF.Moments.WordDominationPairRunCCR
public import LeanPool.CriticalPolymerMoments.MomentBounds.CCR25AbsolutePositivity
public import Mathlib.Tactic
import Mathlib.Tactic

/-! # Damping cost for a finite sequence of pair runs -/

@[expose] public section

noncomputable section

namespace Critical2DKPZ.SHF.Moments

open Critical2DKPZ.DeltaBose Critical2DKPZ.MomentBounds Polymer

/-- The undamped contribution of one distinguished collision and its pair renewal run. -/
def collisionWordUndampedPairRunFactor {h : ℕ} (β : ℝ) (α : CollisionPair h)
    (r : ℕ) (z x : LatticeConfiguration h) : ℝ :=
  (if z α.val.1 = z α.val.2 ∧ x α.val.1 = x α.val.2 then (1 : ℝ) else 0) *
    sigmaSq β * Collision.spatialRenewal (sigmaSq β) r
      (x α.val.1 - z α.val.1) *
    (∏ i : Fin h, if i = α.val.1 ∨ i = α.val.2 then (1 : ℝ) else
      Critical2DKPZ.srwKernel r (x i - z i))


end Critical2DKPZ.SHF.Moments

end
