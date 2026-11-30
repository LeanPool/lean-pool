/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalPolymerMoments.MomentBounds.AiiKDisorderMoment
public import LeanPool.CriticalPolymerMoments.MomentBounds.CCR25FreeOperatorBound
public import LeanPool.CriticalPolymerMoments.MomentBounds.CCR25InteractingOperatorBound
public import LeanPool.CriticalPolymerMoments.SHF.Moments.WordDominationCriticalDampingHorizon
public import LeanPool.CriticalPolymerMoments.Lattice.Basic

/-! # Critical damping and free and interacting operator bounds -/

public section
