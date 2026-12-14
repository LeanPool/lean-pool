/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.OnePoint.BlockRatioOriginalLawMomentBounds
public import LeanPool.CriticalKPZ.OnePoint.BlockRatioCorrectorMean


/-! # Good-set and corrector-mean estimates -/

open EhrhardGaussian


@[expose] public section
