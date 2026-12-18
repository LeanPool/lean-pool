/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified by Lean Pool contributors in December 2026.
module

public import LeanPool.OneRelatorDerivedSeries.Solution
meta import LeanPoolLinters.Challenge

/-! # A counterexample to the one-relator derived-series conjecture -/

challenge_pair

open LNB2501C273

public theorem derived_series_counterexample :
    ¬ DerivedSeriesConjecture :=
  LNB2501C273.not_derivedSeriesConjecture
