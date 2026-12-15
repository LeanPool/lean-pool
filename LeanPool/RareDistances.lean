/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Main
public import LeanPool.RareDistances.Unordered
public import LeanPool.RareDistances.Erdos132

/-!
# The number of rare distances tends to infinity

Source: url:https://www.erdosproblems.com/132
Authors: Dwij Mehta
Status: verified
Main declarations: `RareDistances.FC.tendsto_minLowMultiplicityDistances`,
  `RareDistances.FC.rare_distances_unbounded`, `RareDistances.FC.two_rare_distances_eventually`
Tags: combinatorial-geometry, distinct-distances, incidence-geometry
MSC: 52C10
-/
