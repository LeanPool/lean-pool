/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jean-Charles Gouleau
-/
module

public import LeanPool.BellmanForest.Basic
public import LeanPool.BellmanForest.Bounds
public import LeanPool.BellmanForest.Chord.FreeChord
public import LeanPool.BellmanForest.Chord.Neighbourhood
public import LeanPool.BellmanForest.Chord.TwoSegments
public import LeanPool.BellmanForest.Gibbs
public import LeanPool.BellmanForest.RotationTree
public import LeanPool.BellmanForest.Standard.Alternation
public import LeanPool.BellmanForest.Standard.Deque

/-!
# Gibbs’ conjecture for Bellman’s lost-in-a-forest problem

Source: doi:10.5281/zenodo.25036898, url:https://github.com/specialjcg/bellman-lost-in-forest/tree/f4798e0b525985c6daa18ff7d2bce24afdfb82c8
Authors: Jean-Charles Gouleau
Status: verified
Main declarations: `BellmanForest.bellmanConstant_eq_two`, `BellmanForest.escapeLength_two`
Tags: convex geometry, optimal paths, support points
MSC: 52A10, 49Q10
-/
