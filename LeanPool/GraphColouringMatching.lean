/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.GraphColouringMatching.Basic
public import LeanPool.GraphColouringMatching.Cardinal
public import LeanPool.GraphColouringMatching.Finite

/-!
# Line-graph colourings and matching decompositions

Source: url:https://github.com/jtraverso/lean-pool/tree/4c1fddb73f9891afc2186f8f11066ea2a08fe4fc/LeanPool/GraphColouringMatching
Authors: Juan Pablo Traverso Gianini
Status: verified
Main declarations: `SimpleGraph.lineGraphColoringEquivMatchingDecomposition`,
  `SimpleGraph.MatchingDecomposition.matchingDecomposition_lineGraphColoring`,
  `SimpleGraph.Coloring.lineGraphColoring_matchingDecomposition`
Tags: graph-theory, line-graphs, edge-colouring, matchings
MSC: 05C15, 05C70
-/
