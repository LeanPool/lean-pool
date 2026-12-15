/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Tactic.TypeStar

/-!
# Colour classes of pulled-back edge labellings

Pulling an edge labelling of a complete graph back along a vertex embedding and then taking one
colour class gives the pullback (`SimpleGraph.comap`) of that colour class.

## Main declarations

* `SimpleGraph.TopEdgeLabeling.labelGraph_pullback`
-/

public section

namespace SimpleGraph.TopEdgeLabeling

variable {U V K : Type*}

/-- **Colour classes commute with pullback.** The colour-`k` graph of the labelling pulled back
along `f` is the pullback along `f` of the colour-`k` graph. -/
theorem labelGraph_pullback (C : TopEdgeLabeling V K) (f : U ↪ V) (k : K) :
    (C.pullback f).labelGraph k = (C.labelGraph k).comap f := by
  ext x y
  simp only [comap_adj, EdgeLabeling.labelGraph_adj, top_adj, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]
  exact Iff.rfl

end SimpleGraph.TopEdgeLabeling
