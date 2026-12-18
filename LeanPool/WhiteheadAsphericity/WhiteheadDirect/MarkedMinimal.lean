/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.PolygonalRules
public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CellEuler

/-!
# The contradiction for a minimal polygonal map

The lower and upper bounds count the same source darts in the union
of the closed faces. The Euler inequality on that union is strict.
-/
@[expose] public section

open Set Topology CyclicTowers.Topology CyclicTowers.Counting
namespace WhiteheadDirect
universe u

theorem Model.Marked.null {m : Model.{u}} (mark : m.Marked) (coef : Coefficients)
    (z : m.NoZ) : m.f.Nullhomotopic := by
  by_contra ess
  obtain ⟨n, hn, opt⟩ := exists_optimal Model.counterexamples.{u} ⟨m, mark, z, ess⟩
    Model.complexity Model.height (fun n _ => valid_profile n.X)
  obtain ⟨⟨P⟩, z, ess⟩ := hn
  have cut := P.noCut z ess opt
  exact n.X.counting_contradiction n.W n.back (Model.Polygon.turns_of_noCut cut)
    n.bound (P.noBalanced z ess opt coef) cut (P.noSplit z ess opt) (P.euler_positive ess z)

end WhiteheadDirect
