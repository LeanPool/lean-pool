/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Basic -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators

namespace Theorie.Reseaux

/-- An edge-indexed directed network. Parallel edges and loops are allowed. -/
structure Network (V E : Type*) where
  /-- The initial vertex of an indexed edge. -/
  tail : E → V
  /-- The terminal vertex of an indexed edge. -/
  head : E → V

/-- Current on an edge of unit resistance. -/
def Network.current {V E : Type*} (G : Network V E) (u : V → ℝ) (e : E) : ℝ :=
  u (G.tail e) - u (G.head e)

/-- Net outgoing current at a vertex of a network with finitely many edges. -/
noncomputable def Network.divergence {V E : Type*} [Fintype E]
    (G : Network V E) (u : V → ℝ) (v : V) : ℝ := by
  classical
  exact (∑ e : E, if G.tail e = v then G.current u e else 0) -
    ∑ e : E, if G.head e = v then G.current u e else 0

/-- Adding a constant to the potential does not change the current. -/
theorem Network.current_add_const {V E : Type*} (G : Network V E)
    (u : V → ℝ) (c : ℝ) (e : E) :
    G.current (fun v => u v + c) e = G.current u e := by
  unfold Network.current
  ring

end Theorie.Reseaux
