/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

/-! Finite graphs, strong edge-colourings and the deletion potential in draft v3. -/

@[expose] public section

namespace EN

open scoped BigOperators

universe u v

variable {V : Type u}

/-- Section 1. An edge is an element of the edge set of the simple graph,
so its pair of endpoints is unordered. -/
abbrev Edge (G : SimpleGraph V) := ↥G.edgeSet

/-- Section 1. Two distinct edges conflict if some endpoints coincide or are adjacent. -/
def Conflict (G : SimpleGraph V) (e f : Edge G) : Prop :=
  e ≠ f ∧ ∃ x ∈ e.val, ∃ y ∈ f.val, x = y ∨ G.Adj x y

/-- Section 1. Each colour class of a strong edge-colouring is an induced matching. -/
def IsStrongEdgeColouring {C : Type v} (G : SimpleGraph V) (c : Edge G → C) : Prop :=
  ∀ e f, Conflict G e f → c e ≠ c f

/-- Theorem 1.2. The threshold is uniform over all finite simple graphs.
Division in the palette size is natural-number division. -/
def ErdosNesetrilLarge : Prop :=
  ∃ Δ₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let Δ := G.maxDegree
    Δ₀ ≤ Δ → ∃ c : Edge G → Fin (Δ ^ 2 + (Δ / 2) ^ 2), IsStrongEdgeColouring G c

variable [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Section 1, notation for a weighted host. The squared weight sum is taken
over unordered edges, each counted once. -/
def W₂ {R : Type v} [CommSemiring R] (w : Edge H → R) : R :=
  ∑ e, w e ^ 2

/-- Section 2. For an edge with endpoints u and v this is
2 − (d_H(u) + d_H(v)) / D. -/
noncomputable def edgeSlack (D : ℕ) (f : Edge H) : ℝ :=
  2 - (∑ u ∈ f.val.toFinset, (H.degree u : ℝ)) / (D : ℝ)

/-- Section 2. The polynomial Φ in the deletion potential. -/
noncomputable def Φ (s : ℝ) : ℝ := 2 + s + 2 * s ^ 2

/-- Section 2. The potential P_H(w) at the fixed degree bound D. -/
noncomputable def potential (D : ℕ) (w : Edge H → ℝ) : ℝ :=
  ∑ f, w f * Φ (edgeSlack H D f)

/-- Section 2. For e = xy the vertices deleted are N_H(x) ∪ N_H(y). -/
def deletionSet (e : Edge H) : Finset V :=
  e.val.toFinset.biUnion (fun v => H.neighborFinset v)

/-- Section 2. The loss L_H(e; w) uses degrees in the surviving induced graph,
the original bound D, and the restriction of w along the induced embedding. -/
noncomputable def loss (D : ℕ) (w : Edge H → ℝ) (e : Edge H) : ℝ := by
  classical
  let S : Set V := {v | v ∉ deletionSet H e}
  let inclusion := SimpleGraph.Embedding.induce (G := H) S
  exact potential H D w - potential (H.induce S) D (fun f => w (inclusion.mapEdgeSet f))

end EN
