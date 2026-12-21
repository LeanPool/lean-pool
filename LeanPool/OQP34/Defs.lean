/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

/-
The definitions `behaviorFlattenEquiv`, `IsSynchronous` and `IsSemialgebraicBehaviorSet` are
copied, with their docstrings, from Google DeepMind's formalization of Gao, Ji and Liu,
"Quantum Behaviors Are Not Semialgebraic" (arXiv:2609.18865), repository
google-deepmind/formal-papers-2026 at commit 74af66e0efa81b88015ad1a417c9749fe05e2636,
files `arxiv/2609.18865/Papers/arxiv_2609_18865/Models.lean` and `QuadraticCurve.lean`,
licensed under the Apache License 2.0. Changes: moved to the namespace `OQP34`; the
continuity proofs of `behaviorFlattenEquiv` are restated. Everything else in this file is new.

The files copied from carry this notice:

   Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied.
-/
module

public import LeanPool.OQP34.PaperLib.QuantumCorrelations
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Scenario, synchrony and semialgebraic sets of correlations

The bipartite scenario with three settings and three outcomes per party, and the notions the
main theorem is stated with. Open Quantum Problem 34 of the IQOQI Vienna list, "Algebraic nature
of quantum nonlocality" (https://oqp.iqoqi.oeaw.ac.at/the-geometry-of-quantum-nonlocality/),
asks whether the closure of the quantum correlation set is semialgebraic in every scenario.

* `OQP34.behaviorFlattenEquiv`: a correlation table as a vector in `ℝ^(X × Y × A × B)`.
* `OQP34.IsSemialgebraicBehaviorSet`: a set of correlations is semialgebraic.
* `OQP34.IsSynchronous`: equal settings never give unequal outcomes.
* `OQP34.Setting`, `OQP34.Outcome`: three settings and three outcomes, both `Fin 3`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra

namespace OQP34

/-- Flattening a bipartite correlation table `X → Y → A → B → ℝ` to `(X × Y × A × B) → ℝ` as a
continuous real-linear equivalence. -/
def behaviorFlattenEquiv (X Y A B : Type*) :
    BipartiteCorrelation X Y A B ≃L[ℝ] (X × Y × A × B → ℝ) where
  toFun p q := p q.1 q.2.1 q.2.2.1 q.2.2.2
  invFun v x y a b := v (x, y, a, b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun q ↦
    (continuous_apply q.2.2.2).comp ((continuous_apply q.2.2.1).comp
      ((continuous_apply q.2.1).comp (continuous_apply q.1)))
  continuous_invFun := continuous_pi fun x ↦ continuous_pi fun y ↦ continuous_pi fun a ↦
    continuous_pi fun b ↦ continuous_apply (x, y, a, b)

@[simp]
theorem behaviorFlattenEquiv_apply {X Y A B : Type*} (p : BipartiteCorrelation X Y A B)
    (q : X × Y × A × B) :
    behaviorFlattenEquiv X Y A B p q = p q.1 q.2.1 q.2.2.1 q.2.2.2 := rfl

@[simp]
theorem behaviorFlattenEquiv_symm_apply {X Y A B : Type*} (v : X × Y × A × B → ℝ)
    (x : X) (y : Y) (a : A) (b : B) :
    (behaviorFlattenEquiv X Y A B).symm v x y a b = v (x, y, a, b) := rfl

/-- A set `C` of bipartite behaviors is *semialgebraic* over `ℝ` if its flattened coordinate image
in `(X × Y × A × B) → ℝ` satisfies `TauCeti.IsSemialgebraic`. -/
def IsSemialgebraicBehaviorSet {X Y A B : Type*}
    (C : Set (BipartiteCorrelation X Y A B)) : Prop :=
  TauCeti.IsSemialgebraic (behaviorFlattenEquiv X Y A B '' C)

/-- A square bipartite behavior `p : BipartiteCorrelation X X A A` is *synchronous* if equal
inputs never produce unequal outputs: `p x x a b = 0` whenever `a ≠ b`. -/
def IsSynchronous {X A : Type*} (p : BipartiteCorrelation X X A A) : Prop :=
  ∀ x : X, ∀ a b : A, a ≠ b → p x x a b = 0

/-- Three measurement settings per party. -/
abbrev Setting : Type := Fin 3

/-- Three outcomes per measurement. -/
abbrev Outcome : Type := Fin 3

end OQP34
