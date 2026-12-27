/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TwentySevenLines.Automorphisms
public import LeanPool.TwentySevenLines.Ladders
public import LeanPool.TwentySevenLines.OppositePairs
public import LeanPool.TwentySevenLines.TripleOrbits
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open LeanPool.TwentySevenLines

public theorem problem_card_skewPairs : meetGraphᶜ.edgeFinset.card = 216 :=
  _root_.LeanPool.TwentySevenLines.card_skewPairs

public theorem problem_card_tritangentPlanes : tritangentPlanes.card = 45 :=
  _root_.LeanPool.TwentySevenLines.card_tritangentPlanes

public theorem problem_card_skewTriples : skewTriples.card = 720 :=
  _root_.LeanPool.TwentySevenLines.card_skewTriples

public theorem problem_card_sixes : sixes.card = 72 :=
  _root_.LeanPool.TwentySevenLines.card_sixes

public theorem problem_card_doubleSixes : doubleSixes.card = 36 :=
  _root_.LeanPool.TwentySevenLines.card_doubleSixes

public theorem problem_card_trihedralPairs : trihedralPairs.card = 120 :=
  _root_.LeanPool.TwentySevenLines.card_trihedralPairs

public theorem problem_component_iso_hexagon :
    ∀ c : tripleGraph.ConnectedComponent,
      Nonempty (SimpleGraph.cycleGraph 6 ≃g tripleGraph.induce c.supp) :=
  _root_.LeanPool.TwentySevenLines.component_iso_hexagon

public theorem problem_card_hexagons : Nat.card tripleGraph.ConnectedComponent = 120 :=
  _root_.LeanPool.TwentySevenLines.card_hexagons

public theorem problem_hexagon_trihedralPair_correspondence :
    (∀ c, linesOutside c ∈ trihedralPairs) ∧ ∀ X ∈ trihedralPairs, ∃! c, linesOutside c = X :=
  _root_.LeanPool.TwentySevenLines.hexagon_trihedralPair_correspondence

public theorem problem_card_trihedralTriples : trihedralTriples.card = 40 ∧
    ∀ X ∈ trihedralPairs, (trihedralTriples.filter (X ∈ ·)).card = 1 :=
  _root_.LeanPool.TwentySevenLines.card_trihedralTriples

public theorem problem_card_automorphisms : Nat.card (meetGraph ≃g meetGraph) = 51840 :=
  _root_.LeanPool.TwentySevenLines.card_automorphisms

public theorem problem_card_trihedralPairs_by_position :
    ∀ {X : Finset (Fin 27)}, X ∈ trihedralPairs →
      (trihedralPairs.filter (· = X)).card = 1 ∧
      (trihedralPairs.filter (Disjoint X)).card = 2 ∧
      (trihedralPairs.filter fun Y => ∃ a ∈ X, X ∩ Y = star X a).card = 27 ∧
      (trihedralPairs.filter fun Y => IsSkewPair (X ∩ Y)).card = 54 ∧
      (trihedralPairs.filter fun Y => X ∩ Y ∈ tritangentPlanes).card = 36 :=
  _root_.LeanPool.TwentySevenLines.card_trihedralPairs_by_position

public theorem problem_card_tripleStabilizer :
    ∀ {T : Finset (Finset (Fin 27))}, T ∈ trihedralTriples →
      Nat.card (tripleStabilizer T) = 1296 :=
  _root_.LeanPool.TwentySevenLines.card_tripleStabilizer

public theorem problem_diagonalAction_injective_range :
    Function.Injective diagonalAction ∧
    diagonalAction.range = wreathProduct ∧ Nat.card wreathProduct = 1296 :=
  _root_.LeanPool.TwentySevenLines.diagonalAction_injective_range

public theorem problem_card_tripleInvariant :
    ∀ {T : Finset (Finset (Fin 27))}, T ∈ trihedralTriples → ∀ i : Fin 4,
      (skewTriples.filter fun t => tripleInvariant T t = invariantValue i).card = orbitSize i :=
  _root_.LeanPool.TwentySevenLines.card_tripleInvariant

public theorem problem_card_oppositePairs :
    oppositePairs.card = 360 ∧
    ∀ τ ∈ skewTriples, (oppositePairs.filter (τ ∈ ·)).card = 1 :=
  _root_.LeanPool.TwentySevenLines.card_oppositePairs

public theorem problem_coverings_cartesian :
    (∀ P : OppositePair,
      Nat.card {τ : {τ // τ ∈ skewTriples} // Quotient.mk oppositeSetoid τ = P} = 2) ∧
    (∀ c : Hexagon, Nat.card {P : OppositePair // pairHexagon P = c} = 3) ∧
    (∀ t : MatchedTriangle,
      Nat.card {τ : {τ // τ ∈ skewTriples} // Quotient.mk matchedSetoid τ = t} = 3) ∧
    (∀ c : Hexagon, Nat.card {t : MatchedTriangle // triangleHexagon t = c} = 2) ∧
    (∀ τ, triangleHexagon (Quotient.mk _ τ) = pairHexagon (Quotient.mk _ τ)) ∧
    Function.Bijective fun τ : {τ // τ ∈ skewTriples} =>
      (⟨(Quotient.mk matchedSetoid τ, Quotient.mk oppositeSetoid τ), rfl⟩ :
        {q : MatchedTriangle × OppositePair // triangleHexagon q.1 = pairHexagon q.2}) :=
  _root_.LeanPool.TwentySevenLines.coverings_cartesian

public theorem problem_not_exists_prism :
    (¬ ∃ v : Fin 2 × Fin 5 → Fin 27,
      ∀ p q, meetGraph.Adj (v p) (v q) ↔ prism 5 p q = true) ∧
    ¬ ∃ v : Fin 2 × Fin 6 → Fin 27, ∀ p q, meetGraph.Adj (v p) (v q) ↔ prism 6 p q = true :=
  _root_.LeanPool.TwentySevenLines.not_exists_prism

public theorem problem_exists_cube :
    ∃ v : Fin 8 → Fin 27, Function.Injective v ∧
    ∀ i j, meetGraph.Adj (v i) (v j) ↔ cube i j = true :=
  _root_.LeanPool.TwentySevenLines.exists_cube
