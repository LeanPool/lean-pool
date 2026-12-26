/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TwentySevenLines.Automorphisms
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
