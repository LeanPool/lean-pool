/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ClassicalGraphColouring.Galvin.Galvin
public import LeanPool.ClassicalGraphColouring.GalvinMultigraph.Main
public import LeanPool.ClassicalGraphColouring.Spectrum.Bounds
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_galvin.{u_1, u_2} :
    ∀ {V : Type u_1} {Color : Type u_2} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      G.Colorable 2 →
        ∀ (lists : (↑G.edgeSet : Type u_1) → Finset Color),
          (∀ (e : (↑G.edgeSet : Type u_1)), G.maxDegree ≤ (lists e).card) →
            ∃ (coloring : G.lineGraph.Coloring Color),
              ∀ (e : (↑G.edgeSet : Type u_1)),
                Membership.mem (α := Color) (lists e)
                  ((coloring : (↑G.edgeSet : Type u_1) → Color) e : Color) :=
  _root_.Galvin.galvin

public theorem problem_hoffman_chromatic.{u_1} :
    ∀ {V : Type u_1} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (hA : (SimpleGraph.adjMatrix ℝ G).IsHermitian),
      G.edgeSet.Nonempty →
        ∀ {c : ℕ},
          G.Colorable c →
            1 -
                HDiv.hDiv (α := ℝ) (⨆ (i : V), hA.eigenvalues i)
                  (⨅ (i : V), hA.eigenvalues i) ≤
              (↑c : ℝ) :=
  _root_.SpectralBounds.hoffman_chromatic

public theorem problem_galvin_multigraph.{u_1, u_2, u_3, u_4} :
    ∀ {A : Type u_1} {B : Type u_2} {E : Type u_3} {Color : Type u_4}
      [Fintype A] [Fintype B] [Finite E] (a : E → A) (b : E → B)
      (lists : E → Finset Color),
      (∀ e, GalvinMultigraph.maxDegree a b ≤ (lists e).card) →
      ∃ coloring : E → Color, (∀ e, coloring e ∈ lists e) ∧
        GalvinMultigraph.Proper a b coloring :=
  _root_.GalvinMultigraph.galvin
