/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/
module

public import LeanPool.WhitneyTwoIsomorphism
meta import LeanPoolLinters.Challenge

/-! # Whitney's two-isomorphism theorem for graphic matroids -/

challenge_pair

open Theorie.Matroides Theorie.Reseaux

universe u₁ u₂ u₃ u₄

open scoped Classical in
/-- An edge equivalence of finite networks identifies their graphic matroids exactly
when it is realized by Whitney two-isomorphism. -/
public theorem whitney_twoIsomorphism_theorem :
    ∀ {V : Type u₁} {W : Type u₂} {E : Type u₃} {F : Type u₄}
      [Fintype V] [Fintype W] [Finite E] [Finite F]
      (G : Network V E) (H : Network W F) (f : E ≃ F)
      (_ : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
      (_ : ∀ w : W, ∃ e : F, H.tail e = w ∨ H.head e = w),
      G.graphicMatroid.mapEquiv f = H.graphicMatroid ↔ WhitneyTwoIsomorphic G H f :=
  Theorie.Reseaux.whitney_twoIsomorphism_theorem

open scoped Classical in
/-- For a loopless three-connected source, a graphic-matroid equivalence is
realized by an unoriented graphical isomorphism inducing the given edge map. -/
public theorem whitney_threeConnected_unilateral_specialization :
    ∀ {V W E F : Type*} [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq F]
      [Finite E] [Finite F]
      (G : Network V E) (H : Network W F) (f : E ≃ F)
      (hlG : ∀ e : E, G.tail e ≠ G.head e)
      (_ : ∀ w : W, ∃ e : F, H.tail e = w ∨ H.head e = w)
      (_ : IsVertexConnected (G.simpleSupport hlG) 3),
      G.graphicMatroid.mapEquiv f = H.graphicMatroid ↔
        ∃ p : V ≃ W, ∀ e : E,
          (p (G.tail e) = H.tail (f e) ∧ p (G.head e) = H.head (f e)) ∨
          (p (G.tail e) = H.head (f e) ∧ p (G.head e) = H.tail (f e)) :=
  Theorie.Reseaux.whitney_threeConnected_unilateral_specialization
