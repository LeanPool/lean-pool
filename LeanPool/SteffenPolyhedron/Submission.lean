/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SteffenPolyhedron.FlexEmbeddedness
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

open SteffenPolyhedron

public theorem problem_steffenPolyhedron_isEmbedded :
    steffenComplex.IsEmbeddedPolyhedron steffenPolyhedron :=
  _root_.SteffenPolyhedron.steffenPolyhedron_isEmbedded

public theorem problem_steffenFlex_isFlexOf :
    steffenComplex.IsFlexOf steffenPolyhedron (1 / 2) steffenFlex :=
  _root_.SteffenPolyhedron.steffenFlex_isFlexOf

public theorem problem_exists_pos_forall_isEmbeddedPolyhedron_steffenFlex :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ t ∈ Set.Ioo (-ε) ε, steffenComplex.IsEmbeddedPolyhedron (steffenFlex t) :=
  _root_.SteffenPolyhedron.exists_pos_forall_isEmbeddedPolyhedron_steffenFlex

public theorem problem_steffenFlex_isEmbedded_at_arcsin_9_40 :
    steffenComplex.IsEmbeddedPolyhedron (steffenFlex (Real.arcsin (9 / 40))) :=
  _root_.SteffenPolyhedron.steffenFlex_isEmbedded_at_arcsin_9_40

public theorem problem_steffenFlex_not_isEmbedded_at_arcsin_19_80 :
    ¬ steffenComplex.IsEmbeddedPolyhedron (steffenFlex (Real.arcsin (19 / 80))) :=
  _root_.SteffenPolyhedron.steffenFlex_not_isEmbedded_at_arcsin_19_80
