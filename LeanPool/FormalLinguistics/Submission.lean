/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FormalLinguistics.BarHillel
public import LeanPool.FormalLinguistics.LambekPentus
public import LeanPool.FormalLinguistics.MGOriginal
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_bar_hillel_gaifman_shamir :
    ∀ {T : Type} [DecidableEq T] (L : List T → Prop),
      (∃ (P : Type) (G : FormalLinguistics.ABG P T), ∀ (w : List T), G.Lang w ↔ L w) ↔
        (∃ (N : Type) (_x : DecidableEq N) (G : FormalLinguistics.CFG N T),
            ∀ (w : List T), G.Lang w ↔ L w) ∧
          ¬L [] :=
  _root_.FormalLinguistics.bar_hillel_gaifman_shamir

public theorem problem_chomsky_pentus :
    ∀ {T : Type} [DecidableEq T] (L : List T → Prop),
      FormalLinguistics.IsLambekLang L ↔
        (∃ (N : Type) (_x : DecidableEq N) (G : FormalLinguistics.CFG N T),
            ∀ (w : List T), G.Lang w ↔ L w) ∧
          ¬L [] :=
  _root_.FormalLinguistics.chomsky_pentus

public theorem problem_michaelis_harkema_equivalence_SK :
    ∀ {T : Type} (L : List T → Prop),
      FormalLinguistics.IsMGLangSK L ↔ FormalLinguistics.IsMCFGLang L :=
  _root_.FormalLinguistics.michaelis_harkema_equivalence_SK
