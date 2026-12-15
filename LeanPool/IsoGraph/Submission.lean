/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.IsoGraph.Canon.Spec
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_canonAdj_eq_iff :
    ∀ {n : ℕ} {adjG adjH : Fin n → Fin n → Bool},
      IsoGraph.Canon.canonAdj n adjG = IsoGraph.Canon.canonAdj n adjH ↔
        ∃ (σ : Equiv.Perm (Fin n)), IsoGraph.Canon.relabel σ adjG = adjH :=
  _root_.IsoGraph.Canon.canonAdj_eq_iff

public theorem problem_canonAdj_relabel :
    ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (adj : Fin n → Fin n → Bool),
      IsoGraph.Canon.canonAdj n (IsoGraph.Canon.relabel σ adj) =
        IsoGraph.Canon.canonAdj n adj :=
  _root_.IsoGraph.Canon.canonAdj_relabel
