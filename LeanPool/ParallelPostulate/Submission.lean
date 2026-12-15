/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.ParallelPostulate
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_playfair_independent_continuous :
    (∃ (P : Type) (L : Type) (H : ParallelPostulate.Hilbert.HilbertPlane P L),
        H.Archimedes ∧ H.Dedekind ∧ H.Playfair) ∧
      ∃ (P : Type) (L : Type) (H : ParallelPostulate.Hilbert.HilbertPlane P L),
        H.Archimedes ∧ H.Dedekind ∧ ¬H.Playfair :=
  _root_.ParallelPostulate.Hilbert.playfair_independent_continuous
