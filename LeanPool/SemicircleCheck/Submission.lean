/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.SemicircleCheck.CatalanRecurrence
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_card_noncrossingPairing_eq_catalan :
    ∀ (n : ℕ), Fintype.card (NoncrossingPairing n) = catalan n :=
  _root_.card_noncrossingPairing_eq_catalan

public theorem problem_genus_zero_count :
    ∀ {n : ℕ}, Fintype.card { p : Pairing n // p.genus = 0 } = catalan n :=
  _root_.Pairing.genus_zero_count
