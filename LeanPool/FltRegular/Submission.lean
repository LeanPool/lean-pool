/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.FltRegular.FltRegular
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_flt_regular :
    ∀ {p : ℕ} [Fact (Nat.Prime p)], IsRegularPrime p → p ≠ 2 → FermatLastTheoremFor p :=
  _root_.flt_regular
