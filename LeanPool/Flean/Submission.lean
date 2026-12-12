/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Flean.Basic
public import LeanPool.Flean.Rounding
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_to_float_to_rat :
    ∀ {C : FloatCfg} {R : Rounding} (f : Flean.Float C),
      f.IsFinite → ¬f.IsZero → toFloat R (toRat f) = f :=
  _root_.to_float_to_rat

public theorem problem_roundf_close :
    ∀ {C : FloatCfg} (r : IntRounder) [_rh : ValidRounder r] {q : ℚ},
      q ≠ 0 → |q - coeQ (C := C) (roundf r q)| ≤ 2 ^ Int.log 2 |q| / (↑C.prec : ℚ) :=
  _root_.roundf_close
