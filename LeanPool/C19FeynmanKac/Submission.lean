/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19FeynmanKac
meta import LeanPoolLinters.Challenge
/-! # C19FeynmanKac challenge pair -/

challenge_pair

open Matrix C19FeynmanKac

/-- A nonzero potential loses exactly one third of the trial mass at each site. -/
public theorem problem_nonzero_killing_control :
    ∀ x : Site 5,
      (∀ y, 0 ≤ transition 5 (fun _ => 1) 3 x y) ∧
        (∑ y, transition 5 (fun _ => 1) 3 x y) = 2 / 3 :=
  C19FeynmanKac.nonzero_killing_control
