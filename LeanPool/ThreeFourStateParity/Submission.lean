/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.ThreeFourStateParity.Results
meta import LeanPoolLinters.Challenge

/-! # Original C153 v0.11 Theorems 5 and 6 -/

challenge_pair

public theorem problem_three_state_parity_floor : C153.JointVenue.TheoremFive :=
  C153.JointVenue.theorem_five

public theorem problem_four_state_sharp_tv_boundary : C153.JointVenue.TheoremSix :=
  C153.JointVenue.theorem_six
