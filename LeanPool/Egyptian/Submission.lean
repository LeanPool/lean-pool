/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.Egyptian
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_eventuallyGreedy :
    Egyptian.EventuallyGreedy :=
  _root_.Egyptian.eventuallyGreedy

public theorem problem_asymptoticRigidity :
    Egyptian.AsymptoticRigidity :=
  _root_.Egyptian.asymptoticRigidity
