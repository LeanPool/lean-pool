/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.NonSoficGroup.Conclusion
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_finitelyPresented_nonsofic_group :
    ∃ (G : Type) (_x : Group G), Group.IsFinitelyPresented G ∧ ¬SoficGroups.Sofic G :=
  _root_.SoficGroups.exists_finitelyPresented_nonsofic_group
