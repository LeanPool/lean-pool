/-
Copyright (c) 2026 the MIPStarRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu, Ruixuan Deng, Zhengfeng Ji, MIPStarRE contributors
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module

public meta import Mathlib.Tactic.Attr.Register

/-!
# Registration for the LDT-local simplifier set

This tiny module declares the opt-in `ldt_simp` simp set.  Lemmas are registered
in downstream modules, rather than here, because Lean cannot reliably use a simp
attribute in the same file that registers it.
-/

public meta section

/-- Opt-in simplification set for stable LDT proof boilerplate. -/
register_simp_attr ldt_simp
