/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Alternating
public import LeanPool.LeanASP.Certificate
public import LeanPool.LeanASP.Completion
public import LeanPool.LeanASP.Core
public import LeanPool.LeanASP.Dependency
public import LeanPool.LeanASP.Disjunctive
public import LeanPool.LeanASP.Extensions
public import LeanPool.LeanASP.FirstOrder
public import LeanPool.LeanASP.Formula
public import LeanPool.LeanASP.HT
public import LeanPool.LeanASP.Interner
public import LeanPool.LeanASP.LoopFormulas
public import LeanPool.LeanASP.Modularity
public import LeanPool.LeanASP.StrongEquivalence
public import LeanPool.LeanASP.Theorems

/-!
# LeanASP executable answer set semantics

Source: arxiv:2612.15324, url:https://arxiv.org/abs/2612.15324
Authors: Nelson Higuera Ruiz
Status: verified
Main declarations: `LeanASP.stable_iff_minimal_reduct`,
  `LeanASP.stable_iff_sat_completion_of_tight`, `LeanASP.stable_iff_sat_completion_strictLoops`,
  `LeanASP.equilibrium_iff_stable`, `LeanASP.stronglyEquiv_iff_htEquiv`, `LeanASP.splitting_theorem`
Tags: logic programming, nonmonotonic logic, answer set programming
MSC: 68N17, 03B70
-/
