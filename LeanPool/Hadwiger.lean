/-
Copyright (c) 2026 Yegor Gorodzha. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yegor Gorodzha
-/

/- Lean Pool moved this file from lean-hadwiger and ported it to its pinned Mathlib. -/

module  -- shake: keep-all --deprecated_module: ignore

public import LeanPool.Hadwiger.Antipodal
public import LeanPool.Hadwiger.AntipodalEquality
public import LeanPool.Hadwiger.AntipodalFacet
public import LeanPool.Hadwiger.AntipodalPacking
public import LeanPool.Hadwiger.Asymptotics
public import LeanPool.Hadwiger.Basic
public import LeanPool.Hadwiger.Covering
public import LeanPool.Hadwiger.Cube
public import LeanPool.Hadwiger.Energy
public import LeanPool.Hadwiger.Greedy
public import LeanPool.Hadwiger.Illumination
public import LeanPool.Hadwiger.Minimization
public import LeanPool.Hadwiger.Rigidity
public import LeanPool.Hadwiger.Statements

/-!
# Fractional illumination and the exponential rate of Hadwiger covering

Source: arxiv:2609.23913, url:https://github.com/egor1729/hadwiger-lean/tree/d8f4f5f62a96a88b7ed9cfaa7031b1c0cf5be184
Authors: Yegor Gorodzha
Status: verified
Main declarations: `Hadwiger.fractionalIlluminationNumber_le_and_eq_iff`,
  `Hadwiger.eventually_worstCaseCoveringNumber_le`,
  `Hadwiger.eventually_worstCaseCoveringNumber_rate`
Tags: convex-geometry, illumination, covering-numbers, antipodal-sets
MSC: 52A20, 52C17
-/
