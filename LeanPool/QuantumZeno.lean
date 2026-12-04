/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Lean Pool changed module paths and ported this development to the pinned dependencies. -/

module

public import LeanPool.QuantumZeno.Basic
public import LeanPool.QuantumZeno.Limit
public import LeanPool.QuantumZeno.Defs
public import LeanPool.QuantumZeno.Matrix
public import LeanPool.QuantumZeno.Operator
public import LeanPool.QuantumZeno.Density

/-!
# Quantum Zeno dynamics for bounded generators

Source: arxiv:0903.3297, doi:10.1088/1751-8113/41/49/493001, url:https://github.com/zblore/zeno-lean/tree/4f322e63688fef0597a8f5c0e4cb7118b093e704
Authors: Zayn Blore
Status: verified
Main declarations: `Zeno.zeno_limit`, `Zeno.norm_zeno_operator_sub_le`,
  `Zeno.tendsto_zeno_operator`, `Zeno.quantum_zeno`, `Zeno.tendsto_survival_density`
Tags: quantum-mechanics, operator-theory, Banach-algebras
MSC: 81P15, 47D06, 46H30
-/
