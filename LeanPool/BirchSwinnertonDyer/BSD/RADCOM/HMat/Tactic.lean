/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.HBlock
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.QMat.Tactic

/-!
# Closing block-matrix identities
-/

public section

open Lean.Parser.Term

/-- `hmat [h₁, h₂]` proves a block-matrix identity. Applies `hblock` to
expand the target and hints into leaf equations, then `qmat` for algebra.
Accepts the same configuration options as `qmat`.

Inverse of `A : HMat ι` is treated as an atom. When providing an inverse
relation, use `A⁻¹.mat`, not `A.mat⁻¹`, so the syntax matches.

See `OAI.NumberTheory.BSD.RADCOM.HMat.HBlock` and `OAI.NumberTheory.BSD.RADCOM.QMat.Tactic` for
scope and limitations.
-/
syntax &"hmat" optConfig (" [" term,* "]")? : tactic

macro_rules
| `(tactic| hmat $cfg:optConfig) => `(tactic| (hblock <;> qmat $cfg:optConfig))
| `(tactic| hmat $cfg:optConfig [$args,*]) => do
  let mut t ← `(True.intro)
  for arg in args.getElems.reverse do
    t ← `(And.intro $arg $t)
  `(tactic|
    (have hp := $t
     revert hp
     hblock <;> (intro hp; qmat $cfg:optConfig [hp])))
