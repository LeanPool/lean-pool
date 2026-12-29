/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.GradeAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.System
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Arith
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Present
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.SystemAPI
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.ProveSystem

/-! # Consequences of `SysAPI` -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {ι : Type} {ν : ι → ℝ}

/-- Bundling the arithmetic structure (optional). -/
abbrev Sys.arith (S : Sys s ν) (A : Reg s) :
    Arith ν where
  X := Em S.G A
  Y v := Em (S.L v) A
  R := S.emR
  h := S.emH
  arith := S.arithmetic A

/-- Use smaller local weights. -/
abbrev Sys.restrict (S : Sys s ν) {μ : ι → ℝ} (h : 0 ≤ μ) (h' : μ ≤ ν) :
    Sys s μ :=
  { S with
    good := S.good_mono h h'
    aug_split := S.aug_split_mono h h' }

end OAI.NumberTheory.HeckeWeil.Ent
