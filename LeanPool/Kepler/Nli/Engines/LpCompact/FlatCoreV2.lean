/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
/-
Kepler.Nli.Engines.LpCompact.FlatCoreV2 — Zero-Mathlib High-Speed `SI` + `Tree4` + Compact `SJet56` Engine.

STRICT ZERO-MATHLIB MODULE: imports `FlatCoreV2Spec` + `FlatCoreV2Kernel`.
Routes the hot public entrypoints (`mkSBox56`, `sVB56`, `sPB56`, `sEvalRoot56`, `sSlackOk56`)
to the kernel-specialized `FlatCoreV2Kernel` twins (proved pointwise equal to `FlatCoreV2Spec`
in `FlatCoreV2TwinEq.lean`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2Spec
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2Kernel

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6)


/-- Convert the rational certificate box to fixed-point midpoints, half-widths and activity
flags. -/
@[inline] def mkSBox56 (b : CBox6) : SBox56 := mkSBox56K b

/-- Enclose the value throughout the box from its midpoint jet. -/
@[inline] def sVB56 (box : SBox56) (X : SJet56) : SI := sVB56K box X

/-- Enclose the gradient throughout the box from its midpoint jet. -/
@[inline] def sPB56 (box : SBox56) (X : SJet56) : SVec6 := sPB56K box X

/-- Evaluate the root of the expression program on the current box. -/
@[inline] def sEvalRoot56 (invPosOnly : Bool) (lit7 : NNode 6 → Option SJet56)
    (box : SBox56) (nodes : List (NNode 6)) : Option SJet56 :=
  sEvalRoot56K invPosOnly lit7 box nodes

/-- Check that the value and derivative enclosures satisfy the requested slack. -/
@[inline] def sSlackOk56 (box : SBox56) (root : SJet56) : Bool := sSlackOk56K box root

/-- Check that the required pure second derivative is nonpositive. -/
@[inline] def sCheckConcave56 (box : SBox56) (root : SJet56) (dim : Fin 6) : Bool :=
  sCheckConcave56K box root dim

end Kepler.Nli.Engines.LpCompact
