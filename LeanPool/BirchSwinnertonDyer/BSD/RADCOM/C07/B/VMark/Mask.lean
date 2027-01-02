/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.Phase
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.VMark.Cuts
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core.Consequences

/-!
# Masks as marker endomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

open Sheet

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
  {Ps : GoodSet} [W.RRegular Ps] {G : QGroup}
  (v : PhaseV T W Ps G) (z : Finset ℕ) (B : Box) (w : ℝ)

/-- Generic mask projector with horizontal markers (extended to joint widths). -/
def mask (m : Set (Z G)) : HMat ℕ → W.G.Arr :=
  let F := (v.slot z B w).gen
  let a := splitDP v.y z fun A C =>
    v.proj A B w m * (W.η.ob (W.horiz T.E C)).id
  F.extend F a (Pen.dpDom (v.y ∪ z))

/-- The kernel cut of the mask endomorphism of `m` at width `D`. -/
def maskKer (m : Set (Z G)) (D : HMat ℕ) : W.G.Cut :=
  (v.mask z B w m D).ker

end OAI.NumberTheory.BSD.RADCOM.PhaseV
