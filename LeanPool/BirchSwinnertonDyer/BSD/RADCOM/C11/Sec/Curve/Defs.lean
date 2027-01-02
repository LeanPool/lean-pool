/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Grid
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Atlas
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Sec.Code.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.C11.Code

/-! # Curve lines and section codes on grids -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open C11EC AG AG.Space

variable {C : Sheet} [C.Linear KB] {V : C.Ob} {I Λ : Type}
  (g : Grid V I Λ)

/-- The grid shift at the point of the path through `a` in direction `x` at parameter `s`. -/
def Grid.curveReturn (x : I → ℤ) (a : I → Γ) (s : Γ) : V.End :=
  g.σ (pathT a x s)

variable [Fintype I] (A : Atlas I Λ) (x : I → ℤ) (a : I → Γ) (H : Line M)

/-- The line `H` plus the lane line pulled back along the path through the shifted base point. -/
def Atlas.curveLine (w : GridBase I Λ) : Line M :=
  H + (A.L w.1).pull (path (w.2 + a) x)

lemma Atlas.curveLine_twist {H : Line M} {h} (hH : IsTwist H h) (w) :
    IsTwist (A.curveLine x a H w) (h + A.width w.1 x) :=
  hH.add ((A.isMat w.1).pull_path _ _)

/-- The code of functions associated with the curve line. -/
def Atlas.curveCode (w : GridBase I Λ) : Submodule KB (Γ → KB) :=
  code (A.curveLine x a H w)

/-- The section code of the grid along a curve, modelled on the curve codes. -/
def Grid.curve : SectCode V Γ :=
  SectCode.model g.B (g.curveReturn x a) (A.curveCode x a H)

end OAI.NumberTheory.BSD.RADCOM.C11
