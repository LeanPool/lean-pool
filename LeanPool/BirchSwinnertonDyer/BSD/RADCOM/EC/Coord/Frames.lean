/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.LitMult.Base
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.Frame
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Coord.BandFrame

/-! # Global width frames

Choice of well-conditioned coordinates on width spaces.
Axes are ℕ; widths scale by D² eventually along divFilter.
The data always has enforced unit and unary cases, for use in
strict shape identities. See FrameAPI for use.
-/

public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open AG Filter

namespace Curve

variable (E : Curve) (A : HMat ℕ)

private def fit (f : ℕ → FinFrame E.world) : Prop :=
  ∀ s, A.Width s → A.PosDefOn s → E.FramesOK A s f

private def test (i : ℕ) : Prop :=
  0 < A.diagonal i ∧ A = A.diagonal i • (QMat.unitRow i).sq

open scoped Classical in
/-- The chosen family, indexed by the scale `D`, of finite frames for a width matrix. -/
def frame : ℕ → FinFrame E.world :=
  if A = 0 then fun _ => ⟨1, Frame.one _⟩
  else if h : ∃ i, test A i then
    fun D => ⟨_, E.axisFrame h.choose (usize (A.diagonal h.choose) D)⟩
  else Classical.epsilon (E.fit A)

end Curve
end OAI.NumberTheory.BSD.RADCOM
