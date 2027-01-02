/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Unary.ProofRR.Consequences
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Horizontal.Unary
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Defs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Basic
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Band
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Metric.Band.Consequences

/-! # Unary jet packets -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Curve

variable (E : Curve) (w : ℝ) (P : E.Point KB) (b : ℝ)

/-- Kernel specification. The packet does not depend on the particular choice of matrix.
This lets us define it without requiring heavy archimedean/local infrastructure. -/
def JetSpec (J : (Mold.unary w).Mat (.unary b)) : Prop :=
  J.Global ⊤ ∧ ∀ D x, (J D).mulVec x = 0 ↔
    if usize b D < usize w D then E.Van P.toProj (usize b D) (E.bandSec KB (usize w D) x)
    else x = 0

/-- A chosen unary matrix from width `w` to width `b` satisfying `E.JetSpec w P b`. -/
def jetChoice : (Mold.unary w).Mat (.unary b) :=
  Classical.epsilon (E.JetSpec w P b)

end Curve

namespace Coh

variable (W : Coh) [W.Coords]

/-- The jet cut: the image under the tag `t` of the kernel of the chosen jet matrix at width `min w
b`. -/
public def jet (E : Curve) (t w : ℝ) (P : E.Point KB) (b : ℝ) : W.G.Cut :=
  (W.η.arr ((W.lit.obj (.unary w)).enter t)).map
    (W.lit.map (E.jetChoice w P (min w b))).ker

end Coh
end OAI.NumberTheory.BSD.RADCOM
