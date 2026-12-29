/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Mix.Frame
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Analysis
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.HMat.Elim

/-!
# Energy on mixed frames

Even axes, with auxiliary vectors given by orthonormal real
quartets indexed by direction; the vector is the same across
lanes of a direction. At mixed widths (positive marker block)
the energy is the minimum over marker vectors. This will give
the slope of the corresponding bundle.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix.Frame
open scoped RealInnerProductSpace

variable {a : ℕ}

/-- Assignment of auxiliary axes in the frame to directions (rows
of a real matrix); other rows zero. -/
def incidence (b : Frame a) : QMat ℕ (Fin a × Fin 4) :=
  ∑ l ∈ b.slots, ∑ j : Fin 4, QMat.single (μ l j) (l.1, j) 1

/-- Real Gram matrix on auxiliary axes of the frame. -/
def gram (b : Frame a) : HMat ℕ := b.incidence.cov

/-- Auxiliary energy after eliminating markers. -/
def energy (b : Frame a) (Q : HMat ℕ) : ℝ := ⟪Q.elimOn b.mark, b.gram⟫

end OAI.NumberTheory.BSD.RADCOM.Mix.Frame
