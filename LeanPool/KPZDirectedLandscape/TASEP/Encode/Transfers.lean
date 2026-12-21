/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Encode.Points
public import LeanPool.KPZDirectedLandscape.TASEP.Minors.Forced
import Mathlib.Probability.ConditionalProbability

/-! The birth, forward transfer, and terminal blocks in BFPS (3.30)–(3.34). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- A forced point connects to every site at its birth level. -/
def rectangleB {N : ℕ} {L U : ℤ} : Matrix (Fin N) (RectanglePoint N L U) ℝ :=
  fun i p => if i = p.1 then 1 else 0

open Classical in
/-- The transfer to the next level has weight one at strictly smaller sites. -/
def rectangleW {N : ℕ} {L U : ℤ} : Matrix (RectanglePoint N L U) (RectanglePoint N L U) ℝ :=
  fun p q => if p.1.val + 1 = q.1.val ∧ q.2.val < p.2.val then 1 else 0

open Classical in
/-- Only the terminal level connects back to the forced points. -/
def rectangleC {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ) :
    Matrix (RectanglePoint N L U) (Fin N) ℝ :=
  fun p j => if p.1.val + 1 = N then g p.2.val j else 0

open Classical in
/-- The matrix of the signed ensemble on forced and optional sites. -/
noncomputable def rectangleL {N : ℕ} {L U : ℤ} (g : ℤ → Fin N → ℝ) :
    Matrix (Fin N ⊕ RectanglePoint N L U) (Fin N ⊕ RectanglePoint N L U) ℝ :=
  Matrix.fromBlocks 0 rectangleB (rectangleC g) (-rectangleW)

end KPZDirectedLandscape.TASEP
