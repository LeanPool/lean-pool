/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Diagonal.Kite
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.Saturation
import Mathlib.Tactic.LinearCombination

/-!
# Quota excess lemmas

With primal kernel orientation the excess is an upper call on the
slope variable.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Filter Sheet OAI.NumberTheory.HeckeWeil.AR

/-- Slope inputs to the excess API. -/
class Quota : Prop where
  bound {W : Coh} [W.Core] {A X T c} :
    W.Reg A X →
      (excess A T X ≤ c ↔ ∀ D, W.Reg A D → X ≤ D →
        W.qdeg A X - W.qdeg A D - T * (len D - len X) ≤ c)
  tensor {W : Coh} [W.Core] {A B X Y} :
    W.Reg A X → W.Reg B Y → ∀ u v,
    excess (A*B) (u+v) ((W.η.ob A).qprod X (W.η.ob B) Y) ≤
      (W.η.ob B).codim Y * excess A u X + (W.η.ob A).codim X * excess B v Y

variable {W : Coh} [W.Core] {A B : W.C.Ob} {X Y D : W.G.Cut} {T : ℝ}

open Topology

variable {E : Curve} {m : Move E} {c d : ℝ}

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
