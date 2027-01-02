/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Energy.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.Grade

/-!
# Variance of a scalar degree

Twice-energy minus squared mean times mass. For grading along a finite
chain we split twice-energy (of the graded degree `d.grade c`) into a
between-layers term, `betweenV` (squared means times mass, i.e. not
subtracting any overall mean), and a within-layers term, `withinV`.
Neither term is divided by total mass.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [RankLat L] (d : Deg L ℝ) (c : FChain L)

/-- Twice the energy minus the squared average times the total length. -/
def variance : EReal :=
  2 * d.energy - ((total L * d.avg ^ 2 : ℝ) : EReal)

/-- The mass-weighted sum of squared cell means over the chain. -/
def betweenV : ℝ :=
  ∑ i, c.mass i * (d.means c i) ^ 2

/-- Twice the energy of the graded degree minus the between-layers term. -/
def withinV : EReal :=
  2 * (d.grade c).energy - (d.betweenV c : EReal)

end OAI.NumberTheory.BSD.RADCOM.Deg
