/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.Lift.RankCone
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Basic

/-!
# Flag limits, definitions

Use left-regularized level limits. Theorems about `limF` require e.g. uniform
scalar bounds; when regularization does not yield a flag the function defaults to zero.

We stay with canonical flags `OAI.NumberTheory.ShaFiniteness.F L` and the HW.AR conventions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankCone
open OAI.NumberTheory.HeckeWeil.AR Filter

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ}
variable {L : ι → Type*} [∀ i, RankLat (L i)] [∀ i, OAI.NumberTheory.ShaFiniteness.FTh (L i)]
variable {M : Type*} [RankLat M] [OAI.NumberTheory.ShaFiniteness.FTh M]
variable (c : RankCone l L M r)

/-- Left regularization of the level limits. -/
def level (x : ∀ i, OAI.NumberTheory.ShaFiniteness.F (L i)) (t : ℝ) : M :=
  ⨅ s < t, c.lim fun i => cut (x i) s

/-- Flag with the regularized levels, if it exists. -/
def limF (x : ∀ i, OAI.NumberTheory.ShaFiniteness.F (L i)) : OAI.NumberTheory.ShaFiniteness.F M :=
  assemble _ (c.level x)

/-- Eventual common bounds on the scores. -/
def Uniform (l : Filter ι) (x : ∀ i, OAI.NumberTheory.ShaFiniteness.F (L i)) : Prop :=
  ∃ a b, ∀ᶠ i in l, InCap a b (x i)

end OAI.NumberTheory.BSD.RADCOM.RankCone
