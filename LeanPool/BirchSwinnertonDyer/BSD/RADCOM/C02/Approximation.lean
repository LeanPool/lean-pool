/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Productive
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Lift
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Tape.Transmitter
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.AR.Recognition
public import LeanPool.BirchSwinnertonDyer.HeckeWeil.EN.ProveIntegral

/-! # Approximation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Tape

open OAI.NumberTheory.HeckeWeil AR Ent G C02 OAI.NumberTheory.RankCircuits

/-- Simultaneous approximation. -/
class Approximation : Prop where
  exists_system :
    ∃ C : ℝ, 0 < C ∧
    ∃ D₀ : ℕ → ℕ,
    ∀ F : NF, FieldOK F → ∀ M : WeightPlan,
    ∃ (S : Sys M.scale (weight F)) (T : Stage (weight F)),
      S.FullEA ∧ T.Refined ∧
      Productive F (fun v x => ‖v.2 x‖) (fun _ => True) D₀ T ∧
      Nonempty (GaussianLift S T) ∧
      Nonempty (Transmitter F M C S)

end OAI.NumberTheory.BSD.RADCOM.Tape
