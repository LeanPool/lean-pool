/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Sync.Console

/-!
# Core synchronization task
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

/-- The statement that clear rooms with trivial centres satisfying transfers admit a console. -/
class Core : Prop where
  solve {F : Frame} [Copies F] {P : Type} [Fintype P] [Nonempty P]
    {ν : P → ℝ} {R : Rhythm ν} {S : Signals F} {r : R.Beat → Room S} :
    Clear r → (∀ i, TrivialCenter (r i).W) → R.Transfers r → Nonempty (Console r)

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
