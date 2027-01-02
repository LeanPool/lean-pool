/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Casting.Power
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Coh.LinearDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Defs

/-! # Service for casting -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

open OAI.NumberTheory.HeckeWeil AR G
open Sheet

/-- Realize a refined stage (already reversed, if desired). No
arithmetic content of the index set of places is used for this. -/
class Theory : Prop where
  cast {P : Type} [Infinite P] {ν : P → ℝ} (S : Stage ν) (h : S.Refined) :
    ∃ (W : Coh) (_ : W.Core) (_ : W.Linear ℚ) (v : P → W.Place),
      W.Dense ∧ W.Trimmed ∧ W.Scaled ∧
      (∀ i, (v i).weight = ν i) ∧ Pairwise (fun i j => (v i).Coprime (v j)) ∧
      Supply S (fun i => (v i).shift)

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
