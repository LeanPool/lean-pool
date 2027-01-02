/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Tape.Raw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Buoy

/-!
# Model and packet attachment at samples
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

open Tape

variable {F : Frame} [Copies F] {S : Signals F} {σ : Type*}

/-- Packet availability for samples in final units. -/
def Repertoire (K : NF) (M : WeightPlan) (A : Finset Nat.Primes) (C : ℝ)
    (b : Buoy M.scale S) (v : σ → Local K A) (r : σ → Room S) : Prop :=
  ∃ model : ∀ i : σ, ModelMaps (v i).val.1 b.r (b.atRoom (r i)),
    ∀ (R : Request K M) (w : ℝ),
    ∃ N : Modulus, w ≤ N.width ∧
    ∃ x : S.Var (b.r (R.reg N)),
      S.cost x ≤ R.budget C N.width ∧
      ∀ i : σ, Center ((r i).play x 1) ∧ size ((r i).play x 1) ^ 2 ≤ R.mass ∧
        Meets R N (v i) (model i) ((r i).play x)

end OAI.NumberTheory.BSD.RADCOM.C02
