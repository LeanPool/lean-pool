/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Cost.Tail
public import LeanPool.ABCConjecture.Cost.Stack
public import LeanPool.ABCConjecture.Cost.UpperDefs

/-!
# Price of the stacked tail

Interface for the key saving in Section 12.1, after moving packet legs but
before restoring the other indices (copying masks, sending probe rows and
decoding at T). See also `ABC.Cost.Tail` defining the array.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor NumberField
open Fintype (card)
open Real (log)

/-- For the plan-view sites A,L,M,T, price of the stack of high-discrepancy
terms before restoring the other indices. `HasMid` is needed for the analysis
with two cuts and thus only the size here appears in the budget hypothesis. -/
def TailSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180)

end OAI.NumberTheory.ABC.Cost
