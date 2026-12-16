/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Cost.TailSpec
public import LeanPool.ABCConjecture.Cost.FocusSpec

/-!
# Price of one test's errors: statement

This is the analogue of Lemma "Price of the decoding errors" in §12.1 of
“Witt jets, the abc conjecture, and uniform heights on marked curves”.
See `ABC.Cost.RestoreResult` for `testSpec (h : TailSpec) : TestSpec`.

Compared to the manuscript:

* We postcompose the decoder's column output by the distinguished probe so that
  in the ideal match, the tested stack itself is restored verbatim (tensored
  with a packet wire). See `HasTest`.
* The benchmark uses log probe **row** dimension.
* We state exact inequalities for a one-sided price and master-scale parameters.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Cost

open NumberField

/-- One test with cheap errors. -/
def TestSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n →
    ∀ i : Fin σ.N,
    HasTest R σ.scene.A σ.scene.T (Fin σ.n → r.B) (Fin σ.n → r.V) d.layout
      (r.red ∘ d.U i.val) (r.red ∘ d.C i)
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180)

end OAI.NumberTheory.ABC.Cost
