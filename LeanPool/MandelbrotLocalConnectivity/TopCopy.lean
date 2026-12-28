/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Crossing

/-!
# The top theorem from the primitive-copy results of Lyubich

The proof derives the size and tuning facts.
-/

@[expose] public section

open Set Filter Topology Metric Complex

namespace MLC

/--
complex conjugation permutes the prime copies and commutes with tuning; the field `conj` of
`Crossing.RotFacts`. Classical, used without citation in [Jas26b, 14.1].
-/
def ConjFact (T : TuningData) (rot : T.P → ℝ) : Prop :=
  ∃ κ : T.P → T.P,
    ∀ i,
      T.period (κ i) = T.period i ∧
        (T.satellite i → T.satellite (κ i)) ∧
          (T.satellite i → |rot i| < 1 / 2 → rot (κ i) = -rot i) ∧
            ∀ x, T.τ (κ i) (Crossing.conjM x) = Crossing.conjM (T.τ i x)

end MLC
