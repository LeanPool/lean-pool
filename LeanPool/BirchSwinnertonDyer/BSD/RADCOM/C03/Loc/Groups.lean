/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Loc.Defs

/-!
# Grouping coprime places
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place

variable {W : Coh}

/-- The place v groups finitely many coprime places.

The line at negative twist is below every component's such line.
In fact it must be the tensor product, by the coprimality and weight assumptions;
the weaker-looking condition can be simpler to check.
-/
structure Groups (v : W.Place) {ι : Type*} (s : Finset ι) (w : ι → W.Place) : Prop where
  coprime : (s : Set ι).Pairwise fun i j => (w i).Coprime (w j)
  below {i} (hi : i ∈ s) {h} : 0 ≤ h → W.Below (v.line (-h)) ((w i).line (-h))
  weight : v.weight = ∑ i ∈ s, (w i).weight

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
