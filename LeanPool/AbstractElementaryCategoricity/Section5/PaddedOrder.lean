/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.SetTheory.Cardinal.Basic

/-! # Padded order -/

@[expose] public section

namespace AEC
section

universe u

open Cardinal

/-- Lemma 5.4. A linear order is padded when it contains a well-ordered subset of the
same cardinality. Order embeddings of padded orders of eligible cardinality induce arrows
of the working scheme. -/
class IsPadded (I : Type u) [LinearOrder I] : Prop where
  padded : ∃ s : Set I, #s = #I ∧ WellFounded ((· < ·) : s → s → Prop)

end
end AEC
