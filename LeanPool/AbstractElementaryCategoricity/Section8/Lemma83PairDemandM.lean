/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.Lemma83PairTemplateM

/-!
# Lemma 8.3 for the Prop 5.6 scheme: the joint demand, with the mark as designated terms

"Retain at the same time arbitrarily high prescribed order-saturation bounds.  Treat the requested
homogeneous size and the requested order saturation as one cardinal demand."  The saturation of a
sample is read off its chart relations: the largest `κ ≤ #M` such that the `X`-chart with its
chart order is a `κ`-order-saturated linear order.
-/

@[expose] public section

universe u

open Cardinal FirstOrder

namespace AEC

variable {K : AbstractElementaryClass.{u}}

/-- `X`-chart predicate in a `pairLangM3`-structure. -/
def chartXM (E : OrderPresentation K) (n : ℕ) {M : Type u} [(LS83.pairLangM3 E n).Structure M]
    (x : M) :
    Prop :=
  Language.Structure.RelMap (L := LS83.pairLangM3 E n) (Sum.inr (Sum.inl ⟨⟨0⟩, rfl⟩)) ![x]

/-- `X`-chart order in a `pairLangM3`-structure. -/
def chartLtXM (E : OrderPresentation K) (n : ℕ) {M : Type u} [(LS83.pairLangM3 E n).Structure M]
    (x y : M) : Prop :=
  Language.Structure.RelMap (L := LS83.pairLangM3 E n) (Sum.inr (Sum.inr ⟨⟨0⟩, rfl⟩)) ![x, y]


end AEC
