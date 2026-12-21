/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section6.FreshStripGeneral
public import LeanPool.AbstractElementaryCategoricity.Section8.OrderSat83
public import LeanPool.AbstractElementaryCategoricity.Section5.SingleModelScheme
public import LeanPool.AbstractElementaryCategoricity.Section8.MarkedPair
public import LeanPool.AbstractElementaryCategoricity.Section7.RetractionPair
public import LeanPool.AbstractElementaryCategoricity.Section7.Results
public import LeanPool.AbstractElementaryCategoricity.Section7.IsolationBound
public import LeanPool.AbstractElementaryCategoricity.Section7.RelativeIsolationTransfer
public import LeanPool.AbstractElementaryCategoricity.Section7.Lemma72Mixed

/-!
# Lemma 8.3: order saturation of the enlargement `J + W`

The sample of Lemma 8.3 lives on `L = F(J + W)`: the strip `W` is inserted into `J` at a genuine gap
`(A, Aᶜ)` (paper: "Insert into `J` a fresh convex strip"; a gap exists in a `κ`-order-saturated `J`,
`ℵ₀ < κ`, by `OrderSat83.infra_83_exists_gap`).  The sample orders must be `κ`-order-saturated.
Here the
enlargement `A + W + Aᶜ` is shown `κ`-saturated whenever `J` and `W` are.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language

namespace AEC

variable {K : AbstractElementaryClass.{u}}

section

variable {X W Y : Type u} [LinearOrder X] [LinearOrder W] [LinearOrder Y]


end


/-- **The saturation demand of a sample** (Lemma 8.3: "Choose the sample with order saturation
above `λ`. Extend the partial matches to embeddings of the entire orders `J_H`, `W_H` into the
respective sample orders"): the base order `J` and the strip `W = J⁺ ∖ J` of the sample order
`J⁺ = J + W` are `κ`-order-saturated, where `W` is the convex complement of `emb[J]`, and the strip
carries an increasing copy `w : J ↪o J⁺` of `J` (Lemma 8.3: "take a long ordinal-indexed sequence
bundling an increasing sequence in each order sort"; the sorts are `J`, `Z` and `W`, so `W` must
contain increasing sequences indexed like those of `J`). The strip sits in a genuine gap of `J`
(paper: "Insert into `J` a fresh convex strip"): there is a `κ`-gap `(A, Aᶜ)` of `J` (`IsGap κ A`:
every set of fewer than `κ` points of `A` is bounded in `A`, every such set of `Aᶜ` bounded below in
`Aᶜ`; in particular `A` has no maximum and `Aᶜ` no minimum), with `emb[A] < W < emb[Aᶜ]`. -/
def StripSat83 (κ : Cardinal.{u}) {J Jp : Type u} [LinearOrder J] [LinearOrder Jp]
    (emb : J ↪o Jp) : Prop :=
  OrderSat83.OrderSaturated κ J ∧ ∃ W : Set Jp, IsConvexRegion W ∧
    (∀ y, y ∈ Set.range emb ∨ y ∈ W) ∧ Disjoint (Set.range emb) W ∧
    OrderSat83.OrderSaturated κ W ∧ (∃ w : J ↪o Jp, ∀ j, w j ∈ W) ∧
    ∃ A : Set J, OrderSat83.IsGap κ A ∧ ∀ y ∈ W, (∀ a ∈ A, emb a < y) ∧ ∀ b, b ∉ A → y < emb b


section Strip

open Cardinal


end Strip

section Sample


end Sample

end AEC
