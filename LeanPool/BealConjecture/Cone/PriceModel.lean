/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.ExtendedRiemannHypothesis.Price.Defs

/-! # Price Model in the Cone development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis

/-- The price data at an individual placement in the cone model. -/
structure PriceAt (K : Type) [Field K] where
  /-- The av of `PriceAt`, of type `AbsoluteValue K ℝ`. -/
  av : AbsoluteValue K ℝ
  /-- The price of `PriceAt`, of type `PlanePrice av`. -/
  price : PlanePrice av
  onto : ∀ x : ℝ, 0 < x → ∃ a, av a = x

/-- A cone pricing model equipped with its underlying index data. -/
structure PriceModel where
  /-- The k of `PriceModel`, of type `Type`. -/
  K : Type
  [field : Field K]
  /-- The core of `PriceModel`, of type `PriceAt K`. -/
  core : PriceAt K

attribute [instance] PriceModel.field

namespace PriceAt
variable {K : Type} [Field K] (p : PriceAt K)

theorem ultra : IsNonarchimedean p.av := p.price.ultra

/-- The subring of integers. -/
def int : Subring K where
  carrier := {a | p.av a ≤ 1}
  one_mem' := (map_one p.av).le
  mul_mem' {a b} ha hb := (map_mul p.av a b).le.trans <| (mul_le_of_le_one_left (p.av.nonneg _)
    ha).trans hb
  zero_mem' := (map_zero p.av).le.trans zero_le_one
  add_mem' {a b} ha hb := (p.ultra a b).trans (max_le ha hb)
  neg_mem' {a} ha := (p.av.map_neg a).le.trans ha

theorem mem_int {a : K} : a ∈ p.int ↔ p.av a ≤ 1 := Iff.rfl

/-- The local model of type `PriceModel` used in the cone model. -/
abbrev lab : PriceModel := ⟨K, p⟩

end PriceAt

namespace PriceModel
variable (L : PriceModel)

/-- The av for the cone model, given by `L.core.av`. -/
abbrev av : AbsoluteValue L.K ℝ := L.core.av
/-- The price for the cone model, given by `L.core.price`. -/
abbrev price : PlanePrice L.av := L.core.price
/-- The int for the cone model, given by `L.core.int`. -/
abbrev int : Subring L.K := L.core.int

theorem onto : ∀ x : ℝ, 0 < x → ∃ a, L.av a = x := L.core.onto
theorem ultra : IsNonarchimedean L.av := L.core.ultra
theorem mem_int {a : L.K} : a ∈ L.int ↔ L.av a ≤ 1 := Iff.rfl

end PriceModel
end OAI.NumberTheory.Beal.Cone
