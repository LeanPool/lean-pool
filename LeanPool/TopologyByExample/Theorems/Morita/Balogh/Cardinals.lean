/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.Defs
public import LeanPool.TopologyByExample.Theorems.KappaDowker.Cardinals

/-!
# Cardinal bookkeeping for Balogh's nonshrinking-cover spaces

Z. Balogh's construction of a normal Morita P-space with a nonshrinking `ω₁`-cover, for a cardinal
`κ ≥ ℵ₁`, has points `2 ^ κ × ω₁` and is built by a recursion of length `2 ^ (2 ^ κ)`. This file
proves the routine cardinal and ordinal facts used for that bookkeeping.

* `Col κ`, the initial ordinal of `2 ^ κ` as a well-ordered type (the columns), and `Stage κ`,
  the initial ordinal of `2 ^ (2 ^ κ)` (the stages). By König's theorem the cofinality of `2 ^ κ`
  exceeds `κ` and that of `2 ^ (2 ^ κ)` exceeds `2 ^ κ`, so every family of at most `κ` columns,
  and every family of at most `2 ^ κ` stages, is strictly bounded above.
* Recurrent enumerations: every nonempty type of size at most `2 ^ κ` (resp. `2 ^ (2 ^ κ)`) can
  be listed along the columns (resp. stages) so that each member occurs at arbitrarily late
  indices.
* The list of requests: the subsets of the columns and the members of any nonempty type `B` of
  size at most `2 ^ (2 ^ κ)` (in the construction, the binary covers of the points) can be listed
  together along the stages, every set of columns exactly once and every member of `B` at
  arbitrarily late stages.
* `#(Set (Col κ × Omega1)) = 2 ^ (2 ^ κ)`, and the same for pairs of such sets, and the bound
  `(2 ^ κ) ^ κ = 2 ^ κ` on sets of at most `κ` columns.

All of this needs only `ℵ₀ ≤ κ`. These are routine supporting facts, proved here for the
formalization of Balogh's paper.

The bounds `exists_toType_above_of_lt_cof` and `mk_Iio_ord_toType_lt` are re-exported from
`TopologyByExample.OpenProblems.Solutions.TbeOp0019.Cardinals`, and the proof of
`exists_recurrent_ord_toType` is adapted from
`TopologyByExample.OpenProblems.Solutions.TbeOp0381.Instance`.

## References

* Z. Balogh, Nonshrinking open covers and K. Morita's duality conjectures, Topology Appl. 115
  (2001) 333–341, §1 (the list of requests and the control triples).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Cardinal Set

namespace TopologyByExample.Morita.Balogh

/-! ## Bounds in the index type of an ordinal -/

export KappaDowker (exists_toType_above_of_lt_cof mk_Iio_ord_toType_lt)

/-- If the initial ordinal of `c` has uncountable cofinality, then for every `a` an injective map
from `c.ord.ToType` to itself takes some value above `a`. -/
theorem exists_lt_of_injective {c : Cardinal.{0}} (hcof : ℵ₀ < c.ord.cof)
    {g : c.ord.ToType → c.ord.ToType} (hg : Function.Injective g) (a : c.ord.ToType) :
    ∃ i, a < g i := by
  by_contra! h
  obtain ⟨d, hd⟩ := exists_toType_above_of_lt_cof (ι := Unit)
    ((Cardinal.mk_le_aleph0 (α := Unit)).trans_lt hcof) fun _ ↦ a
  let g' : c.ord.ToType → Iio d := fun i ↦ ⟨g i, (h i).trans_lt (hd ())⟩
  have hg' : Function.Injective g' := fun i j hij ↦ hg (congrArg Subtype.val hij)
  have hc := Cardinal.mk_le_of_injective hg'
  rw [Cardinal.mk_ord_toType] at hc
  exact (mk_Iio_ord_toType_lt c d).not_ge hc

/-- A recurrent enumeration along the initial ordinal of `c`: every nonempty type of size at most
`c` can be listed so that each member occurs at arbitrarily late indices. -/
theorem exists_recurrent_ord_toType {c : Cardinal.{0}} (hc : ℵ₀ ≤ c) (hcof : ℵ₀ < c.ord.cof)
    (R : Type) [Nonempty R] (hR : #R ≤ c) :
    ∃ r : c.ord.ToType → R, ∀ a : c.ord.ToType, ∀ b : R, ∃ i, a < i ∧ r i = b := by
  have hcard : #(R × c.ord.ToType) = #c.ord.ToType := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    exact Cardinal.mul_eq_right hc hR (Cardinal.mk_ne_zero R)
  let e : R × c.ord.ToType ≃ c.ord.ToType := Classical.choice (Cardinal.eq.1 hcard)
  refine ⟨fun i ↦ (e.symm i).1, fun a b ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_lt_of_injective hcof (g := fun j ↦ e (b, j))
    (fun j k hjk ↦ (Prod.mk.inj (e.injective hjk)).2) a
  exact ⟨_, hi, by simp⟩

/-! ## Columns and stages -/

variable (κ : Cardinal.{0})

/-- The columns: the initial ordinal of `2 ^ κ`, as a well-ordered type. -/
abbrev Col : Type := ((2 : Cardinal.{0}) ^ κ).ord.ToType

/-- The stages: the initial ordinal of `2 ^ (2 ^ κ)`, as a well-ordered type. -/
abbrev Stage : Type := ((2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) ^ κ).ord.ToType

/-- There are `2 ^ κ` columns. -/
theorem mk_col : #(Col κ) = 2 ^ κ := Cardinal.mk_ord_toType _

/-- There are `2 ^ (2 ^ κ)` stages. -/
theorem mk_stage : #(Stage κ) = (2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) ^ κ :=
  Cardinal.mk_ord_toType _

variable {κ}

/-- König's theorem: the cofinality of `2 ^ κ` exceeds `κ`. -/
theorem lt_cof_col (hκ : ℵ₀ ≤ κ) : κ < ((2 : Cardinal.{0}) ^ κ).ord.cof :=
  Cardinal.lt_cof_ord_power hκ one_lt_two

/-- `ℵ₀ < 2 ^ κ`. -/
theorem aleph0_lt_two_power (hκ : ℵ₀ ≤ κ) : ℵ₀ < (2 : Cardinal.{0}) ^ κ :=
  hκ.trans_lt (Cardinal.cantor κ)

/-- `ℵ₁ ≤ 2 ^ κ`. -/
theorem aleph_one_le_two_power (hκ : ℵ₀ ≤ κ) : ℵ₁ ≤ (2 : Cardinal.{0}) ^ κ := by
  rw [← Cardinal.succ_aleph0]
  exact Order.succ_le_of_lt (aleph0_lt_two_power hκ)

/-- `ℵ₀ ≤ 2 ^ (2 ^ κ)`. -/
theorem aleph0_le_lam (hκ : ℵ₀ ≤ κ) : ℵ₀ ≤ (2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) ^ κ :=
  (aleph0_lt_two_power hκ).le.trans (Cardinal.cantor _).le

/-- König's theorem: the cofinality of `2 ^ (2 ^ κ)` exceeds `2 ^ κ`. -/
theorem lt_cof_stage (hκ : ℵ₀ ≤ κ) :
    (2 : Cardinal.{0}) ^ κ < ((2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) ^ κ).ord.cof :=
  Cardinal.lt_cof_ord_power (aleph0_lt_two_power hκ).le one_lt_two

/-- The column type has uncountable cofinality. -/
theorem aleph0_lt_cof_col (hκ : ℵ₀ ≤ κ) : ℵ₀ < ((2 : Cardinal.{0}) ^ κ).ord.cof :=
  hκ.trans_lt (lt_cof_col hκ)

/-- The stage type has uncountable cofinality. -/
theorem aleph0_lt_cof_stage (hκ : ℵ₀ ≤ κ) :
    ℵ₀ < ((2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) ^ κ).ord.cof :=
  (aleph0_lt_two_power hκ).trans (lt_cof_stage hκ)

/-- A family of at most `κ` columns is strictly bounded above. -/
theorem exists_col_above (hκ : ℵ₀ ≤ κ) {ι : Type} (hι : #ι ≤ κ) (f : ι → Col κ) :
    ∃ β : Col κ, ∀ i, f i < β :=
  exists_toType_above_of_lt_cof (hι.trans_lt (lt_cof_col hκ)) f

/-- A set of at most `κ` columns is strictly bounded above. -/
theorem exists_col_above_set (hκ : ℵ₀ ≤ κ) {s : Set (Col κ)} (hs : #s ≤ κ) :
    ∃ β : Col κ, ∀ γ ∈ s, γ < β := by
  obtain ⟨β, hβ⟩ := exists_col_above hκ hs Subtype.val
  exact ⟨β, fun γ hγ ↦ hβ ⟨γ, hγ⟩⟩

/-- A family of at most `2 ^ κ` stages is strictly bounded above. -/
theorem exists_stage_above (hκ : ℵ₀ ≤ κ) {ι : Type} (hι : #ι ≤ 2 ^ κ) (f : ι → Stage κ) :
    ∃ ξ : Stage κ, ∀ i, f i < ξ :=
  exists_toType_above_of_lt_cof (hι.trans_lt (lt_cof_stage hκ)) f

/-- A set of at most `2 ^ κ` stages is strictly bounded above. -/
theorem exists_stage_above_set (hκ : ℵ₀ ≤ κ) {s : Set (Stage κ)} (hs : #s ≤ 2 ^ κ) :
    ∃ ξ : Stage κ, ∀ η ∈ s, η < ξ := by
  obtain ⟨ξ, hξ⟩ := exists_stage_above hκ hs Subtype.val
  exact ⟨ξ, fun η hη ↦ hξ ⟨η, hη⟩⟩

/-- There is no last column. -/
theorem noMaxOrder_col (hκ : ℵ₀ ≤ κ) : NoMaxOrder (Col κ) :=
  ⟨fun a ↦ by
    obtain ⟨b, hb⟩ := exists_col_above hκ ((Cardinal.mk_le_aleph0 (α := Unit)).trans hκ)
      fun _ ↦ a
    exact ⟨b, hb ()⟩⟩

/-- There is no last stage. -/
theorem noMaxOrder_stage (hκ : ℵ₀ ≤ κ) : NoMaxOrder (Stage κ) :=
  ⟨fun a ↦ by
    obtain ⟨b, hb⟩ := exists_stage_above hκ
      ((Cardinal.mk_le_aleph0 (α := Unit)).trans (aleph0_lt_two_power hκ).le) fun _ ↦ a
    exact ⟨b, hb ()⟩⟩

/-! ## Recurrent enumerations -/

/-- A nonempty type of size at most `2 ^ κ` can be listed along the columns so that each member
occurs at arbitrarily late columns. -/
theorem exists_recurrent_col (hκ : ℵ₀ ≤ κ) (R : Type) [Nonempty R] (hR : #R ≤ 2 ^ κ) :
    ∃ r : Col κ → R, ∀ a : Col κ, ∀ b : R, ∃ i, a < i ∧ r i = b :=
  exists_recurrent_ord_toType (aleph0_lt_two_power hκ).le (aleph0_lt_cof_col hκ) R hR

/-- A nonempty type of size at most `2 ^ (2 ^ κ)` can be listed along the stages so that each
member occurs at arbitrarily late stages. -/
theorem exists_recurrent_stage (hκ : ℵ₀ ≤ κ) (R : Type) [Nonempty R]
    (hR : #R ≤ (2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) ^ κ) :
    ∃ r : Stage κ → R, ∀ a : Stage κ, ∀ b : R, ∃ i, a < i ∧ r i = b :=
  exists_recurrent_ord_toType (aleph0_le_lam hκ) (aleph0_lt_cof_stage hκ) R hR

/-- **The list of requests.** For a nonempty type `B` of size at most `2 ^ (2 ^ κ)` there is a
listing `S` of `Set (Col κ) ⊕ B` along the stages in which every set of columns occurs exactly
once and every member of `B` occurs at arbitrarily late stages. -/
theorem exists_request_list (hκ : ℵ₀ ≤ κ) (B : Type) [Nonempty B]
    (hB : #B ≤ (2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) ^ κ) :
    ∃ S : Stage κ → Set (Col κ) ⊕ B,
      (∀ Y : Set (Col κ), ∃! ξ, S ξ = .inl Y) ∧ ∀ (b : B) (a : Stage κ), ∃ ξ, a < ξ ∧ S ξ = .inr b
      := by
  have h0 := aleph0_le_lam hκ
  have hcard : #(Set (Col κ) ⊕ B × Stage κ) = #(Stage κ) := by
    rw [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.mk_set, mk_stage, mk_col]
    simp only [Cardinal.lift_id]
    rw [Cardinal.mul_eq_right h0 hB (Cardinal.mk_ne_zero B), Cardinal.add_eq_self h0]
  let e : Stage κ ≃ Set (Col κ) ⊕ B × Stage κ := Classical.choice (Cardinal.eq.1 hcard.symm)
  let S : Stage κ → Set (Col κ) ⊕ B := fun ξ ↦ (e ξ).map id Prod.fst
  have hS (ξ : Stage κ) (Y : Set (Col κ)) : S ξ = .inl Y ↔ e ξ = .inl Y := by
    constructor
    · intro h
      rcases hξ : e ξ with Y' | ⟨b, η⟩
      · simpa [S, hξ] using h
      · simp [S, hξ] at h
    · intro h
      simp [S, h]
  refine ⟨S, fun Y ↦ ⟨e.symm (.inl Y), by simp [hS], fun ξ hξ ↦ ?_⟩, fun b a ↦ ?_⟩
  · rw [← (hS ξ Y).1 hξ, Equiv.symm_apply_apply]
  · obtain ⟨i, hi⟩ := exists_lt_of_injective (aleph0_lt_cof_stage hκ)
      (g := fun j ↦ e.symm (.inr (b, j)))
      (fun j k hjk ↦ (Prod.mk.inj (Sum.inr_injective (e.symm.injective hjk))).2) a
    exact ⟨_, hi, by simp [S]⟩

/-! ## Counting sets of points -/

/-- There are `2 ^ κ` points `Col κ × Omega1`. -/
theorem mk_col_prod_omega1 (hκ : ℵ₀ ≤ κ) : #(Col κ × Omega1) = 2 ^ κ := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_col, mk_omega1]
  exact Cardinal.mul_eq_left (aleph0_lt_two_power hκ).le (aleph_one_le_two_power hκ)
    (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne'

/-- There are `2 ^ (2 ^ κ)` sets of points. -/
theorem mk_set_col_prod_omega1 (hκ : ℵ₀ ≤ κ) :
    #(Set (Col κ × Omega1)) = (2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) ^ κ := by
  rw [Cardinal.mk_set, mk_col_prod_omega1 hκ]

/-- There are `2 ^ (2 ^ κ)` pairs of sets of points. -/
theorem mk_set_pair_col_prod_omega1 (hκ : ℵ₀ ≤ κ) :
    #(Set (Col κ × Omega1) × Set (Col κ × Omega1)) =
      (2 : Cardinal.{0}) ^ (2 : Cardinal.{0}) ^ κ := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, mk_set_col_prod_omega1 hκ]
  exact Cardinal.mul_eq_self (aleph0_le_lam hκ)

/-- There are at most `2 ^ κ` sets of at most `κ` columns. -/
theorem mk_small_set_col_le (hκ : ℵ₀ ≤ κ) : #{s : Set (Col κ) // #s ≤ κ} ≤ 2 ^ κ := by
  refine (Cardinal.mk_bounded_set_le _ κ).trans_eq ?_
  rw [mk_col, max_eq_left (aleph0_lt_two_power hκ).le, ← Cardinal.power_mul,
    Cardinal.mul_eq_self hκ]

end TopologyByExample.Morita.Balogh
