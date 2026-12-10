/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.EventualBounds
public import LeanPool.TopologyByExample.Theorems.OrdinalCardinalities
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Order.Monotone.Basic

/-!
# Constructing a bounding scale

Transfinite recursion through the initial ordinal of the bounding number
builds a strictly eventually increasing unbounded family. Every function
in the family is itself strictly increasing. At each stage the earlier
functions have a common eventual bound by the minimum defining the bounding
number; the construction also dominates the corresponding member of a
fixed unbounded family. The omega-one witness interface follows from the
same minimum and the uncountable lower bound.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Cardinal Function
open scoped Ordinal

namespace TopologyByExample.CardinalCharacteristics

/-- Any natural-valued function has a strictly increasing pointwise majorant. -/
theorem exists_strictMono_majorant (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, f n ≤ g n := by
  let g : ℕ → ℕ := fun n ↦ Nat.rec (f 0) (fun n x ↦ max (f (n + 1)) (x + 1)) n
  refine ⟨g, strictMono_nat_of_lt_succ (fun n ↦ ?_), ?_⟩
  · exact (Nat.lt_succ_self (g n)).trans_le (le_max_right _ _)
  · intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _

/-- Stages of a bounding scale form the initial ordinal of the bounding number. -/
abbrev BoundingIndex := boundingNumber.ord.ToType

/-- The scale index has exactly the bounding number of elements. -/
theorem cardinal_boundingIndex : #BoundingIndex = boundingNumber := mk_ord_toType _

/-- Each proper initial segment is smaller than the bounding number. -/
theorem cardinal_initial_boundingIndex (a : BoundingIndex) : #(Iio a) < boundingNumber := by
  have he : Cardinal.ord #BoundingIndex = typeLT BoundingIndex := by
    rw [cardinal_boundingIndex, Ordinal.type_toType]
  simpa only [cardinal_boundingIndex] using Cardinal.mk_Iio_lt a he

/-- There is an unbounded family indexed by the initial ordinal of the bounding number. -/
theorem exists_indexed_unbounded : ∃ f : BoundingIndex → ℕ → ℕ, IsUnbounded (range f) := by
  obtain ⟨F, hF, hc⟩ := exists_unbounded_cardinal_eq
  let e : BoundingIndex ≃ F := Classical.choice (Cardinal.eq.mp
    (cardinal_boundingIndex.trans hc.symm))
  refine ⟨fun a ↦ (e a).val, ?_⟩
  have hr : range (fun a ↦ (e a).val) = F := by
    ext f
    constructor
    · rintro ⟨a, rfl⟩
      exact (e a).property
    · intro hf
      obtain ⟨a, ha⟩ := e.surjective ⟨f, hf⟩
      exact ⟨a, congrArg Subtype.val ha⟩
  rwa [hr]

namespace BoundingScale

/-- Every history of earlier functions has an eventual bound. -/
theorem bounded_history (a : BoundingIndex) (old : Iio a → ℕ → ℕ) :
    IsEventuallyBounded (range old) :=
  isEventuallyBounded_of_cardinal_lt (mk_range_le.trans_lt (cardinal_initial_boundingIndex a))

/-- A new increasing function dominates its prescribed target and strictly exceeds the history. -/
theorem exists_next (a : BoundingIndex) (old : Iio a → ℕ → ℕ) (f : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ n, f n ≤ g n) ∧
      ∀ b : Iio a, ∀ᶠ n in atTop, old b n < g n := by
  obtain ⟨h, hh⟩ := bounded_history a old
  obtain ⟨g, hg, hfg⟩ := exists_strictMono_majorant (fun n ↦ max (f n) (h n + 1))
  refine ⟨g, hg, fun n ↦ (le_max_left _ _).trans (hfg n), ?_⟩
  intro b
  filter_upwards [hh (old b) (mem_range_self b)] with n hn
  exact (Nat.lt_succ_of_le hn).trans_le ((le_max_right _ _).trans (hfg n))

/-- The next function is chosen from the proved extension theorem. -/
def next (a : BoundingIndex) (old : Iio a → ℕ → ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  (exists_next a old f).choose

/-- The actual transfinite scale recursion. -/
def family (f : BoundingIndex → ℕ → ℕ) : BoundingIndex → ℕ → ℕ :=
  wellFounded_lt.fix (fun a old ↦ next a (fun b ↦ old b.val b.property) (f a))

/-- The recursion equation records exactly the earlier functions used at a stage. -/
theorem family_eq (f : BoundingIndex → ℕ → ℕ) (a : BoundingIndex) :
    family f a = next a (fun b ↦ family f b.val) (f a) := by
  rw [family, WellFounded.fix_eq]

/-- Each function in the recursion is strictly increasing on the naturals. -/
theorem strictMono_family (f : BoundingIndex → ℕ → ℕ) (a : BoundingIndex) :
    StrictMono (family f a) := by
  rw [family_eq]
  exact (exists_next _ _ _).choose_spec.1

/-- The recursion pointwise dominates each prescribed target. -/
theorem le_family (f : BoundingIndex → ℕ → ℕ) (a : BoundingIndex) (n : ℕ) :
    f a n ≤ family f a n := by
  rw [family_eq]
  exact (exists_next _ _ _).choose_spec.2.1 n

/-- Later functions strictly eventually dominate earlier ones. -/
theorem eventually_lt_family (f : BoundingIndex → ℕ → ℕ)
    {a b : BoundingIndex} (hab : a < b) : ∀ᶠ n in atTop, family f a n < family f b n := by
  rw [family_eq f b]
  exact (exists_next b (fun c ↦ family f c.val) (f b)).choose_spec.2.2 ⟨a, hab⟩

/-- Dominating a prescribed unbounded family keeps the recursion unbounded. -/
theorem unbounded_family {f : BoundingIndex → ℕ → ℕ} (hf : IsUnbounded (range f)) :
    IsUnbounded (range (family f)) := by
  rintro ⟨g, hg⟩
  apply hf
  refine ⟨g, ?_⟩
  rintro h ⟨a, rfl⟩
  have hfa : f a ≤ᶠ[atTop] family f a := Eventually.of_forall (le_family f a)
  exact hfa.trans (hg _ (mem_range_self a))

end BoundingScale

/-- A strictly increasing unbounded scale exists at the bounding number. -/
theorem exists_bounding_scale : ∃ f : BoundingIndex → ℕ → ℕ,
    (∀ a, StrictMono (f a)) ∧
    (∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n) ∧ IsUnbounded (range f) := by
  obtain ⟨f, hf⟩ := exists_indexed_unbounded
  exact ⟨BoundingScale.family f, BoundingScale.strictMono_family f,
    fun _ _ h ↦ BoundingScale.eventually_lt_family f h, BoundingScale.unbounded_family hf⟩

/-- The bounding number is aleph one exactly when an omega-one unbounded family exists. -/
theorem boundingNumber_eq_aleph_one_iff : boundingNumber = aleph 1 ↔
    ∃ f : OmegaOne → ℕ → ℕ, IsUnbounded (range f) := by
  constructor
  · intro hb
    obtain ⟨F, hF, hc⟩ := exists_unbounded_cardinal_eq
    let e : OmegaOne ≃ F := Classical.choice (Cardinal.eq.mp
      (OrdinalCardinalities.omegaOne.trans (hc.trans hb).symm))
    refine ⟨fun a ↦ (e a).val, ?_⟩
    rintro ⟨g, hg⟩
    apply hF
    refine ⟨g, ?_⟩
    intro f hf
    obtain ⟨a, ha⟩ := e.surjective ⟨f, hf⟩
    simpa only [ha] using hg _ (mem_range_self a)
  · rintro ⟨f, hf⟩
    apply le_antisymm _ aleph_one_le_boundingNumber
    exact hf.boundingNumber_le.trans (mk_range_le.trans OrdinalCardinalities.omegaOne.le)

/-- Under b=aleph one the increasing scale can be indexed by the canonical omega one. -/
theorem exists_omegaOne_bounding_scale (hb : boundingNumber = aleph 1) :
    ∃ f : OmegaOne → ℕ → ℕ, (∀ a, StrictMono (f a)) ∧
      (∀ a b, a < b → ∀ᶠ n in atTop, f a n < f b n) ∧ IsUnbounded (range f) := by
  obtain ⟨f, hm, hi, hu⟩ := exists_bounding_scale
  let e : OmegaOne ≃o BoundingIndex := by
    unfold BoundingIndex
    rw [hb, Cardinal.ord_aleph]
    exact OrderIso.refl _
  refine ⟨f ∘ e, fun a ↦ hm (e a), fun a b h ↦ hi _ _ (e.strictMono h), ?_⟩
  rwa [range_comp, e.surjective.range_eq, image_univ]

/-- An unbounded omega-one family can be normalized to a strictly increasing scale. -/
theorem normalize_omegaOne_unbounded {f : OmegaOne → ℕ → ℕ}
    (hf : IsUnbounded (range f)) :
    ∃ g : OmegaOne → ℕ → ℕ, (∀ a, StrictMono (g a)) ∧
      (∀ a b, a < b → ∀ᶠ n in atTop, g a n < g b n) ∧ IsUnbounded (range g) :=
  exists_omegaOne_bounding_scale (boundingNumber_eq_aleph_one_iff.mpr ⟨f, hf⟩)

/-- The bounding number is regular: a smaller cofinal part of a scale remains unbounded. -/
theorem isRegular_boundingNumber : Cardinal.IsRegular boundingNumber := by
  obtain ⟨f, _, hi, hu⟩ := exists_bounding_scale
  obtain ⟨S, hS, hcS⟩ := Ordinal.exists_ord_cof_eq BoundingIndex
  have huS : IsUnbounded (range (fun a : S ↦ f a.val)) := by
    rintro ⟨g, hg⟩
    apply hu
    refine ⟨g, ?_⟩
    rintro z ⟨a, rfl⟩
    obtain ⟨b, hb, hab⟩ := hS a
    have hfb : f a ≤ᶠ[atTop] f b := by
      rcases hab.eq_or_lt with h | h
      · subst b
        exact Eventually.of_forall (fun _ ↦ le_rfl)
      · exact (hi a b h).mono (fun _ h ↦ h.le)
    exact hfb.trans (hg _ (mem_range_self (⟨b, hb⟩ : S)))
  refine ⟨aleph0_lt_boundingNumber.le, ?_⟩
  have hs : #S = boundingNumber.ord.cof := by
    have h := congrArg Ordinal.card hcS
    simpa only [Ordinal.card_type, Cardinal.card_ord, Ordinal.cof_toType] using h
  exact huS.boundingNumber_le.trans (mk_range_le.trans hs.le)

end TopologyByExample.CardinalCharacteristics
