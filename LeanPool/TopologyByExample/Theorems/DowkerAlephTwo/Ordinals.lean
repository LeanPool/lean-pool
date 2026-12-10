/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Ordinal combinatorics on `ω₂`: number of steps of minimal walks

This file sets up the ordinal combinatorics behind a ZFC Dowker space of cardinality `ℵ₂`.

* `Omega2` is the well-ordered type of order type `ω₂` and `E` is the set of its points of
  cofinality `ω₁`. We show that `E` is stationary, so Fodor's pressing-down lemma (from Mathlib)
  applies to it (`exists_cofinal_fiber`).
* Points of `E` bound countable sets below them (`exists_bound_of_mem_E`), and below a point
  outside `E` there is a countable cofinal set (`exists_countable_cofinal_of_not_mem_E`).
* For every `η` we fix an injection of the initial segment below `η` into `ω₁`, and let
  `nxt ξ η` be the point of `[ξ, η)` with least code. This plays the role of `min (C_η \ ξ)` for
  a `C`-sequence: the step function is locally constant from the left at every point of `E`
  (`nxt_stable`).
* `rho2 ξ η` is the number of steps of the walk from `η` down to `ξ` along `nxt`, and it is
  additive near points of `E` (`rho2_add`).

## References

* R. R. Carvalho and V. de O. Rodrigues, *A Dowker P-space of cardinality ℵ₂ in ZFC*,
  arXiv:2612.09821v1 (2026), preprint, §2 and Definitions 6.1–6.2, Proposition 6.3 (read in
  full). The file follows that paper with one departure: instead of a `C`-sequence of clubs
  avoiding `E`, each `C_η` is implicitly the set of "record" points of an injection into `ω₁`,
  which has order type at most `ω₁`; Proposition 6.3 only uses that a point of `E` is not an
  accumulation point of `C_η`, and that holds for this choice.
* S. Todorčević, *Walks on ordinals and their characteristics* (the function `ρ₂`), not read.

Part of this file is adapted from the library's `TopologyByExample.Theorems.StationaryOrdinal`
(written by Codex, OpenAI's AI model, working under the direction of David R. MacIver), where the
corresponding lemmas are private and stated for a different cardinal, so they cannot be imported:
the basic facts about `Omega2` (its cofinality, `NoMaxOrder`, the size of initial segments), the
stationarity proof for `E`, the injections `code`, and the idea that the point of least code
above a given point is locally constant from the left at points of large cofinality (there the
"first member of a short enumeration bounding a point"), which is used here for `nxt_stable`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Cardinal Order

namespace TopologyByExample.DowkerAlephTwo

/-- The well-ordered type of order type `ω₂`. -/
abbrev Omega2 : Type := (succ ℵ₁ : Cardinal.{0}).ord.ToType

/-- The well-ordered type of order type `ω₁`. -/
abbrev Omega1 : Type := (ℵ₁ : Cardinal.{0}).ord.ToType

theorem isRegular_succ_aleph_one : (succ ℵ₁ : Cardinal.{0}).IsRegular :=
  isRegular_succ (aleph0_le_aleph 1)

instance : Nonempty Omega2 := Cardinal.nonempty_ord_toType isRegular_succ_aleph_one.ne_zero

theorem cof_omega2 : Order.cof Omega2 = succ ℵ₁ :=
  (Ordinal.cof_toType _).trans isRegular_succ_aleph_one.cof_ord

theorem mk_omega2 : #Omega2 = succ ℵ₁ := by simp [Omega2]

theorem mk_omega1 : #Omega1 = ℵ₁ := by simp [Omega1]

instance : IsRegularCardinalOrder Omega2 where
  type_lt_le_ord_cof := by rw [cof_omega2, Ordinal.type_toType]

theorem aleph0_lt_cof_omega2 : ℵ₀ < Order.cof Omega2 := by
  rw [cof_omega2]
  exact aleph0_lt_aleph_one.trans (lt_succ _)

instance : NoMaxOrder Omega2 where
  exists_gt a := by
    by_contra! h
    have hc : Order.cof Omega2 = 1 := Order.cof_eq_one_iff.mpr ⟨a, h⟩
    exact (aleph0_lt_cof_omega2.trans_le (by rw [hc]; exact one_le_aleph0)).false

/-- Initial segments of `ω₂` have cardinality at most `ℵ₁`. -/
theorem mk_Iio_le (b : Omega2) : #(Iio b) ≤ ℵ₁ := by
  have h := Cardinal.mk_Iio_lt b (by rw [mk_omega2, Ordinal.type_toType])
  rw [mk_omega2] at h
  exact lt_succ_iff.mp h

/-- Initial segments of `ω₁` are countable. -/
theorem countable_Iio_omega1 (c : Omega1) : (Iio c).Countable := by
  have h := Cardinal.mk_Iio_lt c (by rw [mk_omega1, Ordinal.type_toType])
  rw [mk_omega1] at h
  exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp h)

/-- Countable subsets of `ω₂` are bounded. -/
theorem exists_gt_of_countable {S : Set Omega2} (hS : S.Countable) : ∃ b, ∀ s ∈ S, s < b := by
  by_contra h
  have hcof : IsCofinal S := by
    intro x
    by_contra hx
    push Not at hx
    exact h ⟨x, hx⟩
  have h1 := Order.cof_le hcof
  have h2 : #S ≤ ℵ₀ := le_aleph0_iff_set_countable.mpr hS
  exact (aleph0_lt_cof_omega2.trans_le (h1.trans h2)).false

/-- An unbounded subset of `ω₂` is uncountable. -/
theorem not_countable_of_unbounded {S : Set Omega2} (hS : ∀ θ, ∃ s ∈ S, θ < s) :
    ¬ S.Countable := fun hc ↦ by
  obtain ⟨b, hb⟩ := exists_gt_of_countable hc
  obtain ⟨s, hs, hbs⟩ := hS b
  exact (hb s hs).asymm hbs

/-! ### Points of cofinality `ω₁` -/

/-- The points of `ω₂` of cofinality `ω₁`. -/
def E : Set Omega2 := {x | Order.cof (Iio x) = ℵ₁}

/-- A point of `E` bounds every countable set of smaller points strictly below itself. -/
theorem exists_bound_of_mem_E {δ : Omega2} (hδ : δ ∈ E) {S : Set Omega2} (hS : S.Countable)
    (hSδ : ∀ s ∈ S, s < δ) : ∃ γ < δ, ∀ s ∈ S, s < γ := by
  by_contra h
  push Not at h
  let T : Set (Iio δ) := Subtype.val ⁻¹' S
  have hT : IsCofinal T := by
    intro x
    obtain ⟨s, hs, hxs⟩ := h x.val x.property
    exact ⟨⟨s, hSδ s hs⟩, hs, hxs⟩
  have h1 := Order.cof_le hT
  have h2 : #T ≤ ℵ₀ :=
    le_aleph0_iff_set_countable.mpr (hS.preimage Subtype.val_injective)
  have hE : Order.cof (Iio δ) = ℵ₁ := hδ
  rw [hE] at h1
  exact (aleph0_lt_aleph_one.trans_le (h1.trans h2)).false

/-- A point of `E` has a smaller point. -/
theorem exists_lt_of_mem_E {δ : Omega2} (hδ : δ ∈ E) : ∃ γ, γ < δ := by
  have hE : Order.cof (Iio δ) = ℵ₁ := hδ
  have : Nonempty (Iio δ) := Order.cof_ne_zero_iff.mp (by rw [hE]; exact aleph_pos 1 |>.ne')
  obtain ⟨⟨γ, hγ⟩⟩ := this
  exact ⟨γ, hγ⟩

/-- Below a point outside `E` there is a countable cofinal set. -/
theorem exists_countable_cofinal_of_not_mem_E {β : Omega2} (hβ : β ∉ E) :
    ∃ S : Set Omega2, S.Countable ∧ (∀ s ∈ S, s < β) ∧ ∀ γ < β, ∃ s ∈ S, γ ≤ s := by
  obtain ⟨T, hT, hTc⟩ := Order.exists_cof_eq (Iio β)
  have hle : Order.cof (Iio β) ≤ ℵ₁ := (Order.cof_le_cardinalMk (α := Iio β)).trans (mk_Iio_le β)
  have hlt : Order.cof (Iio β) < ℵ₁ := lt_of_le_of_ne hle hβ
  refine ⟨Subtype.val '' T, ?_, ?_, ?_⟩
  · exact (le_aleph0_iff_set_countable.mp (hTc ▸ lt_aleph_one_iff.mp hlt)).image _
  · rintro _ ⟨x, -, rfl⟩
    exact x.property
  · intro γ hγ
    obtain ⟨y, hy, hle⟩ := hT ⟨γ, hγ⟩
    exact ⟨y, ⟨y, hy, rfl⟩, hle⟩

open Ordinal in
/-- The points of cofinality `ω₁` form a stationary subset of `ω₂`. -/
theorem isStationary_E : IsStationary E := by
  classical
  intro C hC
  have ht : (ℵ₁ : Cardinal.{0}).ord < typeLT Omega2 := by
    rw [Ordinal.type_toType]
    exact ord_strictMono (lt_succ _)
  let x : Omega2 := Ordinal.enum (α := Omega2) (· < ·) ⟨(ℵ₁ : Cardinal.{0}).ord, ht⟩
  have hx : Order.cof (Iio x) = ℵ₁ := by
    rw [Order.cof_Iio, Ordinal.typein_enum, isRegular_aleph_one.cof_ord]
  let f := Subtype.val ∘ Order.enum C hC.isCofinal
  have hf := hC.isNormal_enum
  have hn : Nonempty (Iio x) := by
    by_contra! he
    have : IsEmpty (Iio x) := he
    have hzero : Order.cof (Iio x) = 0 := by simp
    exact (aleph_pos 1).ne' (by rw [← hx, hzero])
  have hsup : IsLUB (Iio x) x := by
    refine ⟨fun a ha ↦ ha.le, fun a ha ↦ le_of_not_gt fun hax ↦ ?_⟩
    have top : IsTop (⟨a, hax⟩ : Iio x) := fun z ↦ ha z.property
    have hc : Order.cof (Iio x) = 1 := Order.cof_eq_one_iff.mpr ⟨_, top⟩
    exact (one_lt_aleph0.trans aleph0_lt_aleph_one).ne' (by rw [← hx, hc])
  let g : Iio x → Iio (f x) := fun z ↦ ⟨f z, hf.strictMono z.property⟩
  have hg : StrictMono g := fun _ _ h ↦ hf.strictMono h
  have hcof : IsCofinal (range g) := by
    intro z
    obtain ⟨_, ⟨a, ha, rfl⟩, hz, _⟩ :=
      (hf.leftOrdContinuous (Set.nonempty_coe_sort.mp hn) hsup).exists_between z.property
    exact ⟨g ⟨a, ha⟩, mem_range_self _, hz.le⟩
  exact ⟨f x, (Order.cof_congr_of_strictMono hg hcof).symm.trans hx,
    (Order.enum C hC.isCofinal x).property⟩

/-- **Fodor's lemma on `E`**, in the form used here: a regressive function on `E` is constant on
an unbounded subset of `E`. -/
theorem exists_cofinal_fiber {h : Omega2 → Omega2} (hh : ∀ x ∈ E, h x < x) :
    ∃ a, ∀ θ, ∃ η ∈ E, h η = a ∧ θ < η := by
  obtain ⟨a, ha⟩ := exists_isStationary_preimage_singleton aleph0_lt_cof_omega2.ne'
    isStationary_E hh
  refine ⟨a, fun θ ↦ ?_⟩
  obtain ⟨θ', hθ'⟩ := exists_gt θ
  obtain ⟨η, ⟨hηE, hηa⟩, hle⟩ := ha.isCofinal θ'
  exact ⟨η, hηE, hηa, hθ'.trans_le hle⟩

/-! ### Codes and the step function -/

/-- A fixed injection of the points below `η` into `ω₁`. -/
def code (η : Omega2) : Iio η ↪ Omega1 :=
  ((Cardinal.le_def _ _).mp ((mk_Iio_le η).trans_eq mk_omega1.symm)).some

/-- The next step of the walk from `η` towards `ξ < η`: the point of `[ξ, η)` with least code.
(Defined to be `η` when `η ≤ ξ`.) -/
def nxt (ξ η : Omega2) : Omega2 :=
  if h : ξ < η then
    (Function.argminOn (code η) {y : Iio η | ξ ≤ y.val} ⟨⟨ξ, h⟩, show ξ ≤ ξ from le_rfl⟩ :
      Iio η).val
  else η

theorem nxt_spec {ξ η : Omega2} (h : ξ < η) :
    ∃ hy : nxt ξ η < η, ξ ≤ nxt ξ η ∧
      ∀ y (hy' : y < η), ξ ≤ y → code η ⟨nxt ξ η, hy⟩ ≤ code η ⟨y, hy'⟩ := by
  have hne : ({y : Iio η | ξ ≤ y.val} : Set (Iio η)).Nonempty := ⟨⟨ξ, h⟩, show ξ ≤ ξ from le_rfl⟩
  set m := Function.argminOn (code η) {y : Iio η | ξ ≤ y.val} hne with hm
  have hval : nxt ξ η = m.val := by simp only [nxt, h, ↓reduceDIte, hm]
  have hmem : ξ ≤ m.val := Function.argminOn_mem (code η) _ hne
  refine ⟨hval ▸ m.property, hval ▸ hmem, fun y hy' hξy ↦ ?_⟩
  have hc : code η ⟨nxt ξ η, hval ▸ m.property⟩ = code η m := by
    congr 1
    exact Subtype.ext hval
  rw [hc]
  exact not_lt.mp (Function.not_lt_argminOn (code η) {y : Iio η | ξ ≤ y.val}
    (a := ⟨y, hy'⟩) hξy)

theorem nxt_lt {ξ η : Omega2} (h : ξ < η) : nxt ξ η < η := (nxt_spec h).1

theorem le_nxt {ξ η : Omega2} (h : ξ < η) : ξ ≤ nxt ξ η := (nxt_spec h).2.1

/-- A point of `[ξ, η)` whose code is least is `nxt ξ η`. -/
theorem nxt_eq_of {ξ η y₀ : Omega2} (h : ξ < η) (hy₀ : y₀ < η) (hξy₀ : ξ ≤ y₀)
    (hmin : ∀ y (hy : y < η), ξ ≤ y → code η ⟨y₀, hy₀⟩ ≤ code η ⟨y, hy⟩) :
    nxt ξ η = y₀ := by
  obtain ⟨hy, hξ, hmin'⟩ := nxt_spec h
  have h1 := hmin' y₀ hy₀ hξy₀
  have h2 := hmin (nxt ξ η) hy hξ
  have := (code η).injective (le_antisymm h1 h2)
  exact congrArg Subtype.val this

/-- At a point `δ` of cofinality `ω₁` below `η`, the first step of the walk from `η` is the same
for all `ξ` in a left neighbourhood of `δ`. -/
theorem nxt_stable {δ η : Omega2} (hδ : δ ∈ E) (hδη : δ < η) :
    ∃ γ < δ, ∀ ξ, γ < ξ → ξ ≤ δ → nxt ξ η = nxt δ η := by
  obtain ⟨hy0, hδy0, hmin⟩ := nxt_spec hδη
  set y₀ := nxt δ η with hy₀def
  let S : Set Omega2 := {y | ∃ hy : y < η, code η ⟨y, hy⟩ < code η ⟨y₀, hy0⟩}
  have hSc : S.Countable := by
    have hsub : S ⊆ Subtype.val '' (code η ⁻¹' Iio (code η ⟨y₀, hy0⟩)) := by
      rintro y ⟨hy, hc⟩
      exact ⟨⟨y, hy⟩, hc, rfl⟩
    exact (((countable_Iio_omega1 _).preimage (code η).injective).image _).mono hsub
  have hSδ : ∀ s ∈ S, s < δ := by
    rintro s ⟨hs, hc⟩
    by_contra hle
    push Not at hle
    exact absurd (hmin s hs hle) (not_le.mpr hc)
  obtain ⟨γ, hγδ, hγ⟩ := exists_bound_of_mem_E hδ hSc hSδ
  refine ⟨γ, hγδ, fun ξ hγξ hξδ ↦ ?_⟩
  refine nxt_eq_of (hξδ.trans_lt hδη) hy0 (hξδ.trans hδy0) fun y hy hξy ↦ ?_
  by_contra hlt
  push Not at hlt
  exact absurd ((hγ y ⟨hy, hlt⟩).trans hγξ) (not_lt.mpr hξy)

/-! ### Number of steps -/

/-- `rho2 ξ η` is the number of steps of the walk from `η` down to `ξ` along `nxt`
(and `0` when `η ≤ ξ`). -/
def rho2 (ξ : Omega2) : Omega2 → ℕ :=
  wellFounded_lt.fix fun η IH ↦ if h : ξ < η then 1 + IH (nxt ξ η) (nxt_lt h) else 0

theorem rho2_eq (ξ η : Omega2) :
    rho2 ξ η = if ξ < η then 1 + rho2 ξ (nxt ξ η) else 0 := by
  rw [rho2, WellFounded.fix_eq]
  split_ifs <;> rfl

theorem rho2_of_lt {ξ η : Omega2} (h : ξ < η) : rho2 ξ η = 1 + rho2 ξ (nxt ξ η) := by
  rw [rho2_eq]
  split_ifs
  rfl

theorem rho2_of_le {ξ η : Omega2} (h : η ≤ ξ) : rho2 ξ η = 0 := by
  rw [rho2_eq]
  split_ifs with h'
  · exact absurd h' (not_lt.mpr h)
  · rfl

@[simp]
theorem rho2_self (ξ : Omega2) : rho2 ξ ξ = 0 := rho2_of_le le_rfl

theorem one_le_rho2 {ξ η : Omega2} (h : ξ < η) : 1 ≤ rho2 ξ η := by
  rw [rho2_of_lt h]
  omega

/-- **Additivity of `ρ₂`** (Carvalho–Rodrigues, Proposition 6.3): for `δ` of cofinality `ω₁` and
`δ ≤ η`, the walk from `η` to any `ξ` close enough to `δ` from below passes through `δ`. -/
theorem rho2_add {δ : Omega2} (hδ : δ ∈ E) (η : Omega2) (hδη : δ ≤ η) :
    ∃ γ < δ, ∀ ξ, γ < ξ → ξ ≤ δ → rho2 ξ η = rho2 δ η + rho2 ξ δ := by
  induction η using WellFoundedLT.induction with
  | _ η IH =>
  rcases hδη.lt_or_eq with hlt | rfl
  · obtain ⟨γ₁, hγ₁, hst⟩ := nxt_stable hδ hlt
    obtain ⟨γ₀, hγ₀, hIH⟩ := IH (nxt δ η) (nxt_lt hlt) (le_nxt hlt)
    refine ⟨max γ₀ γ₁, max_lt hγ₀ hγ₁, fun ξ hξ hξδ ↦ ?_⟩
    rcases hξδ.lt_or_eq with hξδ' | rfl
    · rw [rho2_of_lt (hξδ'.trans hlt), rho2_of_lt hlt,
        hst ξ (lt_of_le_of_lt (le_max_right _ _) hξ) hξδ,
        hIH ξ (lt_of_le_of_lt (le_max_left _ _) hξ) hξδ]
      omega
    · simp
  · obtain ⟨γ, hγ⟩ := exists_lt_of_mem_E hδ
    exact ⟨γ, hγ, fun ξ _ _ ↦ by simp⟩

end TopologyByExample.DowkerAlephTwo
