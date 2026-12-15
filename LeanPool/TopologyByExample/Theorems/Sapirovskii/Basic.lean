/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.OpenProblems.Definitions
public import LeanPool.TopologyByExample.Cardinals.Basic
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.SuccessorCardinalStages

/-!
# Šapirovskii's theorems: basic notions

This file sets up the vocabulary used for Šapirovskii's theorems on compact Hausdorff spaces.

* `TopologyByExample.Sapirovskii.IsLocalPiBase x 𝒱`: `𝒱` is a local `π`-base at `x`, i.e. a family
  of nonempty open sets such that every open neighbourhood of `x` contains a member of `𝒱`.
  Its relation with the library's `π`-character at a point (`topPiCharacterAt`, and
  `Cardinals.localPiCharacter`, which is the same cardinal) is recorded in
  `topPiCharacterAt_le_iff`, `le_topPiCharacterAt_iff` and `topPiCharacterAt_le_aleph0_iff`.
* `TopologyByExample.Sapirovskii.IsDyadicSystem A B`: an independent family of pairs of disjoint
  closed sets indexed by `ι` (a *dyadic system* in the terminology of Aleksandrov–Ponomarev and
  Šapirovskii): each `A i`, `B i` is closed, `A i ∩ B i = ∅`, and every finite intersection
  `A i₁ ∩ ⋯ ∩ A iₘ ∩ B j₁ ∩ ⋯ ∩ B jₙ` with the `i`'s distinct from the `j`'s is nonempty.
* `TopologyByExample.Sapirovskii.IsRegularIndex ι`: a linear order which, together with
  `WellFoundedLT ι` (assumed separately), has order type a regular uncountable cardinal, expressed
  by cardinalities: `ℵ₀ < #ι`, proper initial segments have fewer than `#ι` elements, and every
  subset of fewer than `#ι` elements is strictly bounded.
  Instances: `isRegularIndex_omegaOne` (`ω₁`) and `isRegularIndex_stage` (the successor `κ⁺` of an
  infinite cardinal `κ`).

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public noncomputable section

open Set Cardinal Order Topology

namespace TopologyByExample.Sapirovskii

universe u v

section PiBase

variable {X : Type u} [TopologicalSpace X]

/-- A family `𝒱` of subsets of `X` is a *local `π`-base* at `x` if its members are nonempty open
sets and every open neighbourhood of `x` contains one of them. -/
def IsLocalPiBase (x : X) (𝒱 : Set (Set X)) : Prop :=
  (∀ V ∈ 𝒱, IsOpen V ∧ V.Nonempty) ∧ ∀ U : Set X, IsOpen U → x ∈ U → ∃ V ∈ 𝒱, V ⊆ U

/-- The family of all nonempty open sets is a local `π`-base at every point. -/
theorem isLocalPiBase_nonempty_open (x : X) :
    IsLocalPiBase x {V : Set X | IsOpen V ∧ V.Nonempty} :=
  ⟨fun _ hV ↦ hV, fun U hU hxU ↦ ⟨U, ⟨hU, x, hxU⟩, Subset.rfl⟩⟩

/-- The library's `topPiCharacterAt` is at most the size of any local `π`-base. -/
theorem topPiCharacterAt_le_mk {x : X} {𝒱 : Set (Set X)} (h : IsLocalPiBase x 𝒱) :
    OpenProblems.topPiCharacterAt X x ≤ #𝒱 :=
  csInf_le (OrderBot.bddBelow _) ⟨𝒱, h.1, h.2, rfl⟩

/-- Some local `π`-base has exactly `topPiCharacterAt X x` members. -/
theorem exists_isLocalPiBase_mk_eq (x : X) :
    ∃ 𝒱 : Set (Set X), IsLocalPiBase x 𝒱 ∧ #𝒱 = OpenProblems.topPiCharacterAt X x := by
  obtain ⟨𝒱, h1, h2, h3⟩ := csInf_mem (s := {κ : Cardinal.{u} | ∃ P : Set (Set X),
    (∀ U ∈ P, IsOpen U ∧ U.Nonempty) ∧ (∀ V, IsOpen V → x ∈ V → ∃ U ∈ P, U ⊆ V) ∧ #P = κ})
    ⟨_, _, (isLocalPiBase_nonempty_open x).1, (isLocalPiBase_nonempty_open x).2, rfl⟩
  exact ⟨𝒱, ⟨h1, h2⟩, h3⟩

/-- `topPiCharacterAt X x ≤ κ` iff some local `π`-base at `x` has at most `κ` members. -/
theorem topPiCharacterAt_le_iff {x : X} {κ : Cardinal.{u}} :
    OpenProblems.topPiCharacterAt X x ≤ κ ↔ ∃ 𝒱 : Set (Set X), IsLocalPiBase x 𝒱 ∧ #𝒱 ≤ κ := by
  constructor
  · intro h
    obtain ⟨𝒱, h𝒱, hc⟩ := exists_isLocalPiBase_mk_eq x
    exact ⟨𝒱, h𝒱, hc ▸ h⟩
  · rintro ⟨𝒱, h𝒱, hc⟩
    exact (topPiCharacterAt_le_mk h𝒱).trans hc

/-- `κ ≤ topPiCharacterAt X x` iff every local `π`-base at `x` has at least `κ` members. -/
theorem le_topPiCharacterAt_iff {x : X} {κ : Cardinal.{u}} :
    κ ≤ OpenProblems.topPiCharacterAt X x ↔ ∀ 𝒱 : Set (Set X), IsLocalPiBase x 𝒱 → κ ≤ #𝒱 := by
  constructor
  · intro h 𝒱 h𝒱
    exact h.trans (topPiCharacterAt_le_mk h𝒱)
  · intro h
    obtain ⟨𝒱, h𝒱, hc⟩ := exists_isLocalPiBase_mk_eq x
    exact hc ▸ h 𝒱 h𝒱

/-- `x` has countable `π`-character iff it has a countable local `π`-base. -/
theorem topPiCharacterAt_le_aleph0_iff {x : X} :
    OpenProblems.topPiCharacterAt X x ≤ ℵ₀ ↔
      ∃ 𝒱 : Set (Set X), IsLocalPiBase x 𝒱 ∧ 𝒱.Countable := by
  simp only [topPiCharacterAt_le_iff, Cardinal.le_aleph0_iff_set_countable]

/-- The library's two definitions of the `π`-character at a point agree. -/
theorem localPiCharacter_eq_topPiCharacterAt (x : X) :
    Cardinals.localPiCharacter X x = OpenProblems.topPiCharacterAt X x :=
  rfl

/-- The floored tightness of `Cardinals` is the maximum of `ℵ₀` and `topTightness`. -/
theorem tightness_eq_max_topTightness :
    Cardinals.tightness X = max ℵ₀ (OpenProblems.topTightness X) :=
  rfl

/-- If `𝒱` is not a local `π`-base at `x` but consists of nonempty open sets, some open
neighbourhood of `x` contains no member of `𝒱`. -/
theorem exists_open_not_subset_of_not_isLocalPiBase {x : X} {𝒱 : Set (Set X)}
    (h𝒱 : ∀ V ∈ 𝒱, IsOpen V ∧ V.Nonempty) (h : ¬ IsLocalPiBase x 𝒱) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ V ∈ 𝒱, ¬ V ⊆ U := by
  by_contra hno
  push Not at hno
  exact h ⟨h𝒱, hno⟩

end PiBase

section Dyadic

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- A *dyadic system* indexed by `ι` in `X`: pairs `(A i, B i)` of disjoint closed sets which are
independent, i.e. every finite intersection of sets `A i` (`i ∈ F`) and `B j` (`j ∈ G`) with
`F ∩ G = ∅` is nonempty. -/
structure IsDyadicSystem (A B : ι → Set X) : Prop where
  /-- Each `A i` is closed. -/
  isClosed_left : ∀ i, IsClosed (A i)
  /-- Each `B i` is closed. -/
  isClosed_right : ∀ i, IsClosed (B i)
  /-- `A i` and `B i` are disjoint. -/
  disjoint : ∀ i, Disjoint (A i) (B i)
  /-- Independence: finite Boolean combinations are nonempty. -/
  nonempty : ∀ F G : Finset ι, Disjoint F G → ((⋂ i ∈ F, A i) ∩ ⋂ i ∈ G, B i).Nonempty

/-- A dyadic system can be reindexed along an injection. -/
theorem IsDyadicSystem.comp {A B : ι → Set X} (h : IsDyadicSystem A B) {κ : Type*} {e : κ → ι}
    (he : Function.Injective e) : IsDyadicSystem (A ∘ e) (B ∘ e) := by
  classical
  refine ⟨fun i ↦ h.isClosed_left (e i), fun i ↦ h.isClosed_right (e i),
    fun i ↦ h.disjoint (e i), fun F G hFG ↦ ?_⟩
  have hd : Disjoint (F.image e) (G.image e) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hb
    exact Finset.disjoint_left.1 hFG hi (he hji ▸ hj)
  obtain ⟨y, hyA, hyB⟩ := h.nonempty _ _ hd
  refine ⟨y, mem_iInter₂.2 fun i hi ↦ ?_, mem_iInter₂.2 fun i hi ↦ ?_⟩
  · exact mem_iInter₂.1 hyA (e i) (Finset.mem_image_of_mem e hi)
  · exact mem_iInter₂.1 hyB (e i) (Finset.mem_image_of_mem e hi)

end Dyadic

section RegularIndex

/-- A linearly ordered type `ι` is a *regular index* if its order type is a regular uncountable
cardinal: `ι` is uncountable, every proper initial segment has fewer than `#ι` elements, and every
set of fewer than `#ι` elements has a strict upper bound. (Well-foundedness is a separate
assumption, `WellFoundedLT ι`.) -/
structure IsRegularIndex (ι : Type u) [LinearOrder ι] : Prop where
  /-- `ι` is uncountable. -/
  aleph0_lt : ℵ₀ < #ι
  /-- Proper initial segments are small. -/
  mk_Iio_lt : ∀ a : ι, #(Iio a) < #ι
  /-- Small sets are strictly bounded. -/
  exists_gt : ∀ s : Set ι, #s < #ι → ∃ b, ∀ a ∈ s, a < b

variable {ι : Type u} [LinearOrder ι]

namespace IsRegularIndex

variable (hι : IsRegularIndex ι)
include hι

/-- The range of a function on a small type is strictly bounded. -/
theorem exists_gt_range {α : Type u} (hα : #α < #ι) (f : α → ι) : ∃ b, ∀ i, f i < b := by
  obtain ⟨b, hb⟩ := hι.exists_gt (range f) (mk_range_le.trans_lt hα)
  exact ⟨b, fun i ↦ hb _ ⟨i, rfl⟩⟩

/-- A regular index is infinite. -/
theorem infinite : Infinite ι :=
  Cardinal.infinite_iff.2 hι.aleph0_lt.le

/-- A regular index is nonempty. -/
theorem nonempty : Nonempty ι := by
  obtain ⟨b, -⟩ := hι.exists_gt ∅ (by simpa using aleph0_pos.trans hι.aleph0_lt)
  exact ⟨b⟩

/-- Every element of a regular index has a strictly larger one. -/
theorem exists_lt (a : ι) : ∃ b, a < b := by
  obtain ⟨b, hb⟩ := hι.exists_gt {a}
    (by rw [mk_singleton]; exact one_lt_aleph0.trans hι.aleph0_lt)
  exact ⟨b, hb a rfl⟩

/-- Every finite set of indices has a strict upper bound. -/
theorem exists_gt_finset (s : Finset ι) : ∃ b, ∀ a ∈ s, a < b :=
  hι.exists_gt _ ((mk_le_aleph0 (α := (s : Set ι))).trans_lt hι.aleph0_lt)

/-- Finite subsets of a small type form a small type. -/
theorem mk_finset_lt {α : Type u} (hα : #α < #ι) : #(Finset α) < #ι := by
  classical
  calc #(Finset α) ≤ #(List α) := mk_le_of_surjective List.toFinset_surjective
    _ ≤ max ℵ₀ #α := mk_list_le_max α
    _ < #ι := max_lt hι.aleph0_lt hα

/-- `ℕ` is small. -/
theorem mk_ulift_nat_lt : #(ULift.{u} ℕ) < #ι := by
  simpa using hι.aleph0_lt

end IsRegularIndex

/-- `ω₁` is a regular index. -/
theorem isRegularIndex_omegaOne : IsRegularIndex OmegaOne := by
  have hmk : #OmegaOne = aleph 1 := by
    change #(Ordinal.omega 1).ToType = _
    rw [mk_toType, Ordinal.card_omega]
  refine ⟨hmk ▸ aleph0_lt_aleph_one, fun a ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hmk, lt_aleph_one_iff]
    exact le_aleph0_iff_set_countable.2 (OmegaOne.countable_Iio a)
  · rw [hmk] at hs
    have hc : s.Countable := le_aleph0_iff_set_countable.1 (lt_aleph_one_iff.1 hs)
    obtain ⟨m, hm⟩ := OmegaOne.bddAbove_of_countable hc
    obtain ⟨b, hb⟩ := exists_gt m
    exact ⟨b, fun a ha ↦ (hm ha).trans_lt hb⟩

open CardinalFunctions.SuccessorStages in
/-- The initial ordinal of `κ⁺`, for an infinite cardinal `κ`, is a regular index. -/
theorem isRegularIndex_stage {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) : IsRegularIndex (Stage κ) := by
  refine ⟨?_, fun a ↦ ?_, fun s hs ↦ ?_⟩
  · rw [cardinal_stage]; exact hκ.trans_lt (lt_succ κ)
  · rw [cardinal_stage]; exact (cardinal_Iio_le a).trans_lt (lt_succ κ)
  · rw [cardinal_stage, lt_succ_iff] at hs
    obtain ⟨b, hb⟩ := exists_strict_upper_bound hκ hs (fun a : s ↦ a.val)
    exact ⟨b, fun a ha ↦ hb ⟨a, ha⟩⟩

end RegularIndex

end TopologyByExample.Sapirovskii
