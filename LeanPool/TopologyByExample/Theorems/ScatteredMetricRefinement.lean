/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Topology.MetricSpace.Basic
public import LeanPool.TopologyByExample.Axioms.Diamond
public import LeanPool.TopologyByExample.Theorems.Disconnectedness

/-!
# Scattered refinements over a metric target

The transfinite neighbourhood construction for the diamond scattered interval uses a metric
projection and a list of subsets to be accumulated at later stages. The same recursion applies
to other metric targets and other ways of listing subsets.

This file was adapted by Codex (OpenAI's AI model) from code written by Gemini (Google's AI
model) working under the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Order Filter Topology TopologicalSpace Function
open scoped Cardinal

namespace TopologyByExample.Conj3ScatteredNormalZD

open OrdinalCombinatorics

/-- Bottom element on `OmegaOne` from its well-founded linear order. -/
local instance : OrderBot OmegaOne := WellFoundedLT.toOrderBot OmegaOne
/-- Successor order on `OmegaOne` from its well-founded linear order. -/
local instance : SuccOrder OmegaOne := SuccOrder.ofLinearWellFoundedLT OmegaOne

theorem cof_omegaOne_ne_aleph0 : Order.cof OmegaOne ≠ ℵ₀ := by
  simpa only [RudinDowker.cof_index, Nat.cast_zero, zero_add] using
    Cardinal.aleph0_lt_aleph_one.ne'

/-! ### Carrier and ordinal layers -/

/-- A point of the scattered refinement, with its ordinal level and coordinate indices. -/
@[ext]
structure Point where
  /-- The ordinal level at which this point is adjoined. -/
  level : OmegaOne
  /-- The ordinal index of the coordinate in the target. -/
  coordIdx : OmegaOne
  /-- The copy index within the fibre over `(level, coordIdx)`. -/
  copy : ℕ
  /-- The coordinate index appears by this level. -/
  coordIdx_le : coordIdx ≤ level

/-- All points strictly below ordinal level `α`. -/
abbrev below (α : OmegaOne) : Set Point :=
  {p : Point | p.level < α}

/-- All points at ordinal level `α`. -/
abbrev layer (α : OmegaOne) : Set Point :=
  {p : Point | p.level = α}

theorem countable_below (α : OmegaOne) : (below α).Countable := by
  let f : below α → Iio α × Iio α × ℕ := fun p ↦
    (⟨p.val.level, p.property⟩, ⟨p.val.coordIdx, p.val.coordIdx_le.trans_lt p.property⟩, p.val.copy)
  have hf : Injective f := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have h1 : p.level = q.level := congrArg (fun t ↦ t.1.val) h
    have h2 : p.coordIdx = q.coordIdx := congrArg (fun t ↦ t.2.1.val) h
    have h3 : p.copy = q.copy := congrArg (fun t ↦ t.2.2) h
    exact Subtype.ext (Point.ext h1 h2 h3)
  exact Set.countable_coe_iff.1 hf.countable

theorem countable_Iic (α : OmegaOne) : (Iic α).Countable := by
  have hsub : Iic α ⊆ Iio (Order.succ α) := fun _ hx ↦
    mem_Iio.2 (Order.lt_succ_of_le (mem_Iic.1 hx))
  exact (Set.to_countable (Iio (Order.succ α))).mono hsub

theorem countable_layer (α : OmegaOne) : (layer α).Countable := by
  let f : layer α → Iic α × ℕ := fun p ↦
    (⟨p.val.coordIdx, mem_Iic.2 (p.val.coordIdx_le.trans_eq p.property)⟩, p.val.copy)
  have hf : Injective f := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have h1 : p.level = q.level := hp.trans hq.symm
    have h2 : p.coordIdx = q.coordIdx := congrArg (fun t ↦ t.1.val) h
    have h3 : p.copy = q.copy := congrArg (fun t ↦ t.2) h
    exact Subtype.ext (Point.ext h1 h2 h3)
  have : Countable (Iic α) := Set.countable_coe_iff.2 (countable_Iic α)
  exact Set.countable_coe_iff.1 hf.countable

theorem nonempty_equiv_layer (α : OmegaOne) : Nonempty (ℕ ≃ layer α) := by
  have hle : Cardinal.mk (layer α) ≤ ℵ₀ :=
    Cardinal.mk_le_aleph0_iff.2 (Set.countable_coe_iff.2 (countable_layer α))
  let g : ℕ → layer α := fun n ↦ ⟨⟨α, α, n, le_rfl⟩, rfl⟩
  have hg : Injective g := fun _ _ h ↦ congrArg (fun p ↦ p.val.copy) h
  have hge : ℵ₀ ≤ Cardinal.mk (layer α) := by
    simpa only [Cardinal.mk_nat] using Cardinal.mk_le_of_injective hg
  exact Cardinal.eq.1 (by rw [Cardinal.mk_nat]; exact (le_antisymm hle hge).symm)

theorem cardinal_point : Cardinal.mk Point = ℵ₁ := by
  let g : OmegaOne → Point := fun α ↦ ⟨α, α, 0, le_rfl⟩
  have hg : Injective g := fun _ _ h ↦ congrArg Point.level h
  have hge : ℵ₁ ≤ Cardinal.mk Point := by
    have hmk : Cardinal.mk OmegaOne = ℵ₁ := by
      simpa only [Nat.cast_zero, zero_add] using RudinDowker.cardinal_index 0
    exact hmk ▸ Cardinal.mk_le_of_injective hg
  let f : Point → OmegaOne × OmegaOne × ℕ := fun p ↦ (p.level, p.coordIdx, p.copy)
  have hf : Injective f := fun p q h ↦
    Point.ext (congrArg Prod.fst h) (congrArg (fun t ↦ t.2.1) h) (congrArg (fun t ↦ t.2.2) h)
  have hle : Cardinal.mk Point ≤ ℵ₁ := by
    have h1 : Cardinal.mk Point ≤ Cardinal.mk (OmegaOne × OmegaOne × ℕ) :=
      Cardinal.mk_le_of_injective hf
    have hmk : Cardinal.mk OmegaOne = ℵ₁ := by
      simpa only [Nat.cast_zero, zero_add] using RudinDowker.cardinal_index 0
    have h1ne : (ℵ₁ : Cardinal.{0}) ≠ 0 :=
      (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne'
    calc Cardinal.mk Point
        ≤ Cardinal.mk OmegaOne * (Cardinal.mk OmegaOne * Cardinal.mk ℕ) := by
          simpa [Cardinal.mk_prod, Cardinal.lift_id] using h1
      _ = ℵ₁ * (ℵ₁ * ℵ₀) := by rw [hmk, Cardinal.mk_nat]
      _ = ℵ₁ := by
          rw [Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1)
            (Cardinal.aleph0_le_aleph 1) Cardinal.aleph0_ne_zero,
            Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1) le_rfl h1ne]
  exact le_antisymm hle hge

theorem exists_bound_below_of_countable {S : Set Point} (hS : S.Countable) :
    ∃ α : OmegaOne, S ⊆ below α := by
  obtain ⟨α, hα⟩ := exists_bound_of_countable (hS.image Point.level)
  exact ⟨α, fun p hp ↦ hα (mem_image_of_mem Point.level hp)⟩

/-! ### Stage-by-stage invariants and transfinite construction -/

/-- Restrict a neighbourhood family `N` to `below α`, assigning `{q}` elsewhere. -/
def restrictBelow (α : OmegaOne) (N : Point → ℕ → Set Point) (q : Point) (k : ℕ) : Set Point :=
  if q.level < α then N q k else {q}

theorem restrictBelow_of_lt {α : OmegaOne} {N : Point → ℕ → Set Point} {q : Point}
    (hq : q.level < α) (k : ℕ) : restrictBelow α N q k = N q k := by
  simp [restrictBelow, hq]

theorem restrictBelow_congr {α : OmegaOne} {N₁ N₂ : Point → ℕ → Set Point}
    (heq : ∀ q, q.level < α → ∀ k, N₁ q k = N₂ q k) :
    restrictBelow α N₁ = restrictBelow α N₂ := by
  funext q k
  unfold restrictBelow
  split_ifs with hq
  · exact heq q hq k
  · rfl

/-- Closure of `A` inside `below α` computed from a neighbourhood family `N`. -/
def closureBelow (N : Point → ℕ → Set Point) (α : OmegaOne) (A : Set Point) : Set Point :=
  {w ∈ below α | ∀ k : ℕ, (N w k ∩ A).Nonempty}

/-- The fixed enumeration of `layer α`. -/
def layerEquiv (α : OmegaOne) : ℕ ≃ layer α :=
  Classical.choice (nonempty_equiv_layer α)

/-- A surjection `ℕ → {γ : OmegaOne // γ ≤ α}`. -/
def enumLe (α : OmegaOne) : ℕ → {γ : OmegaOne // γ ≤ α} := by
  have : Countable {γ : OmegaOne // γ ≤ α} := Set.countable_coe_iff.2 (countable_Iic α)
  have : Nonempty {γ : OmegaOne // γ ≤ α} := ⟨⟨α, le_rfl⟩⟩
  exact Classical.choose (exists_surjective_nat {γ : OmegaOne // γ ≤ α})

theorem enumLe_surjective (α : OmegaOne) : Surjective (enumLe α) := by
  have : Countable {γ : OmegaOne // γ ≤ α} := Set.countable_coe_iff.2 (countable_Iic α)
  have : Nonempty {γ : OmegaOne // γ ≤ α} := ⟨⟨α, le_rfl⟩⟩
  exact Classical.choose_spec (exists_surjective_nat {γ : OmegaOne // γ ≤ α})

/-- For `α ≠ ⊥`, a fixed surjection `ℕ → below α`. -/
def enumBelow (α : OmegaOne) (hα : α ≠ ⊥) : ℕ → below α := by
  have : Countable (below α) := Set.countable_coe_iff.2 (countable_below α)
  have hbot : (⊥ : OmegaOne) < α := bot_lt_iff_ne_bot.2 hα
  have : Nonempty (below α) := ⟨⟨⟨⊥, ⊥, 0, le_rfl⟩, hbot⟩⟩
  exact Classical.choose (exists_surjective_nat (below α))

theorem enumBelow_surjective (α : OmegaOne) (hα : α ≠ ⊥) : Surjective (enumBelow α hα) := by
  have : Countable (below α) := Set.countable_coe_iff.2 (countable_below α)
  have hbot : (⊥ : OmegaOne) < α := bot_lt_iff_ne_bot.2 hα
  have : Nonempty (below α) := ⟨⟨⟨⊥, ⊥, 0, le_rfl⟩, hbot⟩⟩
  exact Classical.choose_spec (exists_surjective_nat (below α))

/-- The `m`-th compact clopen piece of the exhaustion of `below α`. -/
def exhaust (N : Point → ℕ → Set Point) (α : OmegaOne) (hα : α ≠ ⊥) (m : ℕ) : Set Point :=
  ⋃ r ∈ Finset.range m, N (enumBelow α hα r).val 0

theorem exhaust_mono {N : Point → ℕ → Set Point} {α : OmegaOne} {hα : α ≠ ⊥} {m m' : ℕ}
    (h : m ≤ m') : exhaust N α hα m ⊆ exhaust N α hα m' :=
  biUnion_subset_biUnion_left (Finset.range_mono h)

theorem mem_exhaust_of_lt {N : Point → ℕ → Set Point} {α : OmegaOne}
    (hα : α ≠ ⊥) {p : Point} (hp : p.level < α) :
    ∃ r : ℕ, N p 0 ⊆ exhaust N α hα (r + 1) := by
  obtain ⟨r, hr⟩ := enumBelow_surjective α hα ⟨p, hp⟩
  refine ⟨r, fun q hq ↦ mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_self r)) ?_⟩
  simpa [hr] using hq


end TopologyByExample.Conj3ScatteredNormalZD

open TopologyByExample.Conj3ScatteredNormalZD

namespace TopologyByExample.CHScattered

open OrdinalCombinatorics

attribute [local instance] Conj3ScatteredNormalZD.instOrderBotOmegaOne
  Conj3ScatteredNormalZD.instSuccOrderOmegaOne

/-- Input to the neighbourhood recursion on the ordinal layers. -/
structure StageData (E : Type) where
  /-- Location of each point in the metric target. -/
  proj : Point → E
  /-- Earlier sets to be accumulated by points on later layers. -/
  guess : OmegaOne → Set Point

variable {E : Type} [PseudoMetricSpace E]

/-- `F` is non-compact near `t` in `below α` (relative to `N`) if no finite union of basic
neighbourhoods `N w 0` (`w ∈ below α`) covers `F ∩ proj⁻¹(ball t (1 / (k + 1)))`. -/
def NonCompactNear (D : StageData E) (N : Point → ℕ → Set Point) (α : OmegaOne)
    (F : Set Point) (t : E) : Prop :=
  ∀ (s : Finset Point) (k : ℕ), (∀ w ∈ s, w.level < α) →
    ∃ a ∈ F, a ∉ (⋃ w ∈ s, N w 0) ∧ dist (D.proj a) t < 1 / (k + 1 : ℝ)

/-- Validity of a neighbourhood family `N` on `below α`. -/
structure ValidBelow (D : StageData E) (N : Point → ℕ → Set Point) (α : OmegaOne) : Prop where
  mem : ∀ p, p.level < α → ∀ k, p ∈ N p k
  anti : ∀ p, p.level < α → ∀ {k k'}, k ≤ k' → N p k' ⊆ N p k
  sub_below : ∀ p, p.level < α → ∀ k, N p k ⊆ below p.level ∪ {p}
  proj_ball : ∀ p, p.level < α → ∀ k, ∀ q ∈ N p k, dist (D.proj q) (D.proj p) < 1 / (k + 1 : ℝ)
  open_like : ∀ p, p.level < α → ∀ k, ∀ q ∈ N p k, ∃ m, N q m ⊆ N p k
  closed_like : ∀ p, p.level < α → ∀ k, ∀ q, q.level < α → q ∉ N p k →
    ∃ m, Disjoint (N q m) (N p k)

/-- Validity of a neighbourhood family `N` on `{p | p.level ≤ α}`. -/
structure ValidLe (D : StageData E) (N : Point → ℕ → Set Point) (α : OmegaOne) : Prop where
  mem : ∀ p, p.level ≤ α → ∀ k, p ∈ N p k
  anti : ∀ p, p.level ≤ α → ∀ {k k'}, k ≤ k' → N p k' ⊆ N p k
  sub_below : ∀ p, p.level ≤ α → ∀ k, N p k ⊆ below p.level ∪ {p}
  proj_ball : ∀ p, p.level ≤ α → ∀ k, ∀ q ∈ N p k, dist (D.proj q) (D.proj p) < 1 / (k + 1 : ℝ)
  open_like : ∀ p, p.level ≤ α → ∀ k, ∀ q ∈ N p k, ∃ m, N q m ⊆ N p k
  closed_like : ∀ p, p.level ≤ α → ∀ k, ∀ q, q.level ≤ α → q ∉ N p k →
    ∃ m, Disjoint (N q m) (N p k)

theorem validBelow_of_forall_validLe {D : StageData E} {N : Point → ℕ → Set Point} {α : OmegaOne}
    (h : ∀ β < α, ValidLe D N β) : ValidBelow D N α where
  mem p hp k := (h p.level hp).mem p le_rfl k
  anti p hp _ _ hle := (h p.level hp).anti p le_rfl hle
  sub_below p hp k := (h p.level hp).sub_below p le_rfl k
  proj_ball p hp k q hq := (h p.level hp).proj_ball p le_rfl k q hq
  open_like p hp k q hq := (h p.level hp).open_like p le_rfl k q hq
  closed_like p hp k q hq hqn :=
    (h (max p.level q.level) (max_lt hp hq)).closed_like p (le_max_left _ _) k q
      (le_max_right _ _) hqn

theorem validBelow_restrictBelow_iff {D : StageData E} {N : Point → ℕ → Set Point}
    {α : OmegaOne} : ValidBelow D (restrictBelow α N) α ↔ ValidBelow D N α := by
  constructor <;> intro hv
  · refine ⟨fun p hp k ↦ by have h := hv.mem p hp k; rwa [restrictBelow_of_lt hp k] at h,
      fun p hp _ _ hle ↦ by
        have h := hv.anti p hp hle
        rwa [restrictBelow_of_lt hp, restrictBelow_of_lt hp] at h,
      fun p hp k ↦ by have h := hv.sub_below p hp k; rwa [restrictBelow_of_lt hp k] at h,
      fun p hp k q hq ↦ hv.proj_ball p hp k q (by rwa [restrictBelow_of_lt hp k]),
      fun p hp k q hq ↦ ?_,
      fun p hp k q hq hnot ↦ ?_⟩
    · have hqR : q ∈ restrictBelow α N p k := by rwa [restrictBelow_of_lt hp k]
      have hq : q.level < α := by
        rcases hv.sub_below p hp k hqR with hlt | rfl
        · exact lt_trans hlt hp
        · exact hp
      obtain ⟨m, hm⟩ := hv.open_like p hp k q hqR
      exact ⟨m, by rwa [restrictBelow_of_lt hq m, restrictBelow_of_lt hp k] at hm⟩
    · have hnotR : q ∉ restrictBelow α N p k := by rwa [restrictBelow_of_lt hp k]
      obtain ⟨m, hm⟩ := hv.closed_like p hp k q hq hnotR
      exact ⟨m, by rwa [restrictBelow_of_lt hq m, restrictBelow_of_lt hp k] at hm⟩
  · refine ⟨fun p hp k ↦ by rw [restrictBelow_of_lt hp k]; exact hv.mem p hp k,
      fun p hp _ _ hle ↦ by
        rw [restrictBelow_of_lt hp, restrictBelow_of_lt hp]; exact hv.anti p hp hle,
      fun p hp k ↦ by rw [restrictBelow_of_lt hp k]; exact hv.sub_below p hp k,
      fun p hp k q hq ↦ hv.proj_ball p hp k q (by rwa [restrictBelow_of_lt hp k] at hq),
      fun p hp k q hq ↦ ?_,
      fun p hp k q hq hnot ↦ ?_⟩
    · rw [restrictBelow_of_lt hp k] at hq
      have hqLt : q.level < α := by
        rcases hv.sub_below p hp k hq with hlt | rfl
        · exact lt_trans hlt hp
        · exact hp
      obtain ⟨m, hm⟩ := hv.open_like p hp k q hq
      exact ⟨m, by rw [restrictBelow_of_lt hqLt m, restrictBelow_of_lt hp k]; exact hm⟩
    · rw [restrictBelow_of_lt hp k] at hnot
      obtain ⟨m, hm⟩ := hv.closed_like p hp k q hq hnot
      exact ⟨m, by rw [restrictBelow_of_lt hq m, restrictBelow_of_lt hp k]; exact hm⟩

theorem exists_disjoint_exhaust_and_ball {D : StageData E} {N : Point → ℕ → Set Point}
    {α : OmegaOne} (hα : α ≠ ⊥) (hv : ValidBelow D N α) (m j : ℕ) (t : E)
    {a : Point} (ha : a.level < α) (han : a ∉ exhaust N α hα m)
    (hdist : dist (D.proj a) t < 1 / (j + 1 : ℝ)) :
    ∃ k : ℕ, Disjoint (N a k) (exhaust N α hα m) ∧
      ∀ u ∈ N a k, dist (D.proj u) t < 1 / (j + 1 : ℝ) := by
  have hex : ∀ r : Fin m, ∃ kr : ℕ, Disjoint (N a kr) (N (enumBelow α hα r.val).val 0) := by
    intro r
    have hnot : a ∉ N (enumBelow α hα r.val).val 0 := fun hmem ↦
      han (mem_biUnion (Finset.mem_range.2 r.isLt) hmem)
    exact hv.closed_like (enumBelow α hα r.val).val (enumBelow α hα r.val).property 0 a ha hnot
  choose kr hkr using hex
  have hδ : 0 < 1 / (j + 1 : ℝ) - dist (D.proj a) t := sub_pos.2 hdist
  obtain ⟨kπ, hkπ⟩ := exists_nat_one_div_lt hδ
  let K : ℕ := max kπ (Finset.univ.sup kr)
  refine ⟨K, ?_, ?_⟩
  · refine disjoint_iUnion₂_right.2 fun r hr ↦ ?_
    have hr' : r < m := Finset.mem_range.1 hr
    have hle : kr ⟨r, hr'⟩ ≤ K :=
      (Finset.le_sup (f := kr) (Finset.mem_univ ⟨r, hr'⟩)).trans (le_max_right _ _)
    exact (hkr ⟨r, hr'⟩).mono_left (hv.anti a ha hle)
  · intro u hu
    have h1 : dist (D.proj u) (D.proj a) < 1 / (kπ + 1 : ℝ) :=
      hv.proj_ball a ha kπ u (hv.anti a ha (le_max_left _ _) hu)
    have htri := dist_triangle (D.proj u) (D.proj a) t
    linarith

/-- One step of the `ℕ`-recursion inside a single ordinal stage `α ≠ ⊥`. -/
def stageStepData (D : StageData E) (N : Point → ℕ → Set Point) (α : OmegaOne) (hα : α ≠ ⊥)
    (hv : ValidBelow D N α) (s prevBound : ℕ) : ℕ × Option (Point × ℕ) := by
  classical
  let ij := Nat.unpair s
  let z : Point := (layerEquiv α ij.1).val
  let γ : OmegaOne := (enumLe α (Nat.unpair ij.2).1).val
  let F : Set Point := closureBelow N α (D.guess γ)
  exact if hnc : NonCompactNear D N α F (D.proj z) then
    let fin : Finset Point := (Finset.range prevBound).image (fun r ↦ (enumBelow α hα r).val)
    have hfin : ∀ w ∈ fin, w.level < α := by
      intro w hw
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hw
      exact (enumBelow α hα r).property
    have hexA : ∃ a ∈ F, a ∉ exhaust N α hα prevBound ∧
        dist (D.proj a) (D.proj z) < 1 / (ij.2 + 1 : ℝ) := by
      obtain ⟨a, haF, haNot, haDist⟩ := hnc fin ij.2 hfin
      refine ⟨a, haF, fun hmem ↦ haNot ?_, haDist⟩
      obtain ⟨r, hr, haN⟩ := mem_iUnion₂.1 hmem
      exact mem_iUnion₂.2 ⟨(enumBelow α hα r).val,
        Finset.mem_image.2 ⟨r, hr, rfl⟩, haN⟩
    let a : Point := Classical.choose hexA
    have haSpec := Classical.choose_spec hexA
    have haLt : a.level < α := haSpec.1.1
    have hkaEx := exists_disjoint_exhaust_and_ball hα hv prevBound ij.2 (D.proj z) haLt
      haSpec.2.1 haSpec.2.2
    let ka : ℕ := Classical.choose hkaEx
    have hraEx := mem_exhaust_of_lt (N := N) hα haLt
    let ra : ℕ := Classical.choose hraEx
    (max (prevBound + 1) (max (s + 1) (ra + 1)), some (a, ka))
  else
    (max (prevBound + 1) (s + 1), none)

/-- The `ℕ`-recursion at stage `α ≠ ⊥`, returning `(bound s, choice s)` at step `s`. -/
def stageRec (D : StageData E) (N : Point → ℕ → Set Point) (α : OmegaOne) (hα : α ≠ ⊥)
    (hv : ValidBelow D N α) : ℕ → ℕ × Option (Point × ℕ)
  | 0 => (0, none)
  | s + 1 => stageStepData D N α hα hv s (stageRec D N α hα hv s).1

/-- The `j`-th chosen piece for the `i`-th point of `layer α` (`α ≠ ⊥`). -/
def stageChoice (D : StageData E) (N : Point → ℕ → Set Point) (α : OmegaOne) (hα : α ≠ ⊥)
    (hv : ValidBelow D N α) (i j : ℕ) : Option (Point × ℕ) :=
  (stageRec D N α hα hv (Nat.pair i j + 1)).2

/-- The `j`-th piece set for the `i`-th point of `layer α` (`α ≠ ⊥`). -/
def stagePiece (D : StageData E) (N : Point → ℕ → Set Point) (α : OmegaOne) (hα : α ≠ ⊥)
    (hv : ValidBelow D N α) (i j : ℕ) : Set Point :=
  match stageChoice D N α hα hv i j with
  | none => ∅
  | some (a, ka) => N a ka

theorem stageRec_bound_ge (D : StageData E) (N : Point → ℕ → Set Point) (α : OmegaOne)
    (hα : α ≠ ⊥) (hv : ValidBelow D N α) (s : ℕ) :
    s ≤ (stageRec D N α hα hv s).1 := by
  cases s with
  | zero => exact le_rfl
  | succ s =>
    change s + 1 ≤ (stageStepData D N α hα hv s (stageRec D N α hα hv s).1).1
    unfold stageStepData
    dsimp only
    split_ifs
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact le_max_right _ _

theorem stageRec_bound_strictMono (D : StageData E) (N : Point → ℕ → Set Point) (α : OmegaOne)
    (hα : α ≠ ⊥) (hv : ValidBelow D N α) :
    StrictMono (fun s ↦ (stageRec D N α hα hv s).1) := by
  refine strictMono_nat_of_lt_succ fun s ↦ ?_
  change (stageRec D N α hα hv s).1 <
    (stageStepData D N α hα hv s (stageRec D N α hα hv s).1).1
  unfold stageStepData
  dsimp only
  split_ifs
  · exact Nat.lt_of_succ_le (le_max_left _ _)
  · exact Nat.lt_of_succ_le (le_max_left _ _)

theorem stageStepData_spec (D : StageData E) (N : Point → ℕ → Set Point) (α : OmegaOne)
    (hα : α ≠ ⊥) (hv : ValidBelow D N α) (s : ℕ) :
    let ij := Nat.unpair s
    let z : Point := (layerEquiv α ij.1).val
    let γ : OmegaOne := (enumLe α (Nat.unpair ij.2).1).val
    let F : Set Point := closureBelow N α (D.guess γ)
    let res := stageRec D N α hα hv (s + 1)
    let prevB := (stageRec D N α hα hv s).1
    (∀ a ka, res.2 = some (a, ka) →
      a ∈ F ∧ a.level < α ∧
      Disjoint (N a ka) (exhaust N α hα prevB) ∧
      N a ka ⊆ exhaust N α hα res.1 ∧
      ∀ u ∈ N a ka, dist (D.proj u) (D.proj z) < 1 / (ij.2 + 1 : ℝ)) ∧
    (NonCompactNear D N α F (D.proj z) → ∃ a ka, res.2 = some (a, ka)) := by
  classical
  dsimp only [stageRec, stageStepData]
  set ij := Nat.unpair s
  set z : Point := (layerEquiv α ij.1).val
  set γ : OmegaOne := (enumLe α (Nat.unpair ij.2).1).val
  set F : Set Point := closureBelow N α (D.guess γ)
  set prevB := (stageRec D N α hα hv s).1
  split_ifs with hnc
  · set fin : Finset Point := (Finset.range prevB).image (fun r ↦ (enumBelow α hα r).val)
    have hfin : ∀ w ∈ fin, w.level < α := by
      intro w hw
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hw
      exact (enumBelow α hα r).property
    have hexA : ∃ a ∈ F, a ∉ exhaust N α hα prevB ∧
        dist (D.proj a) (D.proj z) < 1 / (ij.2 + 1 : ℝ) := by
      obtain ⟨a, haF, haNot, haDist⟩ := hnc fin ij.2 hfin
      refine ⟨a, haF, fun hmem ↦ haNot ?_, haDist⟩
      obtain ⟨r, hr, haN⟩ := mem_iUnion₂.1 hmem
      exact mem_iUnion₂.2 ⟨(enumBelow α hα r).val,
        Finset.mem_image.2 ⟨r, hr, rfl⟩, haN⟩
    set a := Classical.choose hexA
    have haSpec := Classical.choose_spec hexA
    have haLt : a.level < α := haSpec.1.1
    have hkaEx := exists_disjoint_exhaust_and_ball hα hv prevB ij.2 (D.proj z) haLt
      haSpec.2.1 haSpec.2.2
    set ka := Classical.choose hkaEx
    have hkaSpec := Classical.choose_spec hkaEx
    have hraEx := mem_exhaust_of_lt (N := N) hα haLt
    set ra := Classical.choose hraEx
    have hraSpec := Classical.choose_spec hraEx
    constructor
    · intro a' ka' hEq
      have hpair : (a, ka) = (a', ka') := Option.some.inj hEq
      cases hpair
      refine ⟨haSpec.1, haLt, hkaSpec.1, ?_, hkaSpec.2⟩
      exact (hv.anti a haLt (Nat.zero_le ka)).trans
        (hraSpec.trans (exhaust_mono ((le_max_right _ _).trans (le_max_right _ _))))
    · intro _
      exact ⟨a, ka, rfl⟩
  · constructor
    · intro a ka hEq; cases hEq
    · intro h; exact (hnc h).elim

/-- The stage-`α` neighbourhood definition for `p ∈ layer α`, normalized to depend only on `N` on
`below α`. -/
def stageNhd (D : StageData E) (N_raw : Point → ℕ → Set Point) (α : OmegaOne)
    (p : Point) (k : ℕ) : Set Point := by
  classical
  let N_lt := restrictBelow α N_raw
  exact if h : p.level = α then
    if hα : α ≠ ⊥ then
      if hv : ValidBelow D N_lt α then
        {p} ∪ ⋃ j ≥ k, stagePiece D N_lt α hα hv ((layerEquiv α).symm ⟨p, h⟩) j
      else {p}
    else {p}
  else {p}

/-- The well-founded recursion defining the basic neighbourhoods at each level `α`. -/
def layerNhd (D : StageData E) : OmegaOne → Point → ℕ → Set Point :=
  wellFounded_lt.fix fun α prev ↦
    let N_lt : Point → ℕ → Set Point := fun q k ↦
      if h : q.level < α then prev q.level h q k else {q}
    stageNhd D N_lt α

/-- The global basic neighbourhood `N D p k` of a point `p : Point` at radius index `k : ℕ`. -/
def N (D : StageData E) (p : Point) (k : ℕ) : Set Point :=
  layerNhd D p.level p k

theorem N_eq_stageNhd (D : StageData E) (p : Point) (k : ℕ) :
    N D p k = stageNhd D (N D) p.level p k := by
  have hfix : N D p k =
      stageNhd D (fun q m ↦ if q.level < p.level then N D q m else {q}) p.level p k := by
    unfold N
    conv_lhs => unfold layerNhd
    rw [WellFounded.fix_eq]
    rfl
  rw [hfix]
  unfold stageNhd
  have hres : restrictBelow p.level (fun q m ↦ if q.level < p.level then N D q m else {q}) =
      restrictBelow p.level (N D) :=
    restrictBelow_congr fun q hq m ↦ by simp [hq]
  rw [hres]

theorem stagePiece_disjoint {D : StageData E} {N_lt : Point → ℕ → Set Point} {α : OmegaOne}
    {hα : α ≠ ⊥} {hv : ValidBelow D N_lt α} {i₁ j₁ i₂ j₂ : ℕ}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (stagePiece D N_lt α hα hv i₁ j₁) (stagePiece D N_lt α hα hv i₂ j₂) := by
  have hsne : Nat.pair i₁ j₁ ≠ Nat.pair i₂ j₂ := fun h ↦ hne (by
    have := congrArg Nat.unpair h
    simpa [Nat.unpair_pair] using this)
  wlog hlt : Nat.pair i₁ j₁ < Nat.pair i₂ j₂ generalizing i₁ j₁ i₂ j₂
  · exact (this hne.symm hsne.symm (lt_of_le_of_ne (not_lt.1 hlt) hsne.symm)).symm
  let s₁ := Nat.pair i₁ j₁
  let s₂ := Nat.pair i₂ j₂
  unfold stagePiece stageChoice
  rcases h1 : (stageRec D N_lt α hα hv (s₁ + 1)).2 with _ | ⟨a₁, ka₁⟩
  · simp
  · rcases h2 : (stageRec D N_lt α hα hv (s₂ + 1)).2 with _ | ⟨a₂, ka₂⟩
    · simp
    · have hs1 := (stageStepData_spec D N_lt α hα hv s₁).1 a₁ ka₁ h1
      have hs2 := (stageStepData_spec D N_lt α hα hv s₂).1 a₂ ka₂ h2
      have hle : (stageRec D N_lt α hα hv (s₁ + 1)).1 ≤ (stageRec D N_lt α hα hv s₂).1 :=
        (stageRec_bound_strictMono D N_lt α hα hv).monotone (Nat.succ_le_of_lt hlt)
      exact hs2.2.2.1.symm.mono_left (hs1.2.2.2.1.trans (exhaust_mono hle))

private theorem validLe_step_closed_like (D : StageData E) (α : OmegaOne)
    (hv : ValidBelow D (N D) α) :
    ∀ p, p.level ≤ α → ∀ k, ∀ q, q.level ≤ α → q ∉ N D p k →
      ∃ m, Disjoint (N D q m) (N D p k) := by
  have hvR : ValidBelow D (restrictBelow α (N D)) α := validBelow_restrictBelow_iff.2 hv
  have hN_layer : ∀ (p : Point) (hp : p.level = α) (k : ℕ),
      N D p k = if hα : α ≠ ⊥ then
        {p} ∪ ⋃ j ≥ k, stagePiece D (restrictBelow α (N D)) α hα hvR
          ((layerEquiv α).symm ⟨p, hp⟩) j
      else {p} := by
    intro p hp k
    rw [N_eq_stageNhd]
    subst hp
    unfold stageNhd
    simp only [dite_true]
    split_ifs with hα
    · simp
    · rfl
  have hpiece_eq : ∀ (hα : α ≠ ⊥) i j,
      stagePiece D (restrictBelow α (N D)) α hα hvR i j =
        match stageChoice D (restrictBelow α (N D)) α hα hvR i j with
        | none => ∅
        | some (a, ka) => N D a ka := by
    intro hα i j
    unfold stagePiece
    rcases hc : stageChoice D (restrictBelow α (N D)) α hα hvR i j with _ | ⟨a, ka⟩
    · rfl
    · have hspec := (stageStepData_spec D (restrictBelow α (N D)) α hα hvR (Nat.pair i j)).1
        a ka hc
      exact restrictBelow_of_lt hspec.2.1 ka
  have hpiece_sub_below : ∀ (hα : α ≠ ⊥) i j,
      stagePiece D (restrictBelow α (N D)) α hα hvR i j ⊆ below α := by
    intro hα i j
    rw [hpiece_eq]
    rcases hc : stageChoice D (restrictBelow α (N D)) α hα hvR i j with _ | ⟨a, ka⟩
    · exact empty_subset _
    · have hspec := (stageStepData_spec D (restrictBelow α (N D)) α hα hvR (Nat.pair i j)).1
        a ka hc
      intro q hq
      rcases hv.sub_below a hspec.2.1 ka hq with hlt | rfl
      · exact lt_trans hlt hspec.2.1
      · exact hspec.2.1
  intro p hp k q hq hqn
  rcases lt_or_eq_of_le hp with hplt | hpeq <;> rcases lt_or_eq_of_le hq with hqlt | hqeq
  · exact hv.closed_like p hplt k q hqlt hqn
  · have hα : α ≠ ⊥ := ne_of_gt (bot_le.trans_lt hplt)
    obtain ⟨rp, hrp⟩ := mem_exhaust_of_lt (N := restrictBelow α (N D)) hα hplt
    have hNp_sub : N D p k ⊆ exhaust (restrictBelow α (N D)) α hα (rp + 1) := by
      have h1 : N D p k ⊆ N D p 0 := hv.anti p hplt (Nat.zero_le k)
      rw [← restrictBelow_of_lt (N := N D) hplt 0] at h1
      exact h1.trans hrp
    refine ⟨rp + 1, ?_⟩
    rw [hN_layer q hqeq (rp + 1), dite_eq_left_of_eq_true (eq_true hα)]
    rw [Set.disjoint_left]
    rintro u (rfl | hu) hup
    · exact hqn hup
    · obtain ⟨j, hj, huj⟩ := mem_iUnion₂.1 hu
      have hsge : rp + 1 ≤ (stageRec D (restrictBelow α (N D)) α hα hvR
          (Nat.pair ((layerEquiv α).symm ⟨q, hqeq⟩) j)).1 :=
        (hj.trans (Nat.right_le_pair _ j)).trans
          (stageRec_bound_ge D (restrictBelow α (N D)) α hα hvR _)
      unfold stagePiece at huj
      rcases hc : stageChoice D (restrictBelow α (N D)) α hα hvR
          ((layerEquiv α).symm ⟨q, hqeq⟩) j with _ | ⟨a, ka⟩
      · rw [hc] at huj; exact huj
      · rw [hc] at huj
        have hspec := (stageStepData_spec D (restrictBelow α (N D)) α hα hvR
          (Nat.pair ((layerEquiv α).symm ⟨q, hqeq⟩) j)).1 a ka hc
        exact Set.disjoint_left.1 hspec.2.2.1 huj (exhaust_mono hsge (hNp_sub hup))
  · have hα : α ≠ ⊥ := ne_of_gt (bot_le.trans_lt hqlt)
    obtain ⟨rq, hrq⟩ := mem_exhaust_of_lt (N := restrictBelow α (N D)) hα hqlt
    have hNq_sub : N D q 0 ⊆ exhaust (restrictBelow α (N D)) α hα (rq + 1) := by
      rw [← restrictBelow_of_lt (N := N D) hqlt 0]
      exact hrq
    have hfin : ∀ j : Fin (rq + 1), ∃ mj : ℕ,
        j.val ≥ k → Disjoint (N D q mj)
          (stagePiece D (restrictBelow α (N D)) α hα hvR
            ((layerEquiv α).symm ⟨p, hpeq⟩) j.val) := by
      intro j
      by_cases hjk : j.val ≥ k
      · rw [hpiece_eq]
        rcases hc : stageChoice D (restrictBelow α (N D)) α hα hvR
            ((layerEquiv α).symm ⟨p, hpeq⟩) j.val with _ | ⟨a, ka⟩
        · exact ⟨0, fun _ ↦ disjoint_empty _⟩
        · have hspec := (stageStepData_spec D (restrictBelow α (N D)) α hα hvR
            (Nat.pair ((layerEquiv α).symm ⟨p, hpeq⟩) j.val)).1 a ka hc
          have hq_not_a : q ∉ N D a ka := fun hmem ↦ by
            apply hqn
            rw [hN_layer p hpeq k, dite_eq_left_of_eq_true (eq_true hα)]
            refine Or.inr (mem_iUnion₂.2 ⟨j.val, hjk, ?_⟩)
            rw [hpiece_eq, hc]
            exact hmem
          obtain ⟨mj, hmj⟩ := hv.closed_like a hspec.2.1 ka q hqlt hq_not_a
          exact ⟨mj, fun _ ↦ hmj⟩
      · exact ⟨0, fun h ↦ (hjk h).elim⟩
    choose mj hmj using hfin
    let M : ℕ := Finset.univ.sup mj
    refine ⟨M, ?_⟩
    rw [hN_layer p hpeq k, dite_eq_left_of_eq_true (eq_true hα)]
    rw [Set.disjoint_left]
    rintro u huq (rfl | hup)
    · have hu_lt : u.level < α := by
        rcases hv.sub_below q hqlt M huq with hlt | rfl
        · exact lt_trans hlt hqlt
        · exact hqlt
      exact (ne_of_lt hu_lt) hpeq
    · obtain ⟨j, hjk, huj⟩ := mem_iUnion₂.1 hup
      by_cases hjlt : j < rq + 1
      · have hle : mj ⟨j, hjlt⟩ ≤ M :=
          Finset.le_sup (f := mj) (Finset.mem_univ (⟨j, hjlt⟩ : Fin (rq + 1)))
        exact Set.disjoint_left.1 (hmj ⟨j, hjlt⟩ hjk) (hv.anti q hqlt hle huq) huj
      · have hjge : rq + 1 ≤ j := not_lt.1 hjlt
        have hsge : rq + 1 ≤ (stageRec D (restrictBelow α (N D)) α hα hvR
            (Nat.pair ((layerEquiv α).symm ⟨p, hpeq⟩) j)).1 :=
          (hjge.trans (Nat.right_le_pair _ j)).trans
            (stageRec_bound_ge D (restrictBelow α (N D)) α hα hvR _)
        unfold stagePiece at huj
        rcases hc : stageChoice D (restrictBelow α (N D)) α hα hvR
            ((layerEquiv α).symm ⟨p, hpeq⟩) j with _ | ⟨a, ka⟩
        · rw [hc] at huj; exact huj
        · rw [hc] at huj
          have hspec := (stageStepData_spec D (restrictBelow α (N D)) α hα hvR
            (Nat.pair ((layerEquiv α).symm ⟨p, hpeq⟩) j)).1 a ka hc
          exact Set.disjoint_left.1 hspec.2.2.1 huj
            (exhaust_mono hsge (hNq_sub (hv.anti q hqlt (Nat.zero_le M) huq)))
  · have hqp : q ≠ p := fun h ↦ by
      apply hqn
      rw [h, hN_layer p hpeq k]
      split_ifs
      · exact Or.inl rfl
      · exact rfl
    refine ⟨0, ?_⟩
    rw [hN_layer q hqeq 0, hN_layer p hpeq k]
    split_ifs with hα
    · rw [Set.disjoint_left]
      rintro u (rfl | huq) (rfl | hup)
      · exact hqp rfl
      · obtain ⟨j, _, huj⟩ := mem_iUnion₂.1 hup
        exact (ne_of_lt (hpiece_sub_below hα _ j huj)) hqeq
      · obtain ⟨j, _, huj⟩ := mem_iUnion₂.1 huq
        exact (ne_of_lt (hpiece_sub_below hα _ j huj)) hpeq
      · obtain ⟨j₁, _, huj₁⟩ := mem_iUnion₂.1 huq
        obtain ⟨j₂, _, huj₂⟩ := mem_iUnion₂.1 hup
        have hine : (layerEquiv α).symm ⟨q, hqeq⟩ ≠ (layerEquiv α).symm ⟨p, hpeq⟩ := by
          intro h
          have := (layerEquiv α).symm.injective h
          exact hqp (congrArg Subtype.val this)
        exact Set.disjoint_left.1
          (stagePiece_disjoint (i₁ := (layerEquiv α).symm ⟨q, hqeq⟩) (j₁ := j₁)
            (i₂ := (layerEquiv α).symm ⟨p, hpeq⟩) (j₂ := j₂)
            (fun h ↦ hine (congrArg Prod.fst h)))
          huj₁ huj₂
    · exact disjoint_singleton.2 hqp

/-- All six neighbourhood invariants hold at every ordinal level `α`. -/
theorem validLe_all (D : StageData E) (α : OmegaOne) : ValidLe D (N D) α := by
  refine wellFounded_lt.induction α fun α ih ↦ ?_
  have hv : ValidBelow D (N D) α := validBelow_of_forall_validLe ih
  have hvR : ValidBelow D (restrictBelow α (N D)) α := validBelow_restrictBelow_iff.2 hv
  have hN_layer : ∀ (p : Point) (hp : p.level = α) (k : ℕ),
      N D p k = if hα : α ≠ ⊥ then
        {p} ∪ ⋃ j ≥ k, stagePiece D (restrictBelow α (N D)) α hα hvR
          ((layerEquiv α).symm ⟨p, hp⟩) j
      else {p} := by
    intro p hp k
    rw [N_eq_stageNhd]
    subst hp
    unfold stageNhd
    simp only [dite_true]
    split_ifs with hα
    · simp
    · rfl
  have hpiece_eq : ∀ (hα : α ≠ ⊥) i j,
      stagePiece D (restrictBelow α (N D)) α hα hvR i j =
        match stageChoice D (restrictBelow α (N D)) α hα hvR i j with
        | none => ∅
        | some (a, ka) => N D a ka := by
    intro hα i j
    unfold stagePiece
    rcases hc : stageChoice D (restrictBelow α (N D)) α hα hvR i j with _ | ⟨a, ka⟩
    · rfl
    · have hspec := (stageStepData_spec D (restrictBelow α (N D)) α hα hvR (Nat.pair i j)).1
        a ka hc
      exact restrictBelow_of_lt hspec.2.1 ka
  have hpiece_sub_below : ∀ (hα : α ≠ ⊥) i j,
      stagePiece D (restrictBelow α (N D)) α hα hvR i j ⊆ below α := by
    intro hα i j
    rw [hpiece_eq]
    rcases hc : stageChoice D (restrictBelow α (N D)) α hα hvR i j with _ | ⟨a, ka⟩
    · exact empty_subset _
    · have hspec := (stageStepData_spec D (restrictBelow α (N D)) α hα hvR (Nat.pair i j)).1
        a ka hc
      intro q hq
      rcases hv.sub_below a hspec.2.1 ka hq with hlt | rfl
      · exact lt_trans hlt hspec.2.1
      · exact hspec.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, validLe_step_closed_like D α hv⟩
  · -- mem
    intro p hp k
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact hv.mem p hlt k
    · rw [hN_layer p heq k]
      split_ifs
      · exact Or.inl rfl
      · exact rfl
  · -- anti
    intro p hp k k' hkk'
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact hv.anti p hlt hkk'
    · rw [hN_layer p heq k, hN_layer p heq k']
      split_ifs
      · exact union_subset_union_right _
          (iUnion₂_subset fun j hj ↦ subset_iUnion₂_of_subset j (hkk'.trans hj) Subset.rfl)
      · exact Subset.rfl
  · -- sub_below
    intro p hp k
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact hv.sub_below p hlt k
    · rw [hN_layer p heq k]
      split_ifs with hα
      · rw [heq]
        rintro q (rfl | hq)
        · exact Or.inr rfl
        · obtain ⟨j, _, hqj⟩ := mem_iUnion₂.1 hq
          exact Or.inl (hpiece_sub_below hα _ j hqj)
      · exact subset_union_right
  · -- proj_ball
    intro p hp k q hq
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact hv.proj_ball p hlt k q hq
    · rw [hN_layer p heq k] at hq
      split_ifs at hq with hα
      · rcases hq with rfl | hq
        · simp only [dist_self]; positivity
        · obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 hq
          rw [hpiece_eq] at hqj
          rcases hc : stageChoice D (restrictBelow α (N D)) α hα hvR
              ((layerEquiv α).symm ⟨p, heq⟩) j with _ | ⟨a, ka⟩
          · rw [hc] at hqj; exact hqj.elim
          · rw [hc] at hqj
            have hspec := (stageStepData_spec D (restrictBelow α (N D)) α hα hvR
              (Nat.pair ((layerEquiv α).symm ⟨p, heq⟩) j)).1 a ka hc
            have hunp : Nat.unpair (Nat.pair ((layerEquiv α).symm ⟨p, heq⟩) j) =
                ((layerEquiv α).symm ⟨p, heq⟩, j) := Nat.unpair_pair _ _
            have hz : (layerEquiv α (Nat.unpair
                (Nat.pair ((layerEquiv α).symm ⟨p, heq⟩) j)).1).val = p := by
              rw [hunp]
              simp
            have hlt1 : dist (D.proj q) (D.proj p) < 1 / (j + 1 : ℝ) := by
              have h := hspec.2.2.2.2 q (by rw [restrictBelow_of_lt hspec.2.1 ka]; exact hqj)
              rwa [hz, hunp] at h
            have hle : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 / (k + 1 : ℝ) := by
              apply one_div_le_one_div_of_le (by positivity)
              exact_mod_cast Nat.add_le_add_right hj 1
            exact lt_of_lt_of_le hlt1 hle
      · rcases hq with rfl
        simp only [dist_self]; positivity
  · -- open_like
    intro p hp k q hq
    rcases lt_or_eq_of_le hp with hlt | heq
    · exact hv.open_like p hlt k q hq
    · rw [hN_layer p heq k] at hq ⊢
      split_ifs at hq ⊢ with hα
      · rcases hq with hqp | hq
        · rw [mem_singleton_iff.1 hqp]
          refine ⟨k, ?_⟩
          rw [hN_layer p heq k]
          simp [hα]
        · obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 hq
          rw [hpiece_eq] at hqj
          rcases hc : stageChoice D (restrictBelow α (N D)) α hα hvR
              ((layerEquiv α).symm ⟨p, heq⟩) j with _ | ⟨a, ka⟩
          · rw [hc] at hqj; exact hqj.elim
          · rw [hc] at hqj
            have hspec := (stageStepData_spec D (restrictBelow α (N D)) α hα hvR
              (Nat.pair ((layerEquiv α).symm ⟨p, heq⟩) j)).1 a ka hc
            obtain ⟨m, hm⟩ := hv.open_like a hspec.2.1 ka q hqj
            refine ⟨m, hm.trans fun u hu ↦ Or.inr (mem_iUnion₂.2 ⟨j, hj, ?_⟩)⟩
            rw [hpiece_eq, hc]
            exact hu
      · rw [mem_singleton_iff.1 hq]
        refine ⟨k, ?_⟩
        rw [hN_layer p heq k]
        simp [hα]

/-! ### Global topology and local properties -/

theorem validBelow_all (D : StageData E) (α : OmegaOne) : ValidBelow D (N D) α :=
  validBelow_of_forall_validLe fun β _ ↦ validLe_all D β

theorem mem_N (D : StageData E) (p : Point) (k : ℕ) : p ∈ N D p k :=
  (validLe_all D p.level).mem p le_rfl k

theorem anti_N (D : StageData E) (p : Point) {k k' : ℕ} (h : k ≤ k') :
    N D p k' ⊆ N D p k :=
  (validLe_all D p.level).anti p le_rfl h

theorem sub_below_N (D : StageData E) (p : Point) (k : ℕ) :
    N D p k ⊆ below p.level ∪ {p} :=
  (validLe_all D p.level).sub_below p le_rfl k

theorem proj_ball_N (D : StageData E) (p : Point) (k : ℕ) {q : Point} (hq : q ∈ N D p k) :
    dist (D.proj q) (D.proj p) < 1 / (k + 1 : ℝ) :=
  (validLe_all D p.level).proj_ball p le_rfl k q hq

theorem open_like_N (D : StageData E) (p : Point) (k : ℕ) {q : Point} (hq : q ∈ N D p k) :
    ∃ m : ℕ, N D q m ⊆ N D p k :=
  (validLe_all D p.level).open_like p le_rfl k q hq

theorem closed_like_N (D : StageData E) (p : Point) (k : ℕ) {q : Point} (hq : q ∉ N D p k) :
    ∃ m : ℕ, Disjoint (N D q m) (N D p k) :=
  (validLe_all D (max p.level q.level)).closed_like p (le_max_left _ _) k q
    (le_max_right _ _) hq

/-- The ordinal-layer space associated to a metric projection and a list of subsets. -/
def SpaceOf (_D : StageData E) : Type := Point

/-- The `k`-th basic neighbourhood of `p` viewed as a subset of `SpaceOf D`. -/
def nhdSet (D : StageData E) (p : SpaceOf D) (k : ℕ) : Set (SpaceOf D) := N D p k

/-- The projection from the refined space to its metric target. -/
def projOf (D : StageData E) (p : SpaceOf D) : E := D.proj p

/-- The open initial segment `below α` viewed as a subset of `SpaceOf D`. -/
def belowOf (D : StageData E) (α : OmegaOne) : Set (SpaceOf D) := below α

/-- The topology on `SpaceOf D`, generated by the neighbourhood bases `nhdSet D p k`. -/
instance instTopologicalSpaceSpaceOf (D : StageData E) : TopologicalSpace (SpaceOf D) where
  IsOpen s := ∀ p ∈ s, ∃ k : ℕ, nhdSet D p k ⊆ s
  isOpen_univ := fun _ _ ↦ ⟨0, subset_univ _⟩
  isOpen_inter s t hs ht := fun p ⟨hps, hpt⟩ ↦ by
    obtain ⟨k₁, hk₁⟩ := hs p hps
    obtain ⟨k₂, hk₂⟩ := ht p hpt
    exact ⟨max k₁ k₂, fun q hq ↦
      ⟨hk₁ (anti_N D p (le_max_left _ _) hq), hk₂ (anti_N D p (le_max_right _ _) hq)⟩⟩
  isOpen_sUnion S hS := fun p ⟨s, hsS, hps⟩ ↦ by
    obtain ⟨k, hk⟩ := hS s hsS p hps
    exact ⟨k, hk.trans (subset_sUnion_of_mem hsS)⟩

theorem isOpen_nhdSet (D : StageData E) (p : SpaceOf D) (k : ℕ) :
    IsOpen (nhdSet D p k) :=
  fun _ hq ↦ open_like_N D p k hq

theorem isClosed_nhdSet (D : StageData E) (p : SpaceOf D) (k : ℕ) :
    IsClosed (nhdSet D p k) := by
  rw [← isOpen_compl_iff]
  intro q hq
  obtain ⟨m, hm⟩ := closed_like_N D p k hq
  exact ⟨m, hm.subset_compl_right⟩

theorem isClopen_nhdSet (D : StageData E) (p : SpaceOf D) (k : ℕ) :
    IsClopen (nhdSet D p k) :=
  ⟨isClosed_nhdSet D p k, isOpen_nhdSet D p k⟩

theorem nhds_hasBasis_nhdSet (D : StageData E) (p : SpaceOf D) :
    (𝓝 p).HasBasis (fun _ : ℕ ↦ True) (fun k ↦ nhdSet D p k) := by
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨k, _, hks⟩ ↦ ?_⟩⟩
  · obtain ⟨U, hUs, hUo, hpU⟩ := mem_nhds_iff.1 hs
    obtain ⟨k, hk⟩ := hUo p hpU
    exact ⟨k, trivial, hk.trans hUs⟩
  · exact Filter.mem_of_superset ((isOpen_nhdSet D p k).mem_nhds (mem_N D p k)) hks

theorem isOpen_belowOf (D : StageData E) (α : OmegaOne) :
    IsOpen (belowOf D α) := by
  intro p hp
  have hp' : Point.level p < α := hp
  refine ⟨0, (sub_below_N D p 0).trans ?_⟩
  rintro q (hlt | rfl)
  · exact lt_trans (show Point.level q < Point.level p from hlt) hp'
  · exact hp'

theorem continuous_projOf (D : StageData E) : Continuous (projOf D) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine Filter.mem_of_superset ((isOpen_nhdSet D p k).mem_nhds (mem_N D p k)) fun q hq ↦ ?_
  exact lt_trans (proj_ball_N D p k hq) hk

theorem isCompact_nhdSet (D : StageData E) (p : SpaceOf D) (k : ℕ) :
    IsCompact (nhdSet D p k) := by
  let P : OmegaOne → Prop := fun α ↦
    ∀ (p : Point), p.level = α → ∀ k : ℕ, IsCompact (nhdSet D p k)
  suffices h : ∀ α, P α from h (Point.level p) p rfl k
  intro α
  refine wellFounded_lt.induction α fun α ih ↦ ?_
  intro p hp k
  have hdef : nhdSet D p k = stageNhd D (N D) p.level p k := N_eq_stageNhd D p k
  rw [hdef]
  subst hp
  unfold stageNhd
  simp only [dite_true]
  split_ifs with hα hvR
  · refine isCompact_iff_finite_subcover.2 fun U hUo hcov ↦ ?_
    have hpU : (p : SpaceOf D) ∈ ⋃ i, U i := hcov (Or.inl rfl)
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hpU
    obtain ⟨m, hm⟩ := hUo i₀ p hi₀
    have hNm : nhdSet D p m ⊆ U i₀ := hm
    have hN_eq : ∀ r, (nhdSet D p r : Set (SpaceOf D)) =
        {(p : SpaceOf D)} ∪ ⋃ j ≥ r,
          (stagePiece D (restrictBelow p.level (N D)) p.level hα hvR
            ((layerEquiv p.level).symm ⟨p, rfl⟩) j : Set (SpaceOf D)) := fun r ↦ by
      have h1 := N_eq_stageNhd D p r
      unfold stageNhd at h1
      rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true hα),
        dite_eq_left_of_eq_true (eq_true hvR)] at h1
      exact h1
    let piece (j : ℕ) : Set (SpaceOf D) :=
      stagePiece D (restrictBelow p.level (N D)) p.level hα hvR
        ((layerEquiv p.level).symm ⟨p, rfl⟩) j
    have hcomp_piece : ∀ j : ℕ, IsCompact (piece j) := fun j ↦ by
      dsimp only [piece, stagePiece]
      rcases hc : stageChoice D (restrictBelow p.level (N D)) p.level hα hvR
          ((layerEquiv p.level).symm ⟨p, rfl⟩) j with _ | ⟨a, ka⟩
      · exact isCompact_empty
      · have hspec := (stageStepData_spec D (restrictBelow p.level (N D)) p.level
          hα hvR (Nat.pair ((layerEquiv p.level).symm ⟨p, rfl⟩) j)).1 a ka hc
        have hEq : (restrictBelow p.level (N D) a ka : Set (SpaceOf D)) = nhdSet D a ka :=
          restrictBelow_of_lt hspec.2.1 ka
        dsimp only
        rw [hEq]
        exact ih a.level hspec.2.1 a rfl ka
    have hfin_union : IsCompact (⋃ j ∈ Finset.Ico k (max k m), piece j) :=
      (Finset.finite_toSet _).isCompact_biUnion fun j _ ↦ hcomp_piece j
    have hsub_cov : (⋃ j ∈ Finset.Ico k (max k m), piece j) ⊆ ⋃ i, U i := by
      intro q hq
      obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 hq
      exact hcov (Or.inr (mem_iUnion₂.2 ⟨j, (Finset.mem_Ico.1 hj).1, hqj⟩))
    obtain ⟨t, ht⟩ := isCompact_iff_finite_subcover.1 hfin_union U hUo hsub_cov
    classical
    refine ⟨insert i₀ t, ?_⟩
    rintro q (rfl | hq)
    · exact mem_iUnion₂.2 ⟨i₀, Finset.mem_insert_self i₀ t, hi₀⟩
    · obtain ⟨j, hjk, hqj⟩ := mem_iUnion₂.1 hq
      by_cases hjm : j < max k m
      · have hqU : q ∈ ⋃ i ∈ t, U i :=
          ht (mem_iUnion₂.2 ⟨j, Finset.mem_Ico.2 ⟨hjk, hjm⟩, hqj⟩)
        obtain ⟨i, hit, hqi⟩ := mem_iUnion₂.1 hqU
        exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_of_mem hit, hqi⟩
      · have hmj : m ≤ j := (le_max_right k m).trans (not_lt.1 hjm)
        have hqNm : q ∈ nhdSet D p m := by
          rw [hN_eq m]
          exact Or.inr (mem_iUnion₂.2 ⟨j, hmj, hqj⟩)
        exact mem_iUnion₂.2 ⟨i₀, Finset.mem_insert_self i₀ t, hNm hqNm⟩
  · exact isCompact_singleton
  · exact isCompact_singleton

/-- `SpaceOf D` is Hausdorff. -/
instance instT2SpaceSpaceOf (D : StageData E) : T2Space (SpaceOf D) := by
  refine ⟨fun p q hpq ↦ ?_⟩
  have hnot : q ∉ nhdSet D p 0 ∨ p ∉ nhdSet D q 0 := by
    by_contra h
    push Not at h
    rcases sub_below_N D p 0 h.1 with hlt1 | hEq1
    · rcases sub_below_N D q 0 h.2 with hlt2 | hEq2
      · exact lt_asymm (show Point.level q < Point.level p from hlt1)
          (show Point.level p < Point.level q from hlt2)
      · exact hpq (mem_singleton_iff.1 hEq2)
    · exact hpq (mem_singleton_iff.1 hEq1).symm
  rcases hnot with hq | hp
  · obtain ⟨m, hm⟩ := closed_like_N D p 0 hq
    exact ⟨nhdSet D p 0, nhdSet D q m, isOpen_nhdSet D p 0, isOpen_nhdSet D q m,
      mem_N D p 0, mem_N D q m, hm.symm⟩
  · obtain ⟨m, hm⟩ := closed_like_N D q 0 hp
    exact ⟨nhdSet D p m, nhdSet D q 0, isOpen_nhdSet D p m, isOpen_nhdSet D q 0,
      mem_N D p m, mem_N D q 0, hm⟩

/-- `SpaceOf D` is zero-dimensional. -/
instance instZeroDimensionalSpaceSpaceOf (D : StageData E) : ZeroDimensionalSpace (SpaceOf D) := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro p
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨W, ⟨hWclop, hpW⟩, hWs⟩ ↦
    Filter.mem_of_superset (hWclop.isOpen.mem_nhds hpW) hWs⟩⟩
  obtain ⟨k, _, hk⟩ := (nhds_hasBasis_nhdSet D p).mem_iff.1 hs
  exact ⟨nhdSet D p k, ⟨isClopen_nhdSet D p k, mem_N D p k⟩, hk⟩

/-- `SpaceOf D` is scattered. -/
instance instScatteredSpaceSpaceOf (D : StageData E) : ScatteredSpace (SpaceOf D) := by
  refine scatteredSpace_iff_exists_isolated.2 fun S hS ↦ ?_
  obtain ⟨_, ⟨p, hpS, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Point.level '' S) (hS.image _)
  refine ⟨p, hpS, nhdSet D p 0, (isOpen_nhdSet D p 0).mem_nhds (mem_N D p 0), ?_⟩
  rintro q ⟨hqN, hqS⟩
  rcases sub_below_N D p 0 hqN with hlt | rfl
  · exact (hmin (Point.level q) ⟨q, hqS, rfl⟩ hlt).elim
  · rfl

/-- The closure-hitting lemma: at stage `α ≠ ⊥`, if `closureBelow (N D) α (D.guess γ)` is
non-compact near `D.proj p` for `p ∈ layer α` and `γ ≤ α`, then every basic neighbourhood
`N D p k` meets `closureBelow (N D) α (D.guess γ)`. -/
theorem hits_closureBelow (D : StageData E) {α γ : OmegaOne} (hα : α ≠ ⊥) (hγα : γ ≤ α)
    {p : Point} (hp : p.level = α)
    (hnc : NonCompactNear D (N D) α (closureBelow (N D) α (D.guess γ)) (D.proj p))
    (k : ℕ) : (N D p k ∩ closureBelow (N D) α (D.guess γ)).Nonempty := by
  have hv : ValidBelow D (N D) α := validBelow_all D α
  have hvR : ValidBelow D (restrictBelow α (N D)) α := validBelow_restrictBelow_iff.2 hv
  obtain ⟨qIdx, hqIdx⟩ := enumLe_surjective α ⟨γ, hγα⟩
  let j : ℕ := Nat.pair qIdx k
  have hkj : k ≤ j := Nat.right_le_pair qIdx k
  let i : ℕ := (layerEquiv α).symm ⟨p, hp⟩
  let s : ℕ := Nat.pair i j
  have hcl_eq : closureBelow (restrictBelow α (N D)) α (D.guess γ) =
      closureBelow (N D) α (D.guess γ) := by
    ext w
    simp only [closureBelow, mem_ofPred_eq, below]
    refine and_congr_right fun hw ↦ forall_congr' fun m ↦ ?_
    rw [restrictBelow_of_lt hw m]
  have hncR : NonCompactNear D (restrictBelow α (N D)) α
      (closureBelow (restrictBelow α (N D)) α (D.guess γ)) (D.proj p) := by
    rw [hcl_eq]
    intro fin m hfin
    obtain ⟨a, haF, haNot, haDist⟩ := hnc fin m hfin
    refine ⟨a, haF, fun hmem ↦ haNot ?_, haDist⟩
    obtain ⟨w, hw, haw⟩ := mem_iUnion₂.1 hmem
    rw [restrictBelow_of_lt (hfin w hw) 0] at haw
    exact mem_iUnion₂.2 ⟨w, hw, haw⟩
  have hspec := stageStepData_spec D (restrictBelow α (N D)) α hα hvR s
  have hunp_s : Nat.unpair s = (i, j) := Nat.unpair_pair i j
  have hunp_j : Nat.unpair j = (qIdx, k) := Nat.unpair_pair qIdx k
  have hz : (layerEquiv α (Nat.unpair s).1).val = p := by
    rw [hunp_s]; simp [i]
  have hγeq : (enumLe α (Nat.unpair (Nat.unpair s).2).1).val = γ := by
    rw [hunp_s, hunp_j, hqIdx]
  have hnc' : NonCompactNear D (restrictBelow α (N D)) α
      (closureBelow (restrictBelow α (N D)) α
        (D.guess (enumLe α (Nat.unpair (Nat.unpair s).2).1).val))
      (D.proj (layerEquiv α (Nat.unpair s).1).val) := by
    rwa [hz, hγeq]
  obtain ⟨a, ka, hc⟩ := hspec.2 hnc'
  have haSpec := hspec.1 a ka hc
  have haF : a ∈ closureBelow (N D) α (D.guess γ) := by
    have := haSpec.1
    rw [hγeq, hcl_eq] at this
    exact this
  refine ⟨a, ?_, haF⟩
  rw [N_eq_stageNhd]
  subst hp
  unfold stageNhd
  rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true hα),
    dite_eq_left_of_eq_true (eq_true hvR)]
  refine Or.inr (mem_iUnion₂.2 ⟨j, hkj, ?_⟩)
  unfold stagePiece stageChoice
  change a ∈ match (stageRec D (restrictBelow p.level (N D)) p.level hα hvR (s + 1)).2 with
    | none => ∅
    | some (a', ka') => restrictBelow p.level (N D) a' ka'
  rw [hc]
  dsimp only
  rw [restrictBelow_of_lt haSpec.2.1 ka]
  exact mem_N D a ka

end TopologyByExample.CHScattered
