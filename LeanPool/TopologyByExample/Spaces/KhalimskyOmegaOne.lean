/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.UnitInterval
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
public import LeanPool.TopologyByExample.Theorems.ScatteredObstructions
public import LeanPool.TopologyByExample.Theorems.SpecializationPairs

/-!
# The Khalimsky topology on `ω₁ + 1`

We equip `ω₁ + 1 = WithTop OmegaOne` with a Khalimsky-type topology
`TopologyByExample.KhalimskyOmegaOne`:

* Every odd countable ordinal `α` (`OmegaOne.toOrd α % 2 = 1`) is isolated (`{ofOrd α}` is open).
* Every even successor ordinal `α = Order.succ β` requires both its immediate neighbours
  `ofOrd β` and `ofOrd (Order.succ α)` in every open set containing `ofOrd α`.
* Every nonzero limit ordinal `α` (which is even) requires `ofOrd (Order.succ α)` together with an
  open order interval `(β, α)` for some `β < α` in every open set containing `ofOrd α`.
* The bottom ordinal `⊥` requires `ofOrd (Order.succ ⊥)` in every open set containing `ofOrd ⊥`.
* The top point `top` requires a tail `{ofOrd γ | β < γ}` for some `β : OmegaOne` in every open
  set containing `top`.

This space is T₀, not T₁, not normal, countably compact (hence countably metacompact), connected,
locally connected, scattered, strongly connected, not path connected, not biconnected, and not
totally path disconnected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Order unitInterval
open scoped Ordinal

namespace TopologyByExample

/-- The Khalimsky topology on `ω₁ + 1`: a structure wrapping `WithTop OmegaOne` so that the usual
order topology on `WithTop OmegaOne` does not interfere. -/
@[ext]
structure KhalimskyOmegaOne : Type where
  /-- The underlying element of `ω₁ + 1`. -/
  toVal : WithTop OmegaOne

namespace KhalimskyOmegaOne

/-- Embed a countable ordinal into `KhalimskyOmegaOne`. -/
def ofOrd (α : OmegaOne) : KhalimskyOmegaOne :=
  ⟨(α : WithTop OmegaOne)⟩

/-- The top point `ω₁` of `KhalimskyOmegaOne`. -/
def top : KhalimskyOmegaOne :=
  ⟨⊤⟩

theorem ofOrd_injective : Function.Injective ofOrd := fun _ _ h ↦
  WithTop.coe_injective (congrArg KhalimskyOmegaOne.toVal h)

theorem ofOrd_ne_top (α : OmegaOne) : ofOrd α ≠ top := fun h ↦
  WithTop.coe_ne_top (congrArg KhalimskyOmegaOne.toVal h)

/-! ### Parity on countable ordinals -/

/-- A countable ordinal is odd if its ordinal remainder modulo `2` is `1`. -/
def isOdd (α : OmegaOne) : Prop :=
  OmegaOne.toOrd α % 2 = 1

private theorem toOrd_bot : OmegaOne.toOrd (⊥ : OmegaOne) = 0 := by
  change OmegaOne.toOrd (OmegaOne.mk ⟨0, Ordinal.omega_pos 1⟩) = 0
  exact OmegaOne.toOrd_mk _

theorem not_isOdd_bot : ¬isOdd (⊥ : OmegaOne) := by
  rw [isOdd, toOrd_bot, Ordinal.zero_mod]
  exact zero_ne_one

theorem isOdd_succ_iff (α : OmegaOne) : isOdd (Order.succ α) ↔ ¬isOdd α := by
  rw [isOdd, isOdd, OmegaOne.toOrd_succ, Ordinal.add_one_mod_two]
  rcases Ordinal.mod_two_eq_zero_or_one (OmegaOne.toOrd α) with h | h
  · rw [h, zero_add]
    have h12 : (1 : Ordinal) < 2 := by
      rw [← one_add_one_eq_two]
      exact lt_add_of_pos_right (1 : Ordinal) zero_lt_one
    rw [Ordinal.mod_eq_of_lt h12]
    simp
  · rw [h, one_add_one_eq_two, Ordinal.mod_self]
    simp

theorem not_isOdd_of_isSuccLimit {α : OmegaOne} (hα : Order.IsSuccLimit α) : ¬isOdd α := by
  intro hodd
  have hdiv : 2 * (OmegaOne.toOrd α / 2) + 1 = OmegaOne.toOrd α := by
    rw [← hodd]
    exact Ordinal.div_add_mod (OmegaOne.toOrd α) 2
  have hlt : 2 * (OmegaOne.toOrd α / 2) < OmegaOne.toOrd α :=
    (lt_add_of_pos_right (2 * (OmegaOne.toOrd α / 2))
      (zero_lt_one : (0 : Ordinal) < 1)).trans_eq hdiv
  let β : OmegaOne := OmegaOne.mk ⟨2 * (OmegaOne.toOrd α / 2),
    hlt.trans (OmegaOne.toOrd_lt_omega_one α)⟩
  have hβα : β < α := by
    rw [← OmegaOne.toOrd_lt_toOrd, OmegaOne.toOrd_mk]
    exact hlt
  have hsucc_eq : Order.succ β = α := by
    apply OmegaOne.toOrd_injective
    rw [OmegaOne.toOrd_succ, OmegaOne.toOrd_mk]
    exact hdiv
  exact (hα.succ_lt hβα).ne hsucc_eq

/-- Every countable ordinal is either `⊥`, a successor, or a limit ordinal. -/
theorem ord_cases (α : OmegaOne) :
    α = ⊥ ∨ (∃ β : OmegaOne, α = Order.succ β) ∨ Order.IsSuccLimit α := by
  by_cases hbot : α = ⊥
  · exact Or.inl hbot
  · by_cases hlim : Order.IsSuccPrelimit α
    · exact Or.inr (Or.inr ⟨not_isMin_of_lt (bot_lt_iff_ne_bot.mpr hbot), hlim⟩)
    · rw [isSuccPrelimit_iff_succ_lt] at hlim
      push Not at hlim
      obtain ⟨β, hβα, hle⟩ := hlim
      exact Or.inr (Or.inl ⟨β, le_antisymm hle (Order.succ_le_of_lt hβα)⟩)

/-- The smallest odd ordinal `≥ α`. -/
def oddAbove (α : OmegaOne) : OmegaOne :=
  open Classical in if isOdd α then α else Order.succ α

theorem le_oddAbove (α : OmegaOne) : α ≤ oddAbove α := by
  classical
  dsimp only [oddAbove]
  split_ifs
  · exact le_rfl
  · exact Order.le_succ α

theorem isOdd_oddAbove (α : OmegaOne) : isOdd (oddAbove α) := by
  classical
  dsimp only [oddAbove]
  split_ifs with h
  · exact h
  · exact (isOdd_succ_iff α).mpr h

/-- The smallest even ordinal `≥ α`. -/
def evenAbove (α : OmegaOne) : OmegaOne :=
  open Classical in if isOdd α then Order.succ α else α

theorem le_evenAbove (α : OmegaOne) : α ≤ evenAbove α := by
  classical
  dsimp only [evenAbove]
  split_ifs
  · exact Order.le_succ α
  · exact le_rfl

theorem not_isOdd_evenAbove (α : OmegaOne) : ¬isOdd (evenAbove α) := by
  classical
  dsimp only [evenAbove]
  split_ifs with h
  · exact fun h' ↦ (isOdd_succ_iff α).mp h' h
  · exact h

/-! ### The Khalimsky topology on `ω₁ + 1` -/

instance instTopologicalSpace : TopologicalSpace KhalimskyOmegaOne where
  IsOpen U :=
    (top ∈ U → ∃ β : OmegaOne, ∀ γ : OmegaOne, β < γ → ofOrd γ ∈ U) ∧
    (∀ α : OmegaOne, ofOrd α ∈ U → ¬isOdd α →
      ofOrd (Order.succ α) ∈ U ∧
      (∀ β : OmegaOne, α = Order.succ β → ofOrd β ∈ U) ∧
      (Order.IsSuccLimit α → ∃ β < α, ∀ γ : OmegaOne, β < γ → γ < α → ofOrd γ ∈ U))
  isOpen_univ :=
    ⟨fun _ ↦ ⟨⊥, fun _ _ ↦ mem_univ _⟩,
     fun α _ _ ↦ ⟨mem_univ _, fun _ _ ↦ mem_univ _,
       fun hα ↦ ⟨⊥, bot_lt_iff_ne_bot.mpr (fun h ↦ hα.not_isMin (h ▸ isMin_bot)),
         fun _ _ _ ↦ mem_univ _⟩⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ := by
    refine ⟨fun htop ↦ ?_, fun α hα heven ↦ ?_⟩
    · obtain ⟨β₁, hβ₁⟩ := h₁.1 htop.1
      obtain ⟨β₂, hβ₂⟩ := h₂.1 htop.2
      exact ⟨max β₁ β₂, fun γ hγ ↦
        ⟨hβ₁ γ ((le_max_left _ _).trans_lt hγ), hβ₂ γ ((le_max_right _ _).trans_lt hγ)⟩⟩
    · obtain ⟨hs₁, hp₁, hl₁⟩ := h₁.2 α hα.1 heven
      obtain ⟨hs₂, hp₂, hl₂⟩ := h₂.2 α hα.2 heven
      refine ⟨⟨hs₁, hs₂⟩, fun β hβ ↦ ⟨hp₁ β hβ, hp₂ β hβ⟩, fun hlim ↦ ?_⟩
      obtain ⟨β₁, hβ₁lt, hβ₁⟩ := hl₁ hlim
      obtain ⟨β₂, hβ₂lt, hβ₂⟩ := hl₂ hlim
      exact ⟨max β₁ β₂, max_lt hβ₁lt hβ₂lt, fun γ hγ₁ hγ₂ ↦
        ⟨hβ₁ γ ((le_max_left _ _).trans_lt hγ₁) hγ₂,
         hβ₂ γ ((le_max_right _ _).trans_lt hγ₁) hγ₂⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun ⟨U, hUS, htop⟩ ↦ ?_, fun α ⟨U, hUS, hαU⟩ heven ↦ ?_⟩
    · obtain ⟨β, hβ⟩ := (hS U hUS).1 htop
      exact ⟨β, fun γ hγ ↦ ⟨U, hUS, hβ γ hγ⟩⟩
    · obtain ⟨hs, hp, hl⟩ := (hS U hUS).2 α hαU heven
      refine ⟨⟨U, hUS, hs⟩, fun β hβ ↦ ⟨U, hUS, hp β hβ⟩, fun hlim ↦ ?_⟩
      obtain ⟨β, hβlt, hβ⟩ := hl hlim
      exact ⟨β, hβlt, fun γ hγ₁ hγ₂ ↦ ⟨U, hUS, hβ γ hγ₁ hγ₂⟩⟩

theorem isOpen_iff {U : Set KhalimskyOmegaOne} :
    IsOpen U ↔
      (top ∈ U → ∃ β : OmegaOne, ∀ γ : OmegaOne, β < γ → ofOrd γ ∈ U) ∧
      (∀ α : OmegaOne, ofOrd α ∈ U → ¬isOdd α →
        ofOrd (Order.succ α) ∈ U ∧
        (∀ β : OmegaOne, α = Order.succ β → ofOrd β ∈ U) ∧
        (Order.IsSuccLimit α → ∃ β < α, ∀ γ : OmegaOne, β < γ → γ < α → ofOrd γ ∈ U)) :=
  Iff.rfl

instance : Nonempty KhalimskyOmegaOne := ⟨ofOrd ⊥⟩

instance : Nontrivial KhalimskyOmegaOne := ⟨⟨ofOrd ⊥, top, ofOrd_ne_top ⊥⟩⟩

/-- `KhalimskyOmegaOne` is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton KhalimskyOmegaOne :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-! ### Basic open and closed sets -/

/-- Every odd countable ordinal is an open singleton. -/
theorem isOpen_singleton_of_isOdd {α : OmegaOne} (hα : isOdd α) :
    IsOpen ({ofOrd α} : Set KhalimskyOmegaOne) := by
  refine ⟨fun h ↦ (ofOrd_ne_top α h.symm).elim, fun γ hγ heven ↦ ?_⟩
  have heq : γ = α := ofOrd_injective hγ
  exact (heven (heq ▸ hα)).elim

/-- The closed initial segment `{ofOrd γ | γ ≤ α}` up to `α`. -/
def seg (α : OmegaOne) : Set KhalimskyOmegaOne :=
  {x | ∃ γ : OmegaOne, γ ≤ α ∧ x = ofOrd γ}

/-- For every odd `α`, `seg α` is open. -/
theorem isOpen_seg_of_isOdd {α : OmegaOne} (hα : isOdd α) : IsOpen (seg α) := by
  refine ⟨fun ⟨γ, _, hEq⟩ ↦ (ofOrd_ne_top γ hEq.symm).elim, fun γ ⟨δ, hδα, hEq⟩ heven ↦ ?_⟩
  have hγδ : γ = δ := ofOrd_injective hEq
  subst hγδ
  have hlt : γ < α := lt_of_le_of_ne hδα fun h ↦ heven (h ▸ hα)
  refine ⟨⟨Order.succ γ, Order.succ_le_of_lt hlt, rfl⟩,
    fun β hβ ↦ ⟨β, (hβ ▸ Order.lt_succ β).le.trans hδα, rfl⟩,
    fun hlim ↦ ⟨⊥, bot_lt_iff_ne_bot.mpr (fun h ↦ hlim.not_isMin (h ▸ isMin_bot)),
      fun η _ hηγ ↦ ⟨η, hηγ.le.trans hδα, rfl⟩⟩⟩

/-- The strict tail `{ofOrd γ | β < γ} ∪ {top}` above `β`. -/
def tail (β : OmegaOne) : Set KhalimskyOmegaOne :=
  {x | x = top ∨ ∃ γ : OmegaOne, β < γ ∧ x = ofOrd γ}

/-- For every even `β`, `tail β` is open. -/
theorem isOpen_tail_of_not_isOdd {β : OmegaOne} (hβ : ¬isOdd β) : IsOpen (tail β) := by
  refine ⟨fun _ ↦ ⟨β, fun γ hγ ↦ Or.inr ⟨γ, hγ, rfl⟩⟩, fun α hα heven ↦ ?_⟩
  rcases hα with htop | ⟨γ, hβγ, hEq⟩
  · exact (ofOrd_ne_top α htop).elim
  · have hαγ : α = γ := ofOrd_injective hEq
    subst hαγ
    refine ⟨Or.inr ⟨Order.succ α, hβγ.trans (Order.lt_succ α), rfl⟩, fun δ hδ ↦ ?_,
      fun _ ↦ ⟨β, hβγ, fun η hβη _ ↦ Or.inr ⟨η, hβη, rfl⟩⟩⟩
    have hβle : β ≤ δ := Order.le_of_lt_succ (hδ ▸ hβγ)
    have hδodd : isOdd δ := by
      have hsucc := (isOdd_succ_iff δ).not_left
      exact not_not.mp (fun hnot ↦ heven (hδ ▸ (isOdd_succ_iff δ).mpr hnot))
    have hβne : β ≠ δ := fun h ↦ hβ (h ▸ hδodd)
    exact Or.inr ⟨δ, lt_of_le_of_ne hβle hβne, rfl⟩

/-- Every even countable ordinal is a closed singleton. -/
theorem isClosed_singleton_of_not_isOdd {α : OmegaOne} (hα : ¬isOdd α) :
    IsClosed ({ofOrd α} : Set KhalimskyOmegaOne) := by
  rw [← isOpen_compl_iff]
  refine ⟨fun _ ↦ ⟨α, fun γ hγ hEq ↦ hγ.ne' (ofOrd_injective hEq)⟩, fun γ hγ heven ↦ ?_⟩
  have hγne : γ ≠ α := fun h ↦ hγ (congrArg ofOrd h)
  refine ⟨fun hEq ↦ hα ((ofOrd_injective hEq) ▸ (isOdd_succ_iff γ).mpr heven),
    fun β hβ hEq ↦ ?_, fun hlim ↦ ?_⟩
  · have hβodd : isOdd β := not_not.mp fun hnot ↦ heven (hβ ▸ (isOdd_succ_iff β).mpr hnot)
    exact hα ((ofOrd_injective hEq) ▸ hβodd)
  · rcases lt_or_gt_of_ne hγne with hlt | hgt
    · exact ⟨⊥, bot_lt_iff_ne_bot.mpr (fun h ↦ hlim.not_isMin (h ▸ isMin_bot)),
        fun η _ hηγ hEq ↦ (hηγ.trans hlt).ne (ofOrd_injective hEq)⟩
    · exact ⟨α, hgt, fun η hαη _ hEq ↦ hαη.ne' (ofOrd_injective hEq)⟩

/-- `{top}` is closed. -/
theorem isClosed_singleton_top : IsClosed ({top} : Set KhalimskyOmegaOne) := by
  rw [← isOpen_compl_iff]
  refine ⟨fun h ↦ (h rfl).elim, fun α _ _ ↦
    ⟨ofOrd_ne_top _, fun β _ ↦ ofOrd_ne_top β,
      fun hlim ↦ ⟨⊥, bot_lt_iff_ne_bot.mpr (fun h ↦ hlim.not_isMin (h ▸ isMin_bot)),
        fun η _ _ ↦ ofOrd_ne_top η⟩⟩⟩

/-! ### Separation axioms and specialization pairs -/

/-- `KhalimskyOmegaOne` is T₀. -/
theorem t0Space : T0Space KhalimskyOmegaOne := by
  refine ⟨fun x y hxy ↦ ?_⟩
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  cases x with
  | top =>
    cases y with
    | top => rfl
    | coe α =>
      have hopen := isOpen_tail_of_not_isOdd (not_isOdd_evenAbove α)
      have hmem : ofOrd α ∈ tail (evenAbove α) :=
        (inseparable_iff_forall_isOpen.mp hxy _ hopen).mp (Or.inl rfl)
      rcases hmem with htop | ⟨γ, hlt, hEq⟩
      · exact (ofOrd_ne_top α htop).elim
      · have hαγ : α = γ := ofOrd_injective hEq
        exact ((le_evenAbove α).trans_lt (hαγ ▸ hlt)).false.elim
  | coe α =>
    cases y with
    | top =>
      have hopen := isOpen_tail_of_not_isOdd (not_isOdd_evenAbove α)
      have hmem : ofOrd α ∈ tail (evenAbove α) :=
        (inseparable_iff_forall_isOpen.mp hxy _ hopen).mpr (Or.inl rfl)
      rcases hmem with htop | ⟨γ, hlt, hEq⟩
      · exact (ofOrd_ne_top α htop).elim
      · have hαγ : α = γ := ofOrd_injective hEq
        exact ((le_evenAbove α).trans_lt (hαγ ▸ hlt)).false.elim
    | coe β =>
      by_contra hne
      have hαβ : α ≠ β := fun h ↦ hne (congrArg ofOrd h)
      wlog hlt : α < β generalizing α β
      · exact this β α hxy.symm (Ne.symm hne) hαβ.symm (lt_of_le_of_ne (not_lt.mp hlt) hαβ.symm)
      by_cases hodd : isOdd α
      · have hmem : ofOrd β ∈ ({ofOrd α} : Set KhalimskyOmegaOne) :=
          (inseparable_iff_forall_isOpen.mp hxy _ (isOpen_singleton_of_isOdd hodd)).mp rfl
        exact hlt.ne' (ofOrd_injective hmem)
      · have hmem : ofOrd α ∈ tail α :=
          (inseparable_iff_forall_isOpen.mp hxy _ (isOpen_tail_of_not_isOdd hodd)).mpr
            (Or.inr ⟨β, hlt, rfl⟩)
        rcases hmem with htop | ⟨γ, hαγ, hEq⟩
        · exact (ofOrd_ne_top α htop).elim
        · exact hαγ.ne (ofOrd_injective hEq)

/-- For every even ordinal `α`, `ofOrd (Order.succ α)` specializes to `ofOrd α`. -/
theorem specializes_succ_of_not_isOdd {α : OmegaOne} (hα : ¬isOdd α) :
    ofOrd (Order.succ α) ⤳ ofOrd α := by
  rw [specializes_iff_forall_open]
  intro U hU hmem
  exact (hU.2 α hmem hα).1

/-- For every odd ordinal `α`, `ofOrd α` specializes to `ofOrd (Order.succ α)`. -/
theorem specializes_of_isOdd {α : OmegaOne} (hα : isOdd α) :
    ofOrd α ⤳ ofOrd (Order.succ α) := by
  rw [specializes_iff_forall_open]
  intro U hU hmem
  have heven : ¬isOdd (Order.succ α) := fun h ↦ (isOdd_succ_iff α).mp h hα
  exact (hU.2 (Order.succ α) hmem heven).2.1 α rfl

/-- `KhalimskyOmegaOne` is not T₁: `ofOrd (Order.succ ⊥)` specializes to `ofOrd ⊥`. -/
theorem not_t1Space : ¬T1Space KhalimskyOmegaOne := by
  intro h
  have hspec := specializes_succ_of_not_isOdd not_isOdd_bot
  have heq : ofOrd (Order.succ ⊥) = ofOrd ⊥ := hspec.eq
  exact (Order.lt_succ (⊥ : OmegaOne)).ne' (ofOrd_injective heq)

/-- `KhalimskyOmegaOne` is not normal: `{ofOrd ⊥}` and `{ofOrd (Order.succ (Order.succ ⊥))}` are
disjoint closed sets whose open neighbourhoods all contain `ofOrd (Order.succ ⊥)`. -/
theorem not_normalSpace : ¬NormalSpace KhalimskyOmegaOne := by
  intro h
  let two : OmegaOne := Order.succ (Order.succ ⊥)
  have htwo_even : ¬isOdd two := by
    intro hodd
    have h1 := (isOdd_succ_iff (Order.succ ⊥)).mp hodd
    exact h1 ((isOdd_succ_iff ⊥).mpr not_isOdd_bot)
  have hdisj : Disjoint ({ofOrd ⊥} : Set KhalimskyOmegaOne) {ofOrd two} := by
    rw [disjoint_singleton]
    intro hEq
    exact ((Order.lt_succ (⊥ : OmegaOne)).trans (Order.lt_succ _)).ne (ofOrd_injective hEq)
  obtain ⟨U, V, hU, hV, hsubU, hsubV, hUV⟩ :=
    normal_separation (isClosed_singleton_of_not_isOdd not_isOdd_bot)
      (isClosed_singleton_of_not_isOdd htwo_even) hdisj
  have h1U : ofOrd (Order.succ ⊥) ∈ U := (hU.2 ⊥ (hsubU rfl) not_isOdd_bot).1
  have h1V : ofOrd (Order.succ ⊥) ∈ V := (hV.2 two (hsubV rfl) htwo_even).2.1 (Order.succ ⊥) rfl
  exact hUV.le_bot ⟨h1U, h1V⟩

/-- `KhalimskyOmegaOne` is not biconnected, having two disjoint specialization pairs. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace KhalimskyOmegaOne := by
  let a0 : OmegaOne := ⊥
  let a1 : OmegaOne := Order.succ a0
  let a2 : OmegaOne := Order.succ a1
  let a3 : OmegaOne := Order.succ a2
  have h01 : a0 < a1 := Order.lt_succ a0
  have h12 : a1 < a2 := Order.lt_succ a1
  have h23 : a2 < a3 := Order.lt_succ a2
  have ha2_even : ¬isOdd a2 := fun h ↦
    (isOdd_succ_iff a1).mp h ((isOdd_succ_iff a0).mpr not_isOdd_bot)
  apply not_biconnected_of_specialization_pairs
    (specializes_succ_of_not_isOdd not_isOdd_bot)
    (specializes_succ_of_not_isOdd ha2_even)
  simp [ofOrd_injective.eq_iff, a0, a1, a2, a3, h01.ne', h12.ne, h23.ne',
    (h01.trans h12).ne, (h12.trans h23).ne, (h01.trans (h12.trans h23)).ne]

/-- `KhalimskyOmegaOne` is not totally path disconnected, as `ofOrd (Order.succ ⊥)` specializes
to `ofOrd ⊥`. -/
theorem not_totallyPathDisconnectedSpace : ¬TotallyPathDisconnectedSpace KhalimskyOmegaOne := by
  intro h
  have hjoin : Joined (ofOrd (Order.succ ⊥)) (ofOrd ⊥) :=
    ((specializes_succ_of_not_isOdd not_isOdd_bot).joinedIn (F := univ)
      (mem_univ _) (mem_univ _)).joined
  exact (Order.lt_succ (⊥ : OmegaOne)).ne' (ofOrd_injective (h.eq_of_joined _ _ hjoin))

/-! ### Scatteredness -/

/-- `KhalimskyOmegaOne` is scattered: every nonempty subset has an isolated point. -/
theorem scatteredSpace : ScatteredSpace KhalimskyOmegaOne := by
  rw [scatteredSpace_iff_exists_isolated]
  intro S hS
  by_cases hord : ∃ α : OmegaOne, ofOrd α ∈ S
  · let A : Set OmegaOne := {α | ofOrd α ∈ S}
    let α₀ : OmegaOne := wellFounded_lt.min A hord
    have hα₀S : ofOrd α₀ ∈ S := wellFounded_lt.min_mem A hord
    by_cases hodd : isOdd α₀
    · refine ⟨ofOrd α₀, hα₀S, {ofOrd α₀}, (isOpen_singleton_of_isOdd hodd).mem_nhds rfl, ?_⟩
      rintro x ⟨hx, -⟩
      exact hx
    · by_cases hsuccS : ofOrd (Order.succ α₀) ∈ S
      · have hodd_s : isOdd (Order.succ α₀) := (isOdd_succ_iff α₀).mpr hodd
        refine ⟨ofOrd (Order.succ α₀), hsuccS, {ofOrd (Order.succ α₀)},
          (isOpen_singleton_of_isOdd hodd_s).mem_nhds rfl, ?_⟩
        rintro x ⟨hx, -⟩
        exact hx
      · have hodd_s : isOdd (Order.succ α₀) := (isOdd_succ_iff α₀).mpr hodd
        refine ⟨ofOrd α₀, hα₀S, seg (Order.succ α₀),
          (isOpen_seg_of_isOdd hodd_s).mem_nhds ⟨α₀, Order.le_succ α₀, rfl⟩, ?_⟩
        rintro x ⟨⟨γ, hγle, rfl⟩, hγS⟩
        have hαle : α₀ ≤ γ := not_lt.mp fun hlt ↦ wellFounded_lt.not_lt_min A hγS hlt
        have hne : γ ≠ Order.succ α₀ := fun h ↦ hsuccS (h ▸ hγS)
        have hγle' : γ ≤ α₀ := Order.le_of_lt_succ (lt_of_le_of_ne hγle hne)
        exact mem_singleton_iff.mpr (congrArg ofOrd (le_antisymm hγle' hαle))
  · push Not at hord
    obtain ⟨x, hxS⟩ := hS
    rcases x with ⟨v⟩
    cases v with
    | coe α => exact (hord α hxS).elim
    | top =>
      refine ⟨top, hxS, univ, univ_mem, ?_⟩
      rintro ⟨y⟩ ⟨-, hyS⟩
      cases y with
      | top => rfl
      | coe α => exact (hord α hyS).elim

/-! ### Connectedness, local connectedness, and strong connectedness -/

private theorem isPreconnected_pair_succ (α : OmegaOne) :
    IsPreconnected ({ofOrd α, ofOrd (Order.succ α)} : Set KhalimskyOmegaOne) := by
  by_cases hodd : isOdd α
  · have hcl : ({ofOrd α, ofOrd (Order.succ α)} : Set KhalimskyOmegaOne) ⊆ closure {ofOrd α} := by
      rintro x (rfl | rfl)
      · exact subset_closure rfl
      · exact (specializes_of_isOdd hodd).mem_closure
    exact isPreconnected_singleton.subset_closure (by simp) hcl
  · have hcl : ({ofOrd α, ofOrd (Order.succ α)} : Set KhalimskyOmegaOne) ⊆
        closure {ofOrd (Order.succ α)} := by
      rintro x (rfl | rfl)
      · exact (specializes_succ_of_not_isOdd hodd).mem_closure
      · exact subset_closure rfl
    exact isPreconnected_singleton.subset_closure (by simp) hcl

/-- Every initial segment `seg α` is preconnected. -/
theorem isPreconnected_seg (α : OmegaOne) : IsPreconnected (seg α) := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    rcases ord_cases α with rfl | ⟨β, rfl⟩ | hlim
    · have heq : seg (⊥ : OmegaOne) = {ofOrd ⊥} := by
        ext x
        simp only [seg, mem_ofPred_eq, le_bot_iff, mem_singleton_iff]
        exact ⟨fun ⟨γ, hγ, hEq⟩ ↦ hEq.trans (congrArg ofOrd hγ), fun h ↦ ⟨⊥, rfl, h⟩⟩
      rw [heq]
      exact isPreconnected_singleton
    · have heq : seg (Order.succ β) = seg β ∪ {ofOrd β, ofOrd (Order.succ β)} := by
        ext x
        simp only [seg, mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨γ, hγ, rfl⟩
          rcases Order.le_succ_iff_eq_or_le.mp hγ with rfl | hle
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl ⟨γ, hle, rfl⟩
        · rintro (⟨γ, hγ, rfl⟩ | rfl | rfl)
          · exact ⟨γ, hγ.trans (Order.le_succ β), rfl⟩
          · exact ⟨β, Order.le_succ β, rfl⟩
          · exact ⟨Order.succ β, le_rfl, rfl⟩
      rw [heq]
      exact (ih β (Order.lt_succ β)).union (ofOrd β) ⟨β, le_rfl, rfl⟩ (Or.inl rfl)
        (isPreconnected_pair_succ β)
    · let below : Set KhalimskyOmegaOne := ⋃ β : {β : OmegaOne // β < α}, seg β.val
      have hbelow_pc : IsPreconnected below :=
        isPreconnected_iUnion ⟨ofOrd ⊥, mem_iInter.mpr fun β ↦ ⟨⊥, bot_le, rfl⟩⟩
          (fun β ↦ ih β.val β.property)
      have hα_cl : ofOrd α ∈ closure below := by
        rw [mem_closure_iff]
        intro U hU hαU
        obtain ⟨β, hβα, hsub⟩ := (hU.2 α hαU (not_isOdd_of_isSuccLimit hlim)).2.2 hlim
        have hsβ : Order.succ β < α := hlim.succ_lt hβα
        refine ⟨ofOrd (Order.succ β), hsub _ (Order.lt_succ β) hsβ,
          mem_iUnion.mpr ⟨⟨Order.succ β, hsβ⟩, Order.succ β, le_rfl, rfl⟩⟩
      have hsub1 : below ⊆ seg α := by
        rintro x hx
        obtain ⟨⟨β, hβα⟩, γ, hγβ, rfl⟩ := mem_iUnion.mp hx
        exact ⟨γ, hγβ.trans hβα.le, rfl⟩
      have hsub2 : seg α ⊆ closure below := by
        rintro x ⟨γ, hγα, rfl⟩
        rcases eq_or_lt_of_le hγα with rfl | hlt
        · exact hα_cl
        · exact subset_closure (mem_iUnion.mpr ⟨⟨γ, hlt⟩, γ, le_rfl, rfl⟩)
      exact hbelow_pc.subset_closure hsub1 hsub2

/-- The half-open interval `{ofOrd γ | β < γ ∧ γ ≤ α}`. -/
def ordIoc (β α : OmegaOne) : Set KhalimskyOmegaOne :=
  {x | ∃ γ : OmegaOne, β < γ ∧ γ ≤ α ∧ x = ofOrd γ}

/-- Every nonempty half-open interval `ordIoc β α` (`β < α`) is preconnected. -/
theorem isPreconnected_ordIoc {β α : OmegaOne} (hβα : β < α) :
    IsPreconnected (ordIoc β α) := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    rcases ord_cases α with rfl | ⟨δ, rfl⟩ | hlim
    · exact (not_lt_bot hβα).elim
    · rcases eq_or_lt_of_le (Order.le_of_lt_succ hβα) with rfl | hβδ
      · have heq : ordIoc β (Order.succ β) = {ofOrd (Order.succ β)} := by
          ext x
          simp only [ordIoc, mem_ofPred_eq, mem_singleton_iff]
          constructor
          · rintro ⟨γ, h1, h2, rfl⟩
            exact congrArg ofOrd (le_antisymm h2 (Order.succ_le_of_lt h1))
          · rintro rfl
            exact ⟨Order.succ β, Order.lt_succ β, le_rfl, rfl⟩
        rw [heq]
        exact isPreconnected_singleton
      · have heq : ordIoc β (Order.succ δ) = ordIoc β δ ∪ {ofOrd δ, ofOrd (Order.succ δ)} := by
          ext x
          simp only [ordIoc, mem_ofPred_eq, mem_union, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨γ, h1, h2, rfl⟩
            rcases Order.le_succ_iff_eq_or_le.mp h2 with rfl | hle
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl ⟨γ, h1, hle, rfl⟩
          · rintro (⟨γ, h1, h2, rfl⟩ | rfl | rfl)
            · exact ⟨γ, h1, h2.trans (Order.le_succ δ), rfl⟩
            · exact ⟨δ, hβδ, Order.le_succ δ, rfl⟩
            · exact ⟨Order.succ δ, hβδ.trans (Order.lt_succ δ), le_rfl, rfl⟩
        rw [heq]
        exact (ih δ (Order.lt_succ δ) hβδ).union (ofOrd δ) ⟨δ, hβδ, le_rfl, rfl⟩ (Or.inl rfl)
          (isPreconnected_pair_succ δ)
    · let below : Set KhalimskyOmegaOne :=
        ⋃ δ : {δ : OmegaOne // β < δ ∧ δ < α}, ordIoc β δ.val
      have hbelow_pc : IsPreconnected below :=
        isPreconnected_iUnion
          ⟨ofOrd (Order.succ β), mem_iInter.mpr fun δ ↦
            ⟨Order.succ β, Order.lt_succ β, Order.succ_le_of_lt δ.property.1, rfl⟩⟩
          (fun δ ↦ ih δ.val δ.property.2 δ.property.1)
      have hα_cl : ofOrd α ∈ closure below := by
        rw [mem_closure_iff]
        intro U hU hαU
        obtain ⟨β', hβ'α, hsub⟩ := (hU.2 α hαU (not_isOdd_of_isSuccLimit hlim)).2.2 hlim
        let m : OmegaOne := max β β'
        have hmα : m < α := max_lt hβα hβ'α
        have hsm : Order.succ m < α := hlim.succ_lt hmα
        have hβlt : β < Order.succ m := (le_max_left β β').trans_lt (Order.lt_succ m)
        have hβ'lt : β' < Order.succ m := (le_max_right β β').trans_lt (Order.lt_succ m)
        refine ⟨ofOrd (Order.succ m), hsub _ hβ'lt hsm,
          mem_iUnion.mpr ⟨⟨Order.succ m, hβlt, hsm⟩, Order.succ m, hβlt, le_rfl, rfl⟩⟩
      have hsub1 : below ⊆ ordIoc β α := by
        rintro x hx
        obtain ⟨⟨δ, _, hδα⟩, γ, hβγ, hγδ, rfl⟩ := mem_iUnion.mp hx
        exact ⟨γ, hβγ, hγδ.trans hδα.le, rfl⟩
      have hsub2 : ordIoc β α ⊆ closure below := by
        rintro x ⟨γ, hβγ, hγα, rfl⟩
        rcases eq_or_lt_of_le hγα with rfl | hlt
        · exact hα_cl
        · exact subset_closure (mem_iUnion.mpr ⟨⟨γ, hβγ, hlt⟩, γ, hβγ, le_rfl, rfl⟩)
      exact hbelow_pc.subset_closure hsub1 hsub2

/-- Every tail `tail β` is preconnected. -/
theorem isPreconnected_tail (β : OmegaOne) : IsPreconnected (tail β) := by
  let below : Set KhalimskyOmegaOne := ⋃ α : {α : OmegaOne // β < α}, ordIoc β α.val
  have hbelow_pc : IsPreconnected below :=
    isPreconnected_iUnion
      ⟨ofOrd (Order.succ β), mem_iInter.mpr fun α ↦
        ⟨Order.succ β, Order.lt_succ β, Order.succ_le_of_lt α.property, rfl⟩⟩
      (fun α ↦ isPreconnected_ordIoc α.property)
  have htop_cl : top ∈ closure below := by
    rw [mem_closure_iff]
    intro U hU htopU
    obtain ⟨β', hβ'⟩ := hU.1 htopU
    let γ : OmegaOne := Order.succ (max β β')
    have hβγ : β < γ := (le_max_left β β').trans_lt (Order.lt_succ _)
    have hβ'γ : β' < γ := (le_max_right β β').trans_lt (Order.lt_succ _)
    exact ⟨ofOrd γ, hβ' γ hβ'γ, mem_iUnion.mpr ⟨⟨γ, hβγ⟩, γ, hβγ, le_rfl, rfl⟩⟩
  have hsub1 : below ⊆ tail β := by
    rintro x hx
    obtain ⟨_, γ, hβγ, _, rfl⟩ := mem_iUnion.mp hx
    exact Or.inr ⟨γ, hβγ, rfl⟩
  have hsub2 : tail β ⊆ closure below := by
    rintro x (rfl | ⟨γ, hβγ, rfl⟩)
    · exact htop_cl
    · exact subset_closure (mem_iUnion.mpr ⟨⟨γ, hβγ⟩, γ, hβγ, le_rfl, rfl⟩)
  exact hbelow_pc.subset_closure hsub1 hsub2

/-- `KhalimskyOmegaOne` is connected. -/
theorem preconnectedSpace : PreconnectedSpace KhalimskyOmegaOne := by
  rw [preconnectedSpace_iff_univ]
  let below : Set KhalimskyOmegaOne := ⋃ α : OmegaOne, seg α
  have hbelow_pc : IsPreconnected below :=
    isPreconnected_iUnion ⟨ofOrd ⊥, mem_iInter.mpr fun _ ↦ ⟨⊥, bot_le, rfl⟩⟩ isPreconnected_seg
  have htop_cl : top ∈ closure below := by
    rw [mem_closure_iff]
    intro U hU htopU
    obtain ⟨β, hβ⟩ := hU.1 htopU
    exact ⟨ofOrd (Order.succ β), hβ _ (Order.lt_succ β),
      mem_iUnion.mpr ⟨Order.succ β, Order.succ β, le_rfl, rfl⟩⟩
  have hsub2 : (univ : Set KhalimskyOmegaOne) ⊆ closure below := by
    rintro ⟨v⟩ _
    cases v with
    | top => exact htop_cl
    | coe α => exact subset_closure (mem_iUnion.mpr ⟨α, α, le_rfl, rfl⟩)
  exact hbelow_pc.subset_closure (subset_univ _) hsub2

/-- `KhalimskyOmegaOne` is locally connected: every open neighbourhood of a point contains an open
connected neighbourhood. -/
theorem locallyConnectedSpace : LocallyConnectedSpace KhalimskyOmegaOne := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun x U hU ↦ ?_
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  rcases x with ⟨v⟩
  cases v with
  | top =>
    obtain ⟨β, hβ⟩ := hO.1 hxO
    let β' : OmegaOne := evenAbove β
    have hV_open : IsOpen (tail β') := isOpen_tail_of_not_isOdd (not_isOdd_evenAbove β)
    have hV_sub : tail β' ⊆ O := by
      rintro y (rfl | ⟨γ, hγ, rfl⟩)
      · exact hxO
      · exact hβ γ ((le_evenAbove β).trans_lt hγ)
    exact ⟨tail β', hV_open.mem_nhds (Or.inl rfl), isPreconnected_tail β', hV_sub.trans hOU⟩
  | coe α =>
    by_cases hodd : isOdd α
    · exact ⟨{ofOrd α}, (isOpen_singleton_of_isOdd hodd).mem_nhds rfl, isPreconnected_singleton,
        singleton_subset_iff.mpr (hOU hxO)⟩
    · rcases ord_cases α with rfl | ⟨β, rfl⟩ | hlim
      · have h1O : ofOrd (Order.succ ⊥) ∈ O := (hO.2 ⊥ hxO not_isOdd_bot).1
        have hV_open : IsOpen (seg (Order.succ ⊥)) :=
          isOpen_seg_of_isOdd ((isOdd_succ_iff ⊥).mpr not_isOdd_bot)
        have hV_sub : seg (Order.succ ⊥) ⊆ O := by
          rintro y ⟨γ, hγle, rfl⟩
          rcases Order.le_succ_iff_eq_or_le.mp hγle with rfl | hle
          · exact h1O
          · rw [le_bot_iff.mp hle]; exact hxO
        exact ⟨seg (Order.succ ⊥), hV_open.mem_nhds ⟨⊥, Order.le_succ ⊥, rfl⟩,
          isPreconnected_seg (Order.succ ⊥), hV_sub.trans hOU⟩
      · have hβodd : isOdd β := not_not.mp fun hnot ↦ hodd ((isOdd_succ_iff β).mpr hnot)
        have hβO : ofOrd β ∈ O := (hO.2 (Order.succ β) hxO hodd).2.1 β rfl
        have hsO : ofOrd (Order.succ (Order.succ β)) ∈ O := (hO.2 (Order.succ β) hxO hodd).1
        let V : Set KhalimskyOmegaOne :=
          {ofOrd β, ofOrd (Order.succ β), ofOrd (Order.succ (Order.succ β))}
        have hV_open : IsOpen V := by
          refine ⟨fun h ↦ by
            rcases h with h | h | h <;> exact (ofOrd_ne_top _ h.symm).elim,
            fun γ hγ hγeven ↦ ?_⟩
          rcases hγ with h | h | h
          · exact (hγeven ((ofOrd_injective h) ▸ hβodd)).elim
          · have hγeq : γ = Order.succ β := ofOrd_injective h
            subst hγeq
            refine ⟨Or.inr (Or.inr rfl), fun δ hδ ↦ ?_, fun hlim ↦ ?_⟩
            · have hδeq : δ = β := Order.succ_injective hδ.symm
              subst hδeq
              exact Or.inl rfl
            · exact (hlim.succ_lt (Order.lt_succ β)).false.elim
          · have hγeq : γ = Order.succ (Order.succ β) := ofOrd_injective h
            exact (hγeven (hγeq ▸ (isOdd_succ_iff (Order.succ β)).mpr hodd)).elim
        have hV_pc : IsPreconnected V := by
          have hEq : V = {ofOrd β, ofOrd (Order.succ β)} ∪
              {ofOrd (Order.succ β), ofOrd (Order.succ (Order.succ β))} := by
            ext y
            simp only [V, mem_insert_iff, mem_singleton_iff, mem_union]
            tauto
          rw [hEq]
          exact (isPreconnected_pair_succ β).union (ofOrd (Order.succ β)) (Or.inr rfl) (Or.inl rfl)
            (isPreconnected_pair_succ (Order.succ β))
        have hV_sub : V ⊆ O := by
          rintro y (rfl | rfl | rfl)
          · exact hβO
          · exact hxO
          · exact hsO
        exact ⟨V, hV_open.mem_nhds (Or.inr (Or.inl rfl)), hV_pc, hV_sub.trans hOU⟩
      · obtain ⟨β, hβα, hsub⟩ := (hO.2 α hxO hodd).2.2 hlim
        have hsO : ofOrd (Order.succ α) ∈ O := (hO.2 α hxO hodd).1
        let β' : OmegaOne := evenAbove β
        have hβ'α : β' < α := by
          classical
          dsimp only [β', evenAbove]
          split_ifs
          · exact hlim.succ_lt hβα
          · exact hβα
        have hV_eq : ordIoc β' (Order.succ α) = tail β' ∩ seg (Order.succ α) := by
          ext y
          simp only [ordIoc, tail, seg, mem_ofPred_eq, mem_inter_iff]
          constructor
          · rintro ⟨γ, h1, h2, rfl⟩
            exact ⟨Or.inr ⟨γ, h1, rfl⟩, ⟨γ, h2, rfl⟩⟩
          · rintro ⟨rfl | ⟨γ₁, h1, rfl⟩, ⟨γ₂, h2, hEq⟩⟩
            · exact (ofOrd_ne_top γ₂ hEq.symm).elim
            · have heq : γ₁ = γ₂ := ofOrd_injective hEq
              subst heq
              exact ⟨γ₁, h1, h2, rfl⟩
        have hV_open : IsOpen (ordIoc β' (Order.succ α)) := by
          rw [hV_eq]
          exact (isOpen_tail_of_not_isOdd (not_isOdd_evenAbove β)).inter
            (isOpen_seg_of_isOdd ((isOdd_succ_iff α).mpr hodd))
        have hV_sub : ordIoc β' (Order.succ α) ⊆ O := by
          rintro y ⟨γ, h1, h2, rfl⟩
          rcases Order.le_succ_iff_eq_or_le.mp h2 with rfl | hγα
          · exact hsO
          · rcases eq_or_lt_of_le hγα with rfl | hlt
            · exact hxO
            · exact hsub γ ((le_evenAbove β).trans_lt h1) hlt
        exact ⟨ordIoc β' (Order.succ α),
          hV_open.mem_nhds ⟨α, hβ'α, Order.le_succ α, rfl⟩,
          isPreconnected_ordIoc (hβ'α.trans (Order.lt_succ α)),
          hV_sub.trans hOU⟩

/-- `KhalimskyOmegaOne` is strongly connected, being connected, locally connected, and scattered. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace KhalimskyOmegaOne := by
  let _ := preconnectedSpace
  let _ := locallyConnectedSpace
  let _ := scatteredSpace
  exact stronglyConnectedSpace_of_preconnectedSpace_locallyConnectedSpace_scatteredSpace

/-! ### Failure of path connectedness -/

/-- `KhalimskyOmegaOne` is not path connected: no continuous path joins `ofOrd ⊥` to `top`. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace KhalimskyOmegaOne := by
  intro hpc
  obtain ⟨γ⟩ := hpc.joined (ofOrd ⊥) top
  let F : Set unitInterval := γ ⁻¹' {top}
  have hF_closed : IsClosed F := isClosed_singleton_top.preimage γ.continuous
  have hF_comp : IsCompact F := hF_closed.isCompact
  have h1F : (1 : unitInterval) ∈ F := γ.target
  let Fℝ : Set ℝ := Subtype.val '' F
  have hFℝ_closed : IsClosed Fℝ := (hF_comp.image continuous_subtype_val).isClosed
  have hFℝ_ne : Fℝ.Nonempty := ⟨1, 1, h1F, rfl⟩
  have hFℝ_bdd : BddBelow Fℝ := ⟨0, fun _ ⟨t, _, ht⟩ ↦ ht ▸ t.property.1⟩
  have hinf_mem : sInf Fℝ ∈ Fℝ := hFℝ_closed.csInf_mem hFℝ_ne hFℝ_bdd
  obtain ⟨t₀, ht₀F, ht₀val⟩ := hinf_mem
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by
    refine lt_of_le_of_ne t₀.property.1 fun h0 ↦ ?_
    have ht₀0 : t₀ = 0 := Subtype.ext h0.symm
    have htop0 : γ 0 = top := ht₀0 ▸ ht₀F
    exact ofOrd_ne_top ⊥ (γ.source.symm.trans htop0)
  have hlt_ne_top : ∀ t : unitInterval, (t : ℝ) < (t₀ : ℝ) → γ t ≠ top := by
    intro t ht hEq
    have hle : (t₀ : ℝ) ≤ (t : ℝ) := ht₀val ▸ csInf_le hFℝ_bdd ⟨t, hEq, rfl⟩
    linarith
  let seq : ℕ → unitInterval := fun n ↦
    ⟨(t₀ : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 2), by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hnum_le : (n : ℝ) + 1 ≤ (n : ℝ) + 2 := by linarith
      constructor
      · positivity
      · have hfrac : ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 1 :=
          (div_le_one hpos).mpr hnum_le
        calc (t₀ : ℝ) * ((n : ℝ) + 1) / ((n : ℝ) + 2)
            = (t₀ : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by ring
          _ ≤ (t₀ : ℝ) * 1 := mul_le_mul_of_nonneg_left hfrac t₀.property.1
          _ ≤ 1 := by linarith [t₀.property.2]⟩
  have hseq_lt : ∀ n : ℕ, (seq n : ℝ) < (t₀ : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
    calc (seq n : ℝ) = (t₀ : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) := by
          dsimp only [seq]; ring
      _ < (t₀ : ℝ) * 1 := mul_lt_mul_of_pos_left hfrac ht₀_pos
      _ = (t₀ : ℝ) := mul_one _
  have hseq_tend : Tendsto seq atTop (𝓝 t₀) := by
    rw [tendsto_subtype_rng]
    have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      rw [sub_zero] at hsub
      refine hsub.congr fun n ↦ ?_
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hmul : Tendsto (fun n : ℕ ↦ (t₀ : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)))
        atTop (𝓝 ((t₀ : ℝ) * 1)) :=
      tendsto_const_nhds.mul hdiv
    rw [mul_one] at hmul
    exact hmul.congr fun n ↦ by dsimp only [seq]; ring
  have hbdd_n : ∀ n : ℕ, ∃ β : OmegaOne, γ (seq n) ∈ seg β := by
    intro n
    have hcomp : IsCompact (γ '' Icc (0 : unitInterval) (seq n)) :=
      isCompact_Icc.image γ.continuous
    have hcov : γ '' Icc (0 : unitInterval) (seq n) ⊆ ⋃ α : OmegaOne, seg (oddAbove α) := by
      rintro _ ⟨t, ht, rfl⟩
      have hne : γ t ≠ top := hlt_ne_top t (lt_of_le_of_lt ht.2 (hseq_lt n))
      rcases hγ : γ t with ⟨v⟩
      cases v with
      | top => exact (hne hγ).elim
      | coe α => exact mem_iUnion.mpr ⟨α, α, le_oddAbove α, rfl⟩
    obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover (fun α : OmegaOne ↦ seg (oddAbove α))
      (fun α ↦ isOpen_seg_of_isOdd (isOdd_oddAbove α)) hcov
    let β : OmegaOne := T.sup oddAbove
    refine ⟨β, ?_⟩
    have hmem : γ (seq n) ∈ ⋃ α ∈ T, seg (oddAbove α) :=
      hT ⟨seq n, ⟨(seq n).property.1, le_rfl⟩, rfl⟩
    obtain ⟨α, hαT, δ, hδα, hEq⟩ := mem_iUnion₂.mp hmem
    exact ⟨δ, hδα.trans (Finset.le_sup (f := oddAbove) hαT), hEq⟩
  choose β hβ using hbdd_n
  obtain ⟨M, hM⟩ := OmegaOne.bddAbove_of_countable (countable_range β)
  let M' : OmegaOne := evenAbove M
  have htail_open : IsOpen (tail M') := isOpen_tail_of_not_isOdd (not_isOdd_evenAbove M)
  have htop_mem : γ t₀ ∈ tail M' := Or.inl ht₀F
  have hev : ∀ᶠ n in atTop, γ (seq n) ∈ tail M' :=
    ((γ.continuous.tendsto t₀).comp hseq_tend).eventually (htail_open.mem_nhds htop_mem)
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨δ, hδle, hδeq⟩ := hβ n
  rw [hδeq] at hn
  rcases hn with htop | ⟨δ', hM'lt, hEq⟩
  · exact ofOrd_ne_top δ htop
  · have hδeq' : δ = δ' := ofOrd_injective hEq
    subst hδeq'
    have hle : δ ≤ M' := hδle.trans ((hM (mem_range_self n)).trans (le_evenAbove M))
    exact (hle.trans_lt hM'lt).false

/-! ### Countable compactness -/

/-- `KhalimskyOmegaOne` is countably compact, hence countably metacompact. -/
theorem countablyCompactSpace : CountablyCompactSpace KhalimskyOmegaOne := by
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_seq_clusterPt]
  intro u _
  by_cases htop : ∃ᶠ n in atTop, u n = top
  · refine ⟨top, mem_univ _, ?_⟩
    rw [mapClusterPt_iff_frequently]
    intro U hU
    exact htop.mono fun n hn ↦ hn.symm ▸ mem_of_mem_nhds hU
  · rw [Filter.not_frequently] at htop
    obtain ⟨N, hN⟩ := eventually_atTop.mp htop
    let ordOf : KhalimskyOmegaOne → OmegaOne := fun x ↦ x.toVal.untopD ⊥
    have hu_ofOrd : ∀ n ≥ N, u n = ofOrd (ordOf (u n)) := by
      intro n hn
      rcases hu : u n with ⟨v⟩
      cases v with
      | top => exact (hN n hn hu).elim
      | coe α => rfl
    let A : Set OmegaOne := {α | {n : ℕ | ∃ γ ≤ α, u n = ofOrd γ}.Infinite}
    have hA_ne : A.Nonempty := by
      obtain ⟨M, hM⟩ := OmegaOne.bddAbove_of_countable (countable_range fun n ↦ ordOf (u n))
      refine ⟨M, (Set.Ici_infinite N).mono fun n hn ↦ ?_⟩
      exact ⟨ordOf (u n), hM (mem_range_self n), hu_ofOrd n hn⟩
    let α₀ : OmegaOne := wellFounded_lt.min A hA_ne
    have hα₀A : α₀ ∈ A := wellFounded_lt.min_mem A hA_ne
    refine ⟨ofOrd α₀, mem_univ _, ?_⟩
    rw [mapClusterPt_iff_frequently]
    by_cases heq_inf : {n : ℕ | u n = ofOrd α₀}.Infinite
    · intro U hU
      have hfreq : ∃ᶠ n in atTop, u n = ofOrd α₀ := by
        rw [Filter.frequently_atTop]
        intro k
        obtain ⟨n, hn, hnk⟩ := heq_inf.exists_gt k
        exact ⟨n, hnk.le, hn⟩
      exact hfreq.mono fun n hn ↦ hn.symm ▸ mem_of_mem_nhds hU
    · have hlt_inf : {n : ℕ | ∃ γ < α₀, u n = ofOrd γ}.Infinite := by
        have hsub : {n : ℕ | ∃ γ ≤ α₀, u n = ofOrd γ} ⊆
            {n : ℕ | u n = ofOrd α₀} ∪ {n : ℕ | ∃ γ < α₀, u n = ofOrd γ} := by
          rintro n ⟨γ, hγle, hEq⟩
          rcases eq_or_lt_of_le hγle with rfl | hlt
          · exact Or.inl hEq
          · exact Or.inr ⟨γ, hlt, hEq⟩
        have hunion : ({n : ℕ | u n = ofOrd α₀} ∪ {n : ℕ | ∃ γ < α₀, u n = ofOrd γ}).Infinite :=
          hα₀A.mono hsub
        by_contra hlt_fin
        rw [Set.not_infinite] at heq_inf hlt_fin
        exact hunion (heq_inf.union hlt_fin)
      have hlim : Order.IsSuccLimit α₀ := by
        rcases ord_cases α₀ with hbot | ⟨β, hsucc⟩ | hlim
        · obtain ⟨n, γ, hγlt, _⟩ := hlt_inf.nonempty
          exact (not_lt_bot (hbot ▸ hγlt)).elim
        · have hβA : β ∈ A := hlt_inf.mono (by
            rintro n ⟨γ, hγlt, hEq⟩
            exact ⟨γ, Order.le_of_lt_succ (hsucc ▸ hγlt), hEq⟩)
          have hβlt : β < α₀ := hsucc ▸ Order.lt_succ β
          exact (wellFounded_lt.not_lt_min A hβA hβlt).elim
        · exact hlim
      intro U hU
      obtain ⟨O, hOU, hO, hα₀O⟩ := mem_nhds_iff.mp hU
      obtain ⟨β, hβα₀, hsub⟩ := (hO.2 α₀ hα₀O (not_isOdd_of_isSuccLimit hlim)).2.2 hlim
      have hβ_fin : {n : ℕ | ∃ γ ≤ β, u n = ofOrd γ}.Finite := by
        by_contra hinf
        exact wellFounded_lt.not_lt_min A hinf hβα₀
      have hbtwn_inf : {n : ℕ | ∃ γ : OmegaOne, β < γ ∧ γ < α₀ ∧ u n = ofOrd γ}.Infinite := by
        have hsub' : {n : ℕ | ∃ γ < α₀, u n = ofOrd γ} ⊆
            {n : ℕ | ∃ γ ≤ β, u n = ofOrd γ} ∪
              {n : ℕ | ∃ γ : OmegaOne, β < γ ∧ γ < α₀ ∧ u n = ofOrd γ} := by
          rintro n ⟨γ, hγα, hEq⟩
          rcases le_or_gt γ β with hle | hgt
          · exact Or.inl ⟨γ, hle, hEq⟩
          · exact Or.inr ⟨γ, hgt, hγα, hEq⟩
        by_contra hfin
        rw [Set.not_infinite] at hfin
        exact (hlt_inf.mono hsub') (hβ_fin.union hfin)
      rw [Filter.frequently_atTop]
      intro k
      obtain ⟨n, ⟨γ, hβγ, hγα, hEq⟩, hnk⟩ := hbtwn_inf.exists_gt k
      exact ⟨n, hnk.le, hOU (hEq ▸ hsub γ hβγ hγα)⟩

/-- `KhalimskyOmegaOne` has a closed point, namely `top`. -/
theorem hasClosedPoint : HasClosedPoint KhalimskyOmegaOne :=
  ⟨top, isClosed_singleton_top⟩

end KhalimskyOmegaOne

end TopologyByExample
