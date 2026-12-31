/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.PSpaces
public import LeanPool.TopologyByExample.Theorems.PSpacesPermanence

/-!
# Misra's spaces and related constructions (part 1)

Consolidated module combining the following components:
- `MisraE0`: Misra's Hausdorff semiregular P-space
- `MisraAttachment`: Continuous maps and the attachment step in Misra's construction
- `MisraAttachmentTopology`: Topology of the Misra adjunction
- `MisraAllPairs`: Iterated all-pairs attachment of Misra's E₀
- `MisraLimitTopology`: Hausdorffness of the all-pairs Misra limit

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Misra's Hausdorff semiregular P-space -/

section
open Set Topology TopologicalSpace

namespace TopologyByExample

/-- The points of Misra's space E₀. -/
inductive MisraE0
  | apex (side : Bool)
  | row (α : OmegaOne)
  | cell (side : Bool) (α β : OmegaOne)

namespace MisraE0

/-- A set contains a cocountable part of one row of one sheet. -/
def RowLarge (U : Set MisraE0) (s : Bool) (α : OmegaOne) : Prop :=
  {β : OmegaOne | cell s α β ∉ U}.Countable

/-- Enlarging a row-large set preserves row largeness. -/
theorem RowLarge.mono {U V : Set MisraE0} {s : Bool} {α : OmegaOne}
    (h : RowLarge U s α) (hUV : U ⊆ V) : RowLarge V s α := by
  apply Set.Countable.mono (s₂ := {β : OmegaOne | cell s α β ∉ U}) ?_ h
  intro β hn hmem
  exact hn (hUV hmem)

/-- Intersections of two row-large sets are row-large. -/
theorem RowLarge.inter {U V : Set MisraE0} {s : Bool} {α : OmegaOne}
    (hU : RowLarge U s α) (hV : RowLarge V s α) : RowLarge (U ∩ V) s α := by
  apply (hU.union hV).mono
  intro β h
  simp only [mem_union, mem_ofPred_eq, mem_inter_iff] at *
  tauto

/-- Countable intersections preserve row largeness. -/
theorem RowLarge.iInter {ι : Type*} [Countable ι] {U : ι → Set MisraE0}
    {s : Bool} {α : OmegaOne} (h : ∀ i, RowLarge (U i) s α) :
    RowLarge (⋂ i, U i) s α := by
  have heq : {β : OmegaOne | cell s α β ∉ ⋂ i, U i} =
      ⋃ i, {β : OmegaOne | cell s α β ∉ U i} := by
    ext β
    simp
  rw [RowLarge, heq]
  exact countable_iUnion h

/-- The neighbourhood conditions for an open set. -/
def OpenCondition (U : Set MisraE0) : Prop :=
  (∀ α, row α ∈ U → ∀ s, RowLarge U s α) ∧
  (∀ s, apex s ∈ U → ∃ δ : OmegaOne, ∀ α, δ < α → RowLarge U s α)

instance : TopologicalSpace MisraE0 where
  IsOpen := OpenCondition
  isOpen_univ := by
    have h (s : Bool) (α : OmegaOne) : RowLarge univ s α := by
      simp [RowLarge]
    exact ⟨fun α _ s ↦ h s α, fun s _ ↦ ⟨⊥, fun α _ ↦ h s α⟩⟩
  isOpen_inter := by
    intro U V hU hV
    constructor
    · intro α hα s
      exact (hU.1 α hα.1 s).inter (hV.1 α hα.2 s)
    · intro s hs
      obtain ⟨δ, hδ⟩ := hU.2 s hs.1
      obtain ⟨ε, hε⟩ := hV.2 s hs.2
      exact ⟨max δ ε, fun α hα ↦
        (hδ α (lt_of_le_of_lt (le_max_left _ _) hα)).inter
          (hε α (lt_of_le_of_lt (le_max_right _ _) hα))⟩
  isOpen_sUnion := by
    intro S hS
    constructor
    · intro α hα s
      obtain ⟨U, hUS, hαU⟩ := hα
      exact (hS U hUS).1 α hαU s |>.mono (subset_sUnion_of_mem hUS)
    · intro s hs
      obtain ⟨U, hUS, hsU⟩ := hs
      obtain ⟨δ, hδ⟩ := (hS U hUS).2 s hsU
      exact ⟨δ, fun α hα ↦ (hδ α hα).mono (subset_sUnion_of_mem hUS)⟩

/-- The defined topology is exactly the row and apex neighbourhood condition. -/
theorem isOpen_iff (U : Set MisraE0) : IsOpen U ↔ OpenCondition U := Iff.rfl

/-- Countable intersections of open subsets are open. -/
theorem isOpen_iInter_countable {ι : Type*} [Countable ι] (U : ι → Set MisraE0)
    (hU : ∀ i, IsOpen (U i)) : IsOpen (⋂ i, U i) := by
  constructor
  · intro α hα s
    exact RowLarge.iInter fun i ↦ (hU i).1 α (mem_iInter.1 hα i) s
  · intro s hs
    choose δ hδ using fun i ↦ (hU i).2 s (mem_iInter.1 hs i)
    obtain ⟨ε, hε⟩ := OmegaOne.bddAbove_of_countable (countable_range δ)
    refine ⟨ε, fun α hα ↦ RowLarge.iInter fun i ↦ ?_⟩
    exact hδ i α (lt_of_le_of_lt (hε (mem_range_self i)) hα)

instance : PSpace MisraE0 where
  isOpen_of_isGδ U hU := by
    obtain ⟨V, hVo, rfl⟩ := hU.eq_iInter_nat
    exact isOpen_iInter_countable V hVo

instance : Nonempty MisraE0 := ⟨apex false⟩

/-- Every cell is isolated. -/
theorem isOpen_singleton_cell (s : Bool) (α β : OmegaOne) :
    IsOpen ({cell s α β} : Set MisraE0) := by
  constructor <;> simp

/-- Deleting any one point leaves a row-large set in every row. -/
theorem rowLarge_compl_singleton (x : MisraE0) (s : Bool) (α : OmegaOne) :
    RowLarge {x}ᶜ s α := by
  have hinj : Function.Injective (cell s α) := fun _ _ h ↦ (cell.inj h).2.2
  unfold RowLarge
  convert (countable_singleton x).preimage hinj using 1
  ext β
  simp

instance : T1Space MisraE0 where
  t1 x := isOpen_compl_iff.1 (show IsOpen {x}ᶜ from
    ⟨fun α _ s ↦ rowLarge_compl_singleton x s α,
      fun s _ ↦ ⟨⊥, fun α _ ↦ rowLarge_compl_singleton x s α⟩⟩)

/-- A neighbourhood consisting of an entire row in both sheets and its row point. -/
def rowNhd (α : OmegaOne) : Set MisraE0 :=
  {row α} ∪ {x | ∃ s β, x = cell s α β}

/-- A neighbourhood of an apex containing all cells above a fixed row. -/
def apexNhd (s : Bool) (δ : OmegaOne) : Set MisraE0 :=
  {apex s} ∪ {x | ∃ α β, δ < α ∧ x = cell s α β}

/-- Whole-row neighbourhoods are open. -/
theorem isOpen_rowNhd (α : OmegaOne) : IsOpen (rowNhd α) := by
  constructor
  · intro γ hγ s
    have hγα : γ = α := by simpa [rowNhd] using hγ
    subst γ
    simp [RowLarge, rowNhd]
  · simp [rowNhd]

/-- Apex tail neighbourhoods are open. -/
theorem isOpen_apexNhd (s : Bool) (δ : OmegaOne) : IsOpen (apexNhd s δ) := by
  constructor
  · simp [apexNhd]
  · intro t ht
    have hts : t = s := by simpa [apexNhd] using ht
    subst t
    refine ⟨δ, fun α hα ↦ ?_⟩
    simp [RowLarge, apexNhd, hα]

/-- Distinct rows have disjoint whole-row neighbourhoods. -/
theorem disjoint_rowNhd {α γ : OmegaOne} (h : α ≠ γ) :
    Disjoint (rowNhd α) (rowNhd γ) := by
  apply disjoint_left.2
  intro x hx hy
  cases x <;> simp_all [rowNhd]
  aesop

/-- A tail above a row misses that whole row. -/
theorem disjoint_apexNhd_rowNhd (s : Bool) (α : OmegaOne) :
    Disjoint (apexNhd s α) (rowNhd α) := by
  apply disjoint_left.2
  intro x hx hy
  cases x <;> simp_all [rowNhd, apexNhd]
  aesop

/-- Neighbourhoods on different sheets are disjoint. -/
theorem disjoint_apexNhd {s t : Bool} (h : s ≠ t) (δ ε : OmegaOne) :
    Disjoint (apexNhd s δ) (apexNhd t ε) := by
  apply disjoint_left.2
  intro x hx hy
  cases x <;> simp_all [apexNhd]

instance : T2Space MisraE0 where
  t2 x y hxy := by
    cases x with
    | cell s α β =>
      exact ⟨{cell s α β}, {cell s α β}ᶜ, isOpen_singleton_cell s α β,
        isClosed_singleton.isOpen_compl, rfl, hxy.symm, disjoint_compl_right⟩
    | apex s =>
      cases y with
      | cell t α β =>
        exact ⟨{cell t α β}ᶜ, {cell t α β}, isClosed_singleton.isOpen_compl,
          isOpen_singleton_cell t α β, hxy, rfl, disjoint_compl_left⟩
      | apex t =>
        refine ⟨apexNhd s ⊥, apexNhd t ⊥, isOpen_apexNhd s ⊥,
          isOpen_apexNhd t ⊥, ?_, ?_, disjoint_apexNhd (fun h ↦ hxy (congrArg apex h)) _ _⟩
        · simp [apexNhd]
        · simp [apexNhd]
      | row α =>
        refine ⟨apexNhd s α, rowNhd α, isOpen_apexNhd s α, isOpen_rowNhd α,
          ?_, ?_, disjoint_apexNhd_rowNhd s α⟩
        · simp [apexNhd]
        · simp [rowNhd]
    | row α =>
      cases y with
      | cell t γ β =>
        exact ⟨{cell t γ β}ᶜ, {cell t γ β}, isClosed_singleton.isOpen_compl,
          isOpen_singleton_cell t γ β, hxy, rfl, disjoint_compl_left⟩
      | apex t =>
        refine ⟨rowNhd α, apexNhd t α, isOpen_rowNhd α, isOpen_apexNhd t α,
          ?_, ?_, (disjoint_apexNhd_rowNhd t α).symm⟩
        · simp [rowNhd]
        · simp [apexNhd]
      | row γ =>
        refine ⟨rowNhd α, rowNhd γ, isOpen_rowNhd α, isOpen_rowNhd γ,
          ?_, ?_, disjoint_rowNhd (fun h ↦ hxy (congrArg row h))⟩
        · simp [rowNhd]
        · simp [rowNhd]

/-- Two cocountable subsets of the same uncountable row meet. -/
theorem RowLarge.exists_mem_inter {U V : Set MisraE0} {s : Bool} {α : OmegaOne}
    (hU : RowLarge U s α) (hV : RowLarge V s α) :
    ∃ β, cell s α β ∈ U ∧ cell s α β ∈ V := by
  classical
  by_contra h
  push Not at h
  apply not_countable_univ (α := OmegaOne)
  apply (hU.union hV).mono
  intro β _
  by_cases hβ : cell s α β ∈ U
  · exact Or.inr (h β hβ)
  · exact Or.inl hβ

/-- A row-large set accumulates at the corresponding row point. -/
theorem row_mem_closure {U : Set MisraE0} {s : Bool} {α : OmegaOne}
    (hU : RowLarge U s α) : row α ∈ closure U := by
  apply mem_closure_iff.2
  intro V hV hαV
  obtain ⟨β, hβU, hβV⟩ := hU.exists_mem_inter (hV.1 α hαV s)
  exact ⟨cell s α β, hβV, hβU⟩

/-- An open apex neighbourhood accumulates at every row point above some ordinal. -/
theorem exists_tail_rows_mem_closure {U : Set MisraE0} {s : Bool}
    (hU : IsOpen U) (hs : apex s ∈ U) :
    ∃ δ : OmegaOne, ∀ α, δ < α → row α ∈ closure U := by
  obtain ⟨δ, hδ⟩ := hU.2 s hs
  exact ⟨δ, fun α hα ↦ row_mem_closure (hδ α hα)⟩

/-- The two apex points cannot have neighbourhoods with disjoint closures. -/
theorem not_t25Space : ¬T25Space MisraE0 := by
  intro h
  let := h
  obtain ⟨U, haU, hU, V, hbV, hV, hUV⟩ :=
    exists_open_nhds_disjoint_closure (show apex false ≠ apex true by simp)
  obtain ⟨δ, hδ⟩ := exists_tail_rows_mem_closure hU haU
  obtain ⟨ε, hε⟩ := exists_tail_rows_mem_closure hV hbV
  obtain ⟨α, hα⟩ := exists_gt (max δ ε)
  exact disjoint_left.1 hUV
    (hδ α (lt_of_le_of_lt (le_max_left _ _) hα))
    (hε α (lt_of_le_of_lt (le_max_right _ _) hα))

/-- An isolated cell belongs to a closure exactly when it belongs to the set. -/
theorem cell_mem_closure_iff (s : Bool) (α β : OmegaOne) (U : Set MisraE0) :
    cell s α β ∈ closure U ↔ cell s α β ∈ U := by
  refine ⟨fun h ↦ ?_, fun h ↦ subset_closure h⟩
  have hne := mem_closure_iff.1 h _ (isOpen_singleton_cell s α β) (mem_singleton _)
  simpa only [singleton_inter_nonempty] using hne

/-- A whole row together with its row point is closed. -/
theorem isClosed_rowNhd (α : OmegaOne) : IsClosed (rowNhd α) := by
  apply isOpen_compl_iff.1
  constructor
  · intro γ hγ s
    have hne : γ ≠ α := by simpa [rowNhd] using hγ
    simp [RowLarge, rowNhd, hne]
  · intro s _
    refine ⟨α, fun γ hγ ↦ ?_⟩
    have hne : γ ≠ α := ne_of_gt hγ
    simp [RowLarge, rowNhd, hne]

/-- Intersecting an open row-point neighbourhood with its whole row gives a clopen set. -/
theorem isClopen_row_inter {U : Set MisraE0} {α : OmegaOne}
    (hU : IsOpen U) (hα : row α ∈ U) : IsClopen (U ∩ rowNhd α) := by
  refine ⟨isClosed_of_closure_subset ?_, hU.inter (isOpen_rowNhd α)⟩
  intro x hx
  have hr : x ∈ rowNhd α := (closure_minimal inter_subset_right (isClosed_rowNhd α)) hx
  cases x with
  | apex s => simp [rowNhd] at hr
  | row γ =>
    have heq : γ = α := by simpa [rowNhd] using hr
    subst γ
    exact ⟨hα, hr⟩
  | cell s γ β => exact (cell_mem_closure_iff s γ β _).1 hx

/-- The portion of a neighbourhood on one sheet, together with that sheet's apex. -/
def apexPart (s : Bool) (U : Set MisraE0) : Set MisraE0 :=
  {x | match x with
    | apex t => t = s
    | row _ => False
    | cell t _ _ => t = s ∧ x ∈ U}

/-- The single-sheet portion of an apex neighbourhood is open. -/
theorem isOpen_apexPart {s : Bool} {U : Set MisraE0}
    (hU : IsOpen U) (hs : apex s ∈ U) : IsOpen (apexPart s U) := by
  constructor
  · simp [apexPart]
  · intro t ht
    have hts : t = s := ht
    subst t
    obtain ⟨δ, hδ⟩ := hU.2 s hs
    refine ⟨δ, fun α hα ↦ ?_⟩
    simpa only [RowLarge, apexPart, mem_ofPred_eq, true_and] using hδ α hα

/-- The opposite apex is not in the closure of a single-sheet portion. -/
theorem apex_not_mem_closure_apexPart {s t : Bool} (hst : t ≠ s) (U : Set MisraE0) :
    apex t ∉ closure (apexPart s U) := by
  intro h
  obtain ⟨x, hx, hy⟩ := mem_closure_iff.1 h _ (isOpen_apexNhd t ⊥)
    (show apex t ∈ apexNhd t ⊥ by simp [apexNhd])
  cases x <;> simp_all [apexNhd, apexPart]

/-- A row point cannot be interior to the closure of a single-sheet portion. -/
theorem row_not_mem_interior_closure_apexPart (s : Bool) (α : OmegaOne)
    (U : Set MisraE0) : row α ∉ interior (closure (apexPart s U)) := by
  intro h
  have hopen : IsOpen (interior (closure (apexPart s U))) := isOpen_interior
  have hlarge := hopen.1 α h (!s)
  have hall : RowLarge univ (!s) α := by simp [RowLarge]
  obtain ⟨β, hβ, _⟩ := hlarge.exists_mem_inter hall
  have hc := (cell_mem_closure_iff (!s) α β _).1 (interior_subset hβ)
  simp [apexPart] at hc

/-- The single-sheet portion of an apex neighbourhood is regular open. -/
theorem isRegularOpen_apexPart {s : Bool} {U : Set MisraE0}
    (hU : IsOpen U) (hs : apex s ∈ U) : IsRegularOpen (apexPart s U) := by
  apply isRegularOpen_iff.2
  apply Subset.antisymm
  · intro x hx
    cases x with
    | cell t α β => exact (cell_mem_closure_iff t α β _).1 (interior_subset hx)
    | row α => exact (row_not_mem_interior_closure_apexPart s α U hx).elim
    | apex t =>
      by_cases hts : t = s
      · exact hts
      · exact (apex_not_mem_closure_apexPart hts U (interior_subset hx)).elim
  · exact interior_maximal subset_closure (isOpen_apexPart hU hs)

instance : SemiregularSpace MisraE0 := by
  rw [semiregularSpace_iff_isRegularOpen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hs ↦ IsRegularOpen.isOpen hs)
    fun x U hx hU ↦ ?_
  cases x with
  | cell s α β =>
    exact ⟨{cell s α β}, TopologyByExample.IsClopen.isRegularOpen
      ⟨isClosed_singleton, isOpen_singleton_cell s α β⟩,
      mem_singleton _, singleton_subset_iff.2 hx⟩
  | row α =>
    exact ⟨U ∩ rowNhd α, TopologyByExample.IsClopen.isRegularOpen (isClopen_row_inter hU hx),
      ⟨hx, by simp [rowNhd]⟩, inter_subset_left⟩
  | apex s =>
    refine ⟨apexPart s U, isRegularOpen_apexPart hU hx, rfl, ?_⟩
    intro y hy
    cases y with
    | apex t => exact (show t = s from hy) ▸ hx
    | row α => exact hy.elim
    | cell t α β => exact hy.2

/-- Every non-apex point has clopen refinements of its open neighbourhoods. -/
theorem exists_isClopen_subset_of_ne_apex {x : MisraE0}
    (hx : ∀ s, x ≠ apex s) {U : Set MisraE0} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ V : Set MisraE0, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  cases x with
  | apex s => exact (hx s rfl).elim
  | row α =>
    exact ⟨U ∩ rowNhd α, isClopen_row_inter hU hxU,
      ⟨hxU, by simp [rowNhd]⟩, inter_subset_left⟩
  | cell s α β =>
    exact ⟨{cell s α β}, ⟨isClosed_singleton, isOpen_singleton_cell s α β⟩,
      mem_singleton _, singleton_subset_iff.2 hxU⟩

/-- A row neighbourhood with a common set of omitted column indices. -/
def rowTail (α : OmegaOne) (C : Set OmegaOne) : Set MisraE0 :=
  {row α} ∪ {x | ∃ s β, β ∉ C ∧ x = cell s α β}

/-- Deleting countably many indices from a row neighbourhood leaves it open. -/
theorem isOpen_rowTail (α : OmegaOne) {C : Set OmegaOne} (hC : C.Countable) :
    IsOpen (rowTail α C) := by
  constructor
  · intro γ hγ s
    have heq : γ = α := by simpa [rowTail] using hγ
    subst γ
    have hbad : {β : OmegaOne | cell s α β ∉ rowTail α C} = C := by
      ext β
      cases s <;> simp [rowTail]
    unfold RowLarge
    rw [hbad]
    exact hC
  · simp [rowTail]

end MisraE0
end TopologyByExample
end

/-! ## Continuous maps and the attachment step in Misra's construction -/

section
open Set Topology

namespace TopologyByExample.MisraE0

/-- A continuous map to a first-countable T₁ space identifies the two apex points. -/
theorem apply_apex_eq {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [T1Space Y] {f : MisraE0 → Y} (hf : Continuous f) : f (apex false) = f (apex true) := by
  have hU := PSpace.isOpen_fiber hf (f (apex false))
  have hV := PSpace.isOpen_fiber hf (f (apex true))
  obtain ⟨δ, hδ⟩ := exists_tail_rows_mem_closure (s := false) hU (by simp)
  obtain ⟨ε, hε⟩ := exists_tail_rows_mem_closure (s := true) hV (by simp)
  obtain ⟨α, hα⟩ := exists_gt (max δ ε)
  have hleft := hδ α (lt_of_le_of_lt (le_max_left _ _) hα)
  have hright := hε α (lt_of_le_of_lt (le_max_right _ _) hα)
  rw [(isClosed_singleton.preimage hf).closure_eq] at hleft hright
  exact hleft.symm.trans hright

/-- Countably many cells on one sheet and row form a clopen subset. -/
theorem isClopen_cell_image (s : Bool) (α : OmegaOne) {C : Set OmegaOne}
    (hC : C.Countable) : IsClopen (cell s α '' C) := by
  refine ⟨PSpace.isClosed_of_countable (hC.image _), ?_⟩
  rw [show cell s α '' C = ⋃ β ∈ C, {cell s α β} by
    ext x
    simp [eq_comm]]
  exact isOpen_iUnion (fun β ↦ isOpen_iUnion (fun _ ↦ isOpen_singleton_cell s α β))

/-- A nonempty countable collection of cells is a proper clopen subset. -/
theorem exists_proper_clopen_cell_image (s : Bool) (α : OmegaOne) {C : Set OmegaOne}
    (hC : C.Countable) (hne : C.Nonempty) :
    IsClopen (cell s α '' C) ∧ (cell s α '' C).Nonempty ∧ apex false ∉ cell s α '' C := by
  exact ⟨isClopen_cell_image s α hC, hne.image _, by simp⟩

end TopologyByExample.MisraE0

namespace TopologyByExample

/-- A countable family of injections has a nonempty countable set invariant in both directions. -/
theorem exists_countable_invariant_of_injective {X ι : Type*} [Countable ι]
    (f : ι → X → X) (hf : ∀ i, Function.Injective (f i)) (x₀ : X) :
    ∃ C : Set X, C.Countable ∧ x₀ ∈ C ∧ ∀ i x, f i x ∈ C ↔ x ∈ C := by
  classical
  let : Nonempty X := ⟨x₀⟩
  let step : ι × Bool → X → X := fun p ↦ if p.2 then f p.1 else Function.invFun (f p.1)
  let eval : List (ι × Bool) → X := fun l ↦ l.foldr step x₀
  let C : Set X := range eval
  have hs : ∀ p x, x ∈ C → step p x ∈ C := by
    rintro p _ ⟨l, rfl⟩
    exact ⟨p :: l, rfl⟩
  refine ⟨C, countable_range _, ⟨[], rfl⟩, fun i x ↦ ⟨?_, ?_⟩⟩
  · intro hx
    have h := hs (i, false) (f i x) hx
    simpa [step, Function.leftInverse_invFun (hf i) x] using h
  · intro hx
    simpa [step] using hs (i, true) x hx

end TopologyByExample

namespace TopologyByExample.MisraAttachment

/-- Identify the two apices of each fresh copy with its prescribed attachment points. -/
inductive Rel {X ι : Type*} (t : ι → Bool → X) :
    (X ⊕ (Σ _ : ι, MisraE0)) → (X ⊕ (Σ _ : ι, MisraE0)) → Prop
  | attach (i : ι) (s : Bool) : Rel t (.inr ⟨i, .apex s⟩) (.inl (t i s))

/-- Attach a disjoint family of copies of E₀ to a space along their two apices. -/
def Space {X ι : Type*} (t : ι → Bool → X) := Quot (Rel t)

instance {X ι : Type*} [TopologicalSpace X] (t : ι → Bool → X) :
    TopologicalSpace (Space t) := inferInstanceAs (TopologicalSpace (Quot (Rel t)))

/-- The canonical map of the old space into the adjunction. -/
def base {X ι : Type*} (t : ι → Bool → X) (x : X) : Space t := Quot.mk _ (.inl x)

/-- Functions that agree on each attached pair extend constantly over each new copy. -/
def extend {X ι Y : Type*} {t : ι → Bool → X} (g : X → Y)
    (h : ∀ i, g (t i false) = g (t i true)) : Space t → Y :=
  Quot.lift (Sum.elim g (fun p ↦ g (t p.1 false))) (by
    intro a b hab
    cases hab with
    | attach i s =>
      cases s
      · rfl
      · exact h i)

/-- The extension restricts to the original function. -/
@[simp] theorem extend_base {X ι Y : Type*} {t : ι → Bool → X} (g : X → Y)
    (h : ∀ i, g (t i false) = g (t i true)) (x : X) :
    extend g h (base t x) = g x := rfl

/-- A continuous function agreeing on the attachment pairs extends continuously. -/
theorem continuous_extend {X ι Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {t : ι → Bool → X} {g : X → Y} (hg : Continuous g)
    (h : ∀ i, g (t i false) = g (t i true)) : Continuous (extend g h) := by
  apply continuous_quot_lift
  exact hg.sumElim (continuous_sigma (fun i ↦
    (show Continuous (fun _ : MisraE0 ↦ g (t i false)) from continuous_const)))

end TopologyByExample.MisraAttachment

namespace TopologyByExample.MisraAttachment

/-- A strand is either the sequence of row points or one sheet of one row of cells. -/
def strand : Option (Bool × OmegaOne) → OmegaOne → MisraE0
  | none, β => .row β
  | some (s, α), β => .cell s α β

/-- Edges join successors and the argument of an injective enumeration to its value. -/
noncomputable def targets (e : OmegaOne → OmegaOne)
    (i : Option (Bool × OmegaOne) × Bool × OmegaOne) (s : Bool) : MisraE0 :=
  strand i.1 (if s then (if i.2.1 then Order.succ i.2.2 else e i.2.2) else i.2.2)

/-- The successor/enumeration attachment graph preserves a proper clopen subset of E₀. -/
theorem exists_invariant_clopen (e : OmegaOne → OmegaOne) (he : Function.Injective e) :
    ∃ U : Set MisraE0, IsClopen U ∧ MisraE0.cell false ⊥ ⊥ ∈ U ∧
      MisraE0.apex false ∉ U ∧ ∀ i, targets e i false ∈ U ↔ targets e i true ∈ U := by
  classical
  let f : Bool → OmegaOne → OmegaOne := fun b ↦ if b then Order.succ else e
  have hf : ∀ b, Function.Injective (f b) := by
    intro b
    cases b
    · exact he
    · exact Order.succ_injective
  obtain ⟨C, hC, h₀, hCf⟩ := exists_countable_invariant_of_injective f hf ⊥
  let U : Set MisraE0 := MisraE0.cell false ⊥ '' C
  have hstrand (d : Option (Bool × OmegaOne)) (β : OmegaOne) (b : Bool) :
      strand d β ∈ U ↔ strand d (f b β) ∈ U := by
    cases d with
    | none => simp [strand, U]
    | some p =>
      rcases p with ⟨s, α⟩
      simp only [strand, U, mem_image, MisraE0.cell.injEq]
      constructor
      · rintro ⟨γ, hγ, hs, hα, rfl⟩
        exact ⟨f b γ, (hCf b γ).2 hγ, hs, hα, rfl⟩
      · rintro ⟨γ, hγ, hs, hα, hγβ⟩
        exact ⟨β, (hCf b β).1 (hγβ ▸ hγ), hs, hα, rfl⟩
  refine ⟨U, MisraE0.isClopen_cell_image false ⊥ hC, ⟨⊥, h₀, rfl⟩, by simp [U], ?_⟩
  intro i
  simpa only [targets, Bool.false_eq_true, ite_false, ite_true, f, ite_apply] using
    hstrand i.1 i.2.2 i.2.1

/-- The first attachment stage already admits a nonconstant continuous Boolean-valued map. -/
theorem exists_nonconstant_map (e : OmegaOne → OmegaOne) (he : Function.Injective e) :
    ∃ g : Space (targets e) → Bool, Continuous g ∧
      g (base (targets e) (MisraE0.cell false ⊥ ⊥)) = true ∧
      g (base (targets e) (MisraE0.apex false)) = false := by
  classical
  obtain ⟨U, hU, hx, ha, hpair⟩ := exists_invariant_clopen e he
  have h : ∀ i, U.boolIndicator (targets e i false) = U.boolIndicator (targets e i true) := by
    intro i
    simp only [Set.boolIndicator, ← hpair i]
  refine ⟨extend U.boolIndicator h, continuous_extend
    ((continuous_boolIndicator_iff_isClopen U).2 hU) h, ?_, ?_⟩
  · exact (U.mem_iff_boolIndicator _).1 hx
  · exact (U.notMem_iff_boolIndicator _).1 ha

end TopologyByExample.MisraAttachment

namespace TopologyByExample.MisraAttachment

instance {X ι : Type*} [TopologicalSpace X] [PSpace X] (t : ι → Bool → X) :
    PSpace (Space t) :=
  PSpace.of_isQuotientMap (isQuotientMap_quot_mk (r := Rel t))

/-- The canonical map of one attached copy. -/
def copy {X ι : Type*} (t : ι → Bool → X) (i : ι) (x : MisraE0) : Space t :=
  Quot.mk _ (.inr ⟨i, x⟩)

/-- An attached apex is identified with its designated old point. -/
theorem copy_apex {X ι : Type*} (t : ι → Bool → X) (i : ι) (s : Bool) :
    copy t i (MisraE0.apex s) = base t (t i s) := Quot.sound (Rel.attach i s)

/-- The old-space map is continuous. -/
theorem continuous_base {X ι : Type*} [TopologicalSpace X] (t : ι → Bool → X) :
    Continuous (base t) := continuous_quot_mk.comp continuous_inl

/-- Each attached-copy map is continuous. -/
theorem continuous_copy {X ι : Type*} [TopologicalSpace X] (t : ι → Bool → X) (i : ι) :
    Continuous (copy t i) :=
  continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)

/-- The extended function is constant on each attached copy. -/
theorem extend_copy {X ι Y : Type*} {t : ι → Bool → X} (g : X → Y)
    (h : ∀ i, g (t i false) = g (t i true)) (i : ι) (x : MisraE0) :
    extend g h (copy t i x) = g (t i false) := rfl

/-- Attach along every ordered pair, an explicit alternative to the printed sparse pattern. -/
def allPairs {X : Type*} (p : X × X) (s : Bool) : X := if s then p.2 else p.1

/-- Attaching along all pairs forces continuous maps to first-countable T₁ spaces to agree
on all points of the old space. -/
theorem apply_base_eq_allPairs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [FirstCountableTopology Y] [T1Space Y] {g : Space (allPairs (X := X)) → Y}
    (hg : Continuous g) (x y : X) : g (base allPairs x) = g (base allPairs y) := by
  have h := MisraE0.apply_apex_eq (hg.comp (continuous_copy allPairs (x, y)))
  simpa only [Function.comp_apply, copy_apex, allPairs, Bool.false_eq_true, ite_false,
    ite_true] using h

end TopologyByExample.MisraAttachment

namespace TopologyByExample.MisraAttachment

/-- The first printed-pattern stage admits a continuous real function separating old points. -/
theorem exists_nonconstant_real_map (e : OmegaOne → OmegaOne) (he : Function.Injective e) :
    ∃ g : Space (targets e) → ℝ, Continuous g ∧
      g (base (targets e) (MisraE0.cell false ⊥ ⊥)) = 1 ∧
      g (base (targets e) (MisraE0.apex false)) = 0 := by
  obtain ⟨g, hg, hx, ha⟩ := exists_nonconstant_map e he
  let v : Bool → ℝ := fun b ↦ if b then 1 else 0
  refine ⟨v ∘ g, continuous_of_discreteTopology.comp hg, ?_, ?_⟩
  · simp [Function.comp_apply, hx, v]
  · simp [Function.comp_apply, ha, v]

end TopologyByExample.MisraAttachment
end

/-! ## Topology of the Misra adjunction -/

section
open Set Topology

namespace TopologyByExample.MisraAttachment

/-- Compatible subsets of the old space and all attached copies. -/
structure Patch {X ι : Type*} (t : ι → Bool → X) where
  /-- The prescribed subset of the old space. -/
  old : Set X
  /-- The prescribed subset in each attached copy. -/
  fresh : ι → Set MisraE0
  agrees : ∀ i s, MisraE0.apex s ∈ fresh i ↔ t i s ∈ old

/-- Descend a compatible family of subsets to the adjunction. -/
def Patch.set {X ι : Type*} {t : ι → Bool → X} (P : Patch t) : Set (Space t) :=
  Set.ofPred <| Quot.lift
    (Sum.elim (fun x ↦ x ∈ P.old) (fun p : Σ _ : ι, MisraE0 ↦ p.2 ∈ P.fresh p.1)) (by
    intro a b h
    cases h with
    | attach i s => exact propext (P.agrees i s))

/-- The descended set has the prescribed old-space trace. -/
@[simp] theorem Patch.mem_set_base {X ι : Type*} {t : ι → Bool → X} (P : Patch t) (x : X) :
    base t x ∈ P.set ↔ x ∈ P.old := Iff.rfl

/-- The descended set has the prescribed trace on each copy. -/
@[simp] theorem Patch.mem_set_copy {X ι : Type*} {t : ι → Bool → X} (P : Patch t)
    (i : ι) (x : MisraE0) : copy t i x ∈ P.set ↔ x ∈ P.fresh i := Iff.rfl

/-- Compatible open subsets descend to an open subset of the quotient. -/
theorem Patch.isOpen {X ι : Type*} [TopologicalSpace X] {t : ι → Bool → X} (P : Patch t)
    (ho : IsOpen P.old) (hf : ∀ i, IsOpen (P.fresh i)) : IsOpen P.set := by
  apply (isQuotientMap_quot_mk (r := Rel t)).isOpen_preimage.mp
  apply isOpen_sum_iff.2
  exact ⟨ho, isOpen_sigma_iff.2 hf⟩

/-- Complement each constituent of a compatible patch. -/
def Patch.compl {X ι : Type*} {t : ι → Bool → X} (P : Patch t) : Patch t where
  old := P.oldᶜ
  fresh i := (P.fresh i)ᶜ
  agrees i s := not_congr (P.agrees i s)

/-- Complementation commutes with descending a patch. -/
theorem Patch.compl_set {X ι : Type*} {t : ι → Bool → X} (P : Patch t) :
    P.compl.set = P.setᶜ := by
  ext x
  induction x using Quot.inductionOn with
  | h x => cases x <;> rfl

/-- Compatible clopen subsets descend to a clopen subset. -/
theorem Patch.isClopen {X ι : Type*} [TopologicalSpace X] {t : ι → Bool → X} (P : Patch t)
    (ho : IsClopen P.old) (hf : ∀ i, IsClopen (P.fresh i)) : IsClopen P.set := by
  refine ⟨?_, P.isOpen ho.isOpen (fun i ↦ (hf i).isOpen)⟩
  apply isOpen_compl_iff.1
  rw [← P.compl_set]
  exact P.compl.isOpen ho.compl.isOpen (fun i ↦ (hf i).compl.isOpen)

/-- Disjoint compatible patches descend to disjoint subsets. -/
theorem Patch.disjoint {X ι : Type*} {t : ι → Bool → X} (P Q : Patch t)
    (ho : Disjoint P.old Q.old) (hf : ∀ i, Disjoint (P.fresh i) (Q.fresh i)) :
    Disjoint P.set Q.set := by
  apply disjoint_left.2
  intro z
  induction z using Quot.inductionOn with
  | h z =>
    cases z with
    | inl x => exact fun hp hq ↦ disjoint_left.1 ho hp hq
    | inr p => exact fun hp hq ↦ disjoint_left.1 (hf p.1) hp hq

/-- An apex lies in the selected apex tails exactly when its old point is selected. -/
theorem apex_mem_iUnion_apexNhd {X ι : Type*} (t : ι → Bool → X) (U : Set X)
    (δ : OmegaOne) (i : ι) (s : Bool) :
    MisraE0.apex s ∈ (⋃ r, ⋃ (_ : t i r ∈ U), MisraE0.apexNhd r δ) ↔ t i s ∈ U := by
  simp [MisraE0.apexNhd]

/-- Extend an old subset by the selected apex tails in every copy. -/
noncomputable def tailPatch {X ι : Type*} (t : ι → Bool → X) (U : Set X)
    (δ : OmegaOne) : Patch t where
  old := U
  fresh i := ⋃ s, ⋃ (_ : t i s ∈ U), MisraE0.apexNhd s δ
  agrees := apex_mem_iUnion_apexNhd t U δ

/-- Open old subsets have open tail extensions. -/
theorem isOpen_tailPatch {X ι : Type*} [TopologicalSpace X] (t : ι → Bool → X)
    {U : Set X} (hU : IsOpen U) (δ : OmegaOne) : IsOpen (tailPatch t U δ).set :=
  (tailPatch t U δ).isOpen hU (fun _ ↦ isOpen_iUnion fun s ↦
    isOpen_iUnion fun _ ↦ MisraE0.isOpen_apexNhd s δ)

/-- Tail extensions preserve disjointness of old subsets. -/
theorem disjoint_tailPatch {X ι : Type*} (t : ι → Bool → X) {U V : Set X}
    (hUV : Disjoint U V) (δ ε : OmegaOne) :
    Disjoint (tailPatch t U δ).set (tailPatch t V ε).set := by
  apply Patch.disjoint _ _ hUV
  intro i
  apply disjoint_left.2
  intro x hx hy
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hy
  by_cases hsr : s = r
  · subst r
    exact disjoint_left.1 hUV hs hr
  · exact disjoint_left.1 (MisraE0.disjoint_apexNhd hsr δ ε) hxs hyr

/-- Every pair of disjoint open sets has disjoint open extensions to the adjunction. -/
theorem exists_disjoint_open_extensions {X ι : Type*} [TopologicalSpace X]
    (t : ι → Bool → X) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) : ∃ U' V' : Set (Space t), IsOpen U' ∧ IsOpen V' ∧
      base t ⁻¹' U' = U ∧ base t ⁻¹' V' = V ∧ Disjoint U' V' := by
  exact ⟨(tailPatch t U ⊥).set, (tailPatch t V ⊥).set,
    isOpen_tailPatch t hU ⊥, isOpen_tailPatch t hV ⊥, rfl, rfl,
    disjoint_tailPatch t hUV ⊥ ⊥⟩

/-- Remember an old point represented by an apex, and discard all genuinely new points. -/
def oldLabel {X ι : Type*} (t : ι → Bool → X) : Space t → Option X :=
  Quot.lift (Sum.elim some (fun p : Σ _ : ι, MisraE0 ↦ match p.2 with
    | .apex s => some (t p.1 s)
    | _ => none)) (by intro a b h; cases h; rfl)

/-- No two old points are identified in the adjunction. -/
theorem base_injective {X ι : Type*} (t : ι → Bool → X) : Function.Injective (base t) := by
  intro x y h
  exact Option.some.inj (congrArg (oldLabel t) h)

/-- The old space has exactly its original topology inside the adjunction. -/
theorem isInducing_base {X ι : Type*} [TopologicalSpace X] (t : ι → Bool → X) :
    IsInducing (base t) := by
  constructor
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    exact ⟨(tailPatch t U ⊥).set, isOpen_tailPatch t hU ⊥, rfl⟩
  · rintro ⟨V, hV, rfl⟩
    exact hV.preimage (continuous_base t)

/-- The old space embeds into the adjunction. -/
theorem isEmbedding_base {X ι : Type*} [TopologicalSpace X] (t : ι → Bool → X) :
    IsEmbedding (base t) := ⟨isInducing_base t, base_injective t⟩

open scoped Classical in
/-- A subset of one copy that avoids both apices contains no apex of any copy. -/
theorem apex_mem_ite_iff {X ι : Type*} (t : ι → Bool → X) (i : ι)
    {U : Set MisraE0} (hU : ∀ s, MisraE0.apex s ∉ U) (j : ι) (s : Bool) :
    MisraE0.apex s ∈ (if j = i then U else ∅) ↔ t j s ∈ (∅ : Set X) := by
  by_cases hj : j = i <;> simp [hj, hU s]

open scoped Classical in
/-- A subset of one new copy, avoiding both attachment points. -/
noncomputable def singlePatch {X ι : Type*} (t : ι → Bool → X) (i : ι)
    (U : Set MisraE0) (hU : ∀ s, MisraE0.apex s ∉ U) : Patch t where
  old := ∅
  fresh j := if j = i then U else ∅
  agrees := apex_mem_ite_iff t i hU

/-- A clopen set in a copy that avoids both apices remains clopen after attachment. -/
theorem isClopen_singlePatch {X ι : Type*} [TopologicalSpace X] (t : ι → Bool → X)
    (i : ι) {U : Set MisraE0} (hU : IsClopen U) (ha : ∀ s, MisraE0.apex s ∉ U) :
    IsClopen (singlePatch t i U ha).set := by
  classical
  apply Patch.isClopen _ isClopen_empty
  intro j
  by_cases hj : j = i <;> simp [singlePatch, hj, hU, isClopen_empty]

/-- Non-apex points have clopen neighbourhoods avoiding both apices and any other fixed point. -/
theorem exists_clopen_avoiding {x y : MisraE0} (hx : ∀ s, x ≠ MisraE0.apex s)
    (hxy : x ≠ y) : ∃ U : Set MisraE0, IsClopen U ∧ x ∈ U ∧ y ∉ U ∧
      ∀ s, MisraE0.apex s ∉ U := by
  let F : Set MisraE0 := {y, MisraE0.apex false, MisraE0.apex true}
  have hF : IsClosed F :=
    (((finite_singleton (MisraE0.apex true)).insert (MisraE0.apex false)).insert y).isClosed
  have hxF : x ∈ Fᶜ := by simp [F, hxy, hx false, hx true]
  obtain ⟨U, hU, hxU, hsub⟩ := MisraE0.exists_isClopen_subset_of_ne_apex hx
    hF.isOpen_compl hxF
  refine ⟨U, hU, hxU, fun hy ↦ hsub hy (by simp [F]), ?_⟩
  intro s hs
  exact hsub hs (by cases s <;> simp [F])

/-- Every genuinely new point has a clopen separator from every distinct point. -/
theorem exists_clopen_separator_new {X ι : Type*} [TopologicalSpace X]
    (t : ι → Bool → X) (i : ι) {x : MisraE0} (hx : ∀ s, x ≠ MisraE0.apex s)
    {z : Space t} (hne : copy t i x ≠ z) :
    ∃ V : Set (Space t), IsClopen V ∧ copy t i x ∈ V ∧ z ∉ V := by
  classical
  induction z using Quot.inductionOn with
  | h z =>
    cases z with
    | inl y =>
      obtain ⟨U, hU, hxU, _, ha⟩ := exists_clopen_avoiding hx (hx false)
      refine ⟨(singlePatch t i U ha).set, isClopen_singlePatch t i hU ha, ?_, ?_⟩
      · simpa [singlePatch] using hxU
      · exact notMem_empty y
    | inr p =>
      rcases p with ⟨j, y⟩
      by_cases hij : j = i
      · subst j
        have hxy : x ≠ y := fun h ↦ hne (congrArg (copy t i) h)
        obtain ⟨U, hU, hxU, hyU, ha⟩ := exists_clopen_avoiding hx hxy
        refine ⟨(singlePatch t i U ha).set, isClopen_singlePatch t i hU ha, ?_, ?_⟩
        · simpa [singlePatch] using hxU
        · change y ∉ (singlePatch t i U ha).fresh i
          simpa [singlePatch] using hyU
      · obtain ⟨U, hU, hxU, _, ha⟩ := exists_clopen_avoiding hx (hx false)
        refine ⟨(singlePatch t i U ha).set, isClopen_singlePatch t i hU ha, ?_, ?_⟩
        · simpa [singlePatch] using hxU
        · change y ∉ (singlePatch t i U ha).fresh j
          simp [singlePatch, hij]

/-- Every point is old or is represented by a non-apex point of a new copy. -/
theorem base_or_new {X ι : Type*} (t : ι → Bool → X) (z : Space t) :
    (∃ x, z = base t x) ∨ ∃ i x, (∀ s, x ≠ MisraE0.apex s) ∧ z = copy t i x := by
  induction z using Quot.inductionOn with
  | h z =>
    cases z with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr p =>
      rcases p with ⟨i, x⟩
      cases x with
      | apex s => exact Or.inl ⟨t i s, copy_apex t i s⟩
      | row α => exact Or.inr ⟨i, .row α, by simp, rfl⟩
      | cell s α β => exact Or.inr ⟨i, .cell s α β, by simp, rfl⟩

instance {X ι : Type*} [TopologicalSpace X] [T2Space X] (t : ι → Bool → X) :
    T2Space (Space t) where
  t2 x y hxy := by
    rcases base_or_new t x with ⟨a, rfl⟩ | ⟨i, a, ha, rfl⟩
    · rcases base_or_new t y with ⟨b, rfl⟩ | ⟨j, b, hb, rfl⟩
      · have hab : a ≠ b := fun h ↦ hxy (congrArg (base t) h)
        obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
        obtain ⟨U', V', hU', hV', htraceU, htraceV, hdisj⟩ :=
          exists_disjoint_open_extensions t hU hV hUV
        refine ⟨U', V', hU', hV', ?_, ?_, hdisj⟩
        · exact (show a ∈ base t ⁻¹' U' from htraceU.symm ▸ haU)
        · exact (show b ∈ base t ⁻¹' V' from htraceV.symm ▸ hbV)
      · obtain ⟨V, hV, hbV, haV⟩ := exists_clopen_separator_new t j hb hxy.symm
        exact ⟨Vᶜ, V, hV.isClosed.isOpen_compl, hV.isOpen, haV, hbV,
          disjoint_compl_left⟩
    · obtain ⟨U, hU, haU, hyU⟩ := exists_clopen_separator_new t i ha hxy
      exact ⟨U, Uᶜ, hU.isOpen, hU.isClosed.isOpen_compl, haU, hyU, disjoint_compl_right⟩

/-- The old space has closed image in the adjunction. -/
theorem isClosed_range_base {X ι : Type*} [TopologicalSpace X] (t : ι → Bool → X) :
    IsClosed (range (base t)) := by
  classical
  apply isOpen_compl_iff.1
  apply isOpen_iff_mem_nhds.2
  intro z hz
  rcases base_or_new t z with ⟨a, rfl⟩ | ⟨i, x, hx, rfl⟩
  · exact False.elim (hz (mem_range_self a))
  · obtain ⟨U, hU, hxU, _, ha⟩ := exists_clopen_avoiding hx (hx false)
    let P := singlePatch t i U ha
    have hop : IsOpen P.set := (isClopen_singlePatch t i hU ha).isOpen
    have hxP : copy t i x ∈ P.set := by simpa [P, singlePatch] using hxU
    apply Filter.mem_of_superset (hop.mem_nhds hxP)
    intro z hzP
    rintro ⟨a, rfl⟩
    exact (show base t a ∉ P.set from notMem_empty a) hzP

/-- The old space is embedded as a closed subspace. -/
theorem isClosedEmbedding_base {X ι : Type*} [TopologicalSpace X] (t : ι → Bool → X) :
    IsClosedEmbedding (base t) := ⟨isEmbedding_base t, isClosed_range_base t⟩

end TopologyByExample.MisraAttachment
end

/-! ## Iterated all-pairs attachment of Misra's E₀ -/

section
open Topology

namespace TopologyByExample.MisraAllPairs
open MisraAttachment

/-- Start with E₀ and attach a fresh E₀ along every ordered pair at each subsequent stage. -/
def Stage : ℕ → Type
  | 0 => MisraE0
  | n + 1 => Space (allPairs (X := Stage n))

/-- The successive quotient topologies. -/
@[instance_reducible] def stageTopology : (n : ℕ) → TopologicalSpace (Stage n)
  | 0 => inferInstanceAs (TopologicalSpace MisraE0)
  | n + 1 => by
    let : TopologicalSpace (Stage n) := stageTopology n
    exact inferInstanceAs (TopologicalSpace (Space (allPairs (X := Stage n))))

instance (n : ℕ) : TopologicalSpace (Stage n) := stageTopology n

/-- The closed embedding of one stage into the next. -/
def step (n : ℕ) : Stage n → Stage (n + 1) := base allPairs

/-- Each bonding map is a closed embedding. -/
theorem isClosedEmbedding_step (n : ℕ) : IsClosedEmbedding (step n) :=
  isClosedEmbedding_base allPairs

instance (n : ℕ) : T2Space (Stage n) := by
  induction n with
  | zero => exact inferInstanceAs (T2Space MisraE0)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (T2Space (Space (allPairs (X := Stage n))))

instance (n : ℕ) : PSpace (Stage n) := by
  induction n with
  | zero => exact inferInstanceAs (PSpace MisraE0)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (PSpace (Space (allPairs (X := Stage n))))

/-- The relation identifying each point with its image in the next stage. -/
inductive Rel : (Σ n, Stage n) → (Σ n, Stage n) → Prop
  | next (n : ℕ) (x : Stage n) : Rel ⟨n, x⟩ ⟨n + 1, step n x⟩

/-- The countable direct limit with its quotient topology. -/
def Limit := Quot Rel

instance : TopologicalSpace Limit := inferInstanceAs (TopologicalSpace (Quot Rel))

instance : PSpace Limit := PSpace.of_isQuotientMap (isQuotientMap_quot_mk (r := Rel))

/-- The canonical map from a finite stage to the limit. -/
def toLimit (n : ℕ) (x : Stage n) : Limit := Quot.mk _ ⟨n, x⟩

/-- Each canonical map to the limit is continuous. -/
theorem continuous_toLimit (n : ℕ) : Continuous (toLimit n) :=
  continuous_quot_mk.comp continuous_sigmaMk

/-- The canonical maps agree along the bonding maps. -/
theorem toLimit_step (n : ℕ) (x : Stage n) :
    toLimit n x = toLimit (n + 1) (step n x) := Quot.sound (Rel.next n x)

/-- A continuous map on the next stage is constant on the preceding stage. -/
theorem apply_step_eq {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] [T1Space Y]
    (n : ℕ) {f : Stage (n + 1) → Y} (hf : Continuous f) (x y : Stage n) :
    f (step n x) = f (step n y) := apply_base_eq_allPairs hf x y

/-- A compatible distinguished point in every finite stage. -/
def point : (n : ℕ) → Stage n
  | 0 => MisraE0.apex false
  | n + 1 => step n (point n)

instance : Nonempty Limit := ⟨toLimit 0 (point 0)⟩

/-- All distinguished points have the same image in the limit. -/
theorem toLimit_point (n : ℕ) : toLimit n (point n) = toLimit 0 (point 0) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (toLimit_step n (point n)).symm.trans ih

/-- Continuous maps from the limit to first-countable T₁ spaces are constant on each stage. -/
theorem apply_toLimit_eq {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [T1Space Y] {f : Limit → Y} (hf : Continuous f) (n : ℕ) (x y : Stage n) :
    f (toLimit n x) = f (toLimit n y) := by
  rw [toLimit_step n x, toLimit_step n y]
  exact apply_step_eq n (hf.comp (continuous_toLimit (n + 1))) x y

/-- Every continuous map from the limit to a first-countable T₁ space is constant. -/
theorem apply_eq {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    [T1Space Y] {f : Limit → Y} (hf : Continuous f) (x y : Limit) : f x = f y := by
  have hp : ∀ z : Limit, f z = f (toLimit 0 (point 0)) := by
    intro z
    induction z using Quot.inductionOn with
    | h p =>
      rcases p with ⟨n, z⟩
      exact (apply_toLimit_eq hf n z (point n)).trans (congrArg f (toLimit_point n))
  exact (hp x).trans (hp y).symm

instance : StronglyConnectedSpace Limit where
  apply_eq_apply f x y := apply_eq f.continuous x y

instance : ConnectedSpace Limit where
  toNonempty := inferInstance
  toPreconnectedSpace := inferInstance

/-- A set-theoretic map back to the initial stage, with all fresh points sent to its apex. -/
def collapseToZero : (n : ℕ) → Stage n → Stage 0
  | 0 => id
  | n + 1 => fun x ↦ (oldLabel allPairs x).elim (point 0) (collapseToZero n)

/-- The set-theoretic collapse agrees along each bonding map. -/
theorem collapseToZero_step (n : ℕ) (x : Stage n) :
    collapseToZero (n + 1) (step n x) = collapseToZero n x := rfl

/-- The compatible collapse descends to a set-theoretic retraction of the limit. -/
def retractZero : Limit → Stage 0 :=
  Quot.lift (fun p : Σ n, Stage n ↦ collapseToZero p.1 p.2) (by
    intro a b h
    cases h
    rfl)

/-- The initial stage is not collapsed by the direct-limit equivalence relation. -/
theorem toLimit_zero_injective : Function.Injective (toLimit 0) := by
  intro x y h
  exact congrArg retractZero h

instance : Nontrivial Limit := by
  refine ⟨⟨toLimit 0 (MisraE0.apex false), toLimit 0 (MisraE0.apex true), ?_⟩⟩
  intro h
  have h' := toLimit_zero_injective h
  cases h'

end TopologyByExample.MisraAllPairs
end

/-! ## Hausdorffness of the all-pairs Misra limit -/

section
open Set Topology

namespace TopologyByExample.MisraAllPairs
open MisraAttachment

/-- Carry a point from one finite stage to any later stage. -/
def advance {n m : ℕ} (h : n ≤ m) (x : Stage n) : Stage m :=
  Nat.leRecOn h (fun {k} ↦ step k) x

@[simp] theorem advance_self (n : ℕ) (x : Stage n) : advance (le_refl n) x = x :=
  Nat.leRecOn_self x

/-- Advancing one more stage applies the bonding map. -/
theorem advance_succ {n m : ℕ} (h : n ≤ m) (x : Stage n) :
    advance (h.trans (Nat.le_succ m)) x = step m (advance h x) := Nat.leRecOn_succ h x

/-- Starting after the first bonding map gives the same later point. -/
theorem advance_succ_left {n m : ℕ} (h : n + 1 ≤ m) (x : Stage n) :
    advance h (step n x) = advance ((Nat.le_succ n).trans h) x :=
  Nat.leRecOn_succ_left x h

/-- Iterated bonding maps are continuous. -/
theorem continuous_advance {n m : ℕ} (h : n ≤ m) : Continuous (advance h) := by
  induction m, h using Nat.le_induction with
  | base =>
    have he : advance (le_refl n) = (id : Stage n → Stage n) := funext (advance_self n)
    rw [he]
    exact continuous_id
  | succ m h ih =>
    simpa only [show advance (h.trans (Nat.le_succ m)) = step m ∘ advance h from
      funext (advance_succ h)] using (isClosedEmbedding_step m).continuous.comp ih

/-- Advancing a point does not change its image in the limit. -/
theorem toLimit_advance {n m : ℕ} (h : n ≤ m) (x : Stage n) :
    toLimit m (advance h x) = toLimit n x := by
  induction m, h using Nat.le_induction with
  | base => simp only [advance_self]
  | succ m h ih =>
    rw [advance_succ h, ← toLimit_step]
    exact ih

/-- Extend a subset through all subsequent stages by apex tails. -/
noncomputable def forward {n m : ℕ} (h : n ≤ m) (U : Set (Stage n)) : Set (Stage m) :=
  Nat.leRecOn h (fun {k} V ↦ (tailPatch (allPairs (X := Stage k)) V ⊥).set) U

@[simp] theorem forward_self (n : ℕ) (U : Set (Stage n)) : forward (le_refl n) U = U :=
  Nat.leRecOn_self (motive := fun k ↦ Set (Stage k)) U

/-- The next extension is the tail patch of the current extension. -/
theorem forward_succ {n m : ℕ} (h : n ≤ m) (U : Set (Stage n)) :
    forward (h.trans (Nat.le_succ m)) U = (tailPatch allPairs (forward h U) ⊥).set :=
  Nat.leRecOn_succ (motive := fun k ↦ Set (Stage k)) h U

/-- Forward extensions of open sets are open. -/
theorem isOpen_forward {n m : ℕ} (h : n ≤ m) {U : Set (Stage n)} (hU : IsOpen U) :
    IsOpen (forward h U) := by
  induction m, h using Nat.le_induction with
  | base => simpa only [forward_self] using hU
  | succ m h ih =>
    rw [forward_succ h]
    exact isOpen_tailPatch allPairs ih ⊥

/-- Forward extensions of disjoint sets remain disjoint. -/
theorem disjoint_forward {n m : ℕ} (h : n ≤ m) {U V : Set (Stage n)}
    (hUV : Disjoint U V) : Disjoint (forward h U) (forward h V) := by
  induction m, h using Nat.le_induction with
  | base => simpa only [forward_self] using hUV
  | succ m h ih =>
    rw [forward_succ h, forward_succ h]
    exact disjoint_tailPatch allPairs ih ⊥ ⊥

/-- A subset at one stage determines compatible subsets at all stages. -/
noncomputable def thread (n : ℕ) (U : Set (Stage n)) (k : ℕ) : Set (Stage k) :=
  if h : n ≤ k then forward h U else advance (Nat.le_of_lt (Nat.lt_of_not_ge h)) ⁻¹' U

@[simp] theorem thread_self (n : ℕ) (U : Set (Stage n)) : thread n U n = U := by
  simp [thread]

/-- Successive members of a thread have exactly matching traces. -/
theorem thread_compatible (n : ℕ) (U : Set (Stage n)) (k : ℕ) :
    step k ⁻¹' thread n U (k + 1) = thread n U k := by
  by_cases h : n ≤ k
  · rw [thread, dite_eq_left (h.trans (Nat.le_succ k)), thread, dite_eq_left h, forward_succ h]
    rfl
  · by_cases h' : n ≤ k + 1
    · have heq : n = k + 1 := by omega
      subst n
      rw [thread_self, thread, dite_eq_right h]
      congr 1
      funext x
      exact ((advance_succ (le_refl k) x).trans (congrArg (step k) (advance_self k x))).symm
    · rw [thread, dite_eq_right h', thread, dite_eq_right h]
      ext x
      exact congrArg (fun y ↦ y ∈ U) (advance_succ_left (by omega) x) |> Iff.of_eq

/-- Every member of the thread of an open set is open. -/
theorem isOpen_thread (n : ℕ) {U : Set (Stage n)} (hU : IsOpen U) (k : ℕ) :
    IsOpen (thread n U k) := by
  unfold thread
  split_ifs with h
  · exact isOpen_forward h hU
  · exact hU.preimage (continuous_advance _)

/-- Threads of disjoint sets are pointwise disjoint. -/
theorem disjoint_thread (n : ℕ) {U V : Set (Stage n)} (hUV : Disjoint U V) (k : ℕ) :
    Disjoint (thread n U k) (thread n V k) := by
  unfold thread
  split_ifs with h
  · exact disjoint_forward h hUV
  · exact hUV.preimage _

/-- Descend a compatible thread to a subset of the limit. -/
noncomputable def limitSet (n : ℕ) (U : Set (Stage n)) : Set Limit :=
  Set.ofPred <| Quot.lift (fun p : Σ k, Stage k ↦ p.2 ∈ thread n U p.1) (by
    intro a b h
    cases h with
    | next k x =>
      exact congrArg (fun V : Set (Stage k) ↦ x ∈ V) (thread_compatible n U k).symm)

/-- The trace of a limit subset on each stage is its thread member. -/
@[simp] theorem preimage_limitSet (n : ℕ) (U : Set (Stage n)) (k : ℕ) :
    toLimit k ⁻¹' limitSet n U = thread n U k := rfl

/-- The limit extension has the original prescribed trace. -/
theorem preimage_limitSet_self (n : ℕ) (U : Set (Stage n)) :
    toLimit n ⁻¹' limitSet n U = U := thread_self n U

/-- Open stage subsets extend to open limit subsets. -/
theorem isOpen_limitSet (n : ℕ) {U : Set (Stage n)} (hU : IsOpen U) :
    IsOpen (limitSet n U) := by
  apply (isQuotientMap_quot_mk (r := Rel)).isOpen_preimage.mp
  exact isOpen_sigma_iff.2 (isOpen_thread n hU)

/-- Disjoint stage subsets have disjoint limit extensions. -/
theorem disjoint_limitSet (n : ℕ) {U V : Set (Stage n)} (hUV : Disjoint U V) :
    Disjoint (limitSet n U) (limitSet n V) := by
  apply disjoint_left.2
  intro z
  induction z using Quot.inductionOn with
  | h p => exact fun hu hv ↦ disjoint_left.1 (disjoint_thread n hUV p.1) hu hv

instance : T2Space Limit where
  t2 x y hxy := by
    induction x using Quot.inductionOn with
    | h p =>
      induction y using Quot.inductionOn with
      | h q =>
        rcases p with ⟨n, a⟩
        rcases q with ⟨m, b⟩
        let k := max n m
        let a' := advance (le_max_left n m) a
        let b' := advance (le_max_right n m) b
        have ha : toLimit k a' = toLimit n a := toLimit_advance _ a
        have hb : toLimit k b' = toLimit m b := toLimit_advance _ b
        have hab : a' ≠ b' := by
          intro h
          exact hxy (ha.symm.trans ((congrArg (toLimit k) h).trans hb))
        obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
        refine ⟨limitSet k U, limitSet k V, isOpen_limitSet k hU,
          isOpen_limitSet k hV, ?_, ?_, disjoint_limitSet k hUV⟩
        · change toLimit n a ∈ limitSet k U
          rw [← ha]
          exact (show a' ∈ toLimit k ⁻¹' limitSet k U from
            (preimage_limitSet_self k U).symm ▸ haU)
        · change toLimit m b ∈ limitSet k V
          rw [← hb]
          exact (show b' ∈ toLimit k ⁻¹' limitSet k V from
            (preimage_limitSet_self k V).symm ▸ hbV)

/-- Each finite stage has its original topology as a subspace of the limit. -/
theorem isInducing_toLimit (n : ℕ) : IsInducing (toLimit n) := by
  constructor
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hU
    exact ⟨limitSet n U, isOpen_limitSet n hU, preimage_limitSet_self n U⟩
  · rintro ⟨V, hV, rfl⟩
    exact hV.preimage (continuous_toLimit n)

/-- No two points of a finite stage are identified in the limit. -/
theorem toLimit_injective (n : ℕ) : Function.Injective (toLimit n) := by
  intro x y h
  by_contra hxy
  let U : Set (Stage n) := {y}ᶜ
  have hx : toLimit n x ∈ limitSet n U := by
    change x ∈ toLimit n ⁻¹' limitSet n U
    rw [preimage_limitSet_self]
    exact hxy
  have hy : toLimit n y ∉ limitSet n U := by
    change y ∉ toLimit n ⁻¹' limitSet n U
    rw [preimage_limitSet_self]
    exact fun h ↦ h rfl
  exact hy (h ▸ hx)

/-- Every finite stage embeds into the limit. -/
theorem isEmbedding_toLimit (n : ℕ) : IsEmbedding (toLimit n) :=
  ⟨isInducing_toLimit n, toLimit_injective n⟩

end TopologyByExample.MisraAllPairs
end
