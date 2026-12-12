/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.ChartCardinality
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.UltraconnectedMetacompact

/-!
# The `ω₁` right-order tail extension functor

Given any topological space `X`, `TopologyByExample.RightOrderOmegaOneTail X` is the disjoint union
`X ⊕ OmegaOne` where a set `U` is open if and only if:
1. `inl ⁻¹' U` is open in `X`;
2. `inr ⁻¹' U` is downward closed in `OmegaOne` (i.e. `β ≤ α → inr α ∈ U → inr β ∈ U`); and
3. if `U` meets `range inr`, then `range inl ⊆ U`.

The resulting space is always ultraconnected (hence normal, strongly connected, and path connected),
countably compact (hence countably metacompact), not Lindelöf (hence neither compact nor
paracompact), not biconnected, not T₁, and not regular. It preserves and reflects `T₀`, complete
normality, scatteredness, local connectedness, and local path connectedness; it is arc connected
whenever `X` is arc connected and nontrivial, locally arc connected whenever `X` is locally arc
connected, arc connected, and nontrivial, and fails arc connectedness whenever `X` has an isolated
point, is nonempty of cardinality strictly below continuum, or is nonempty and totally path
disconnected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-- Extending a topological space `X` at the top by `ω₁` with downward-closed open sets. -/
def RightOrderOmegaOneTail (X : Type*) : Type _ := X ⊕ OmegaOne

namespace RightOrderOmegaOneTail

variable {X : Type*}

/-- Inclusion of `X` into `RightOrderOmegaOneTail X`. -/
def inl (x : X) : RightOrderOmegaOneTail X := Sum.inl x

/-- Inclusion of `ω₁` into `RightOrderOmegaOneTail X`. -/
def inr (α : OmegaOne) : RightOrderOmegaOneTail X := Sum.inr α

/-- `inl` is injective. -/
theorem inl_injective : Function.Injective (inl : X → RightOrderOmegaOneTail X) :=
  Sum.inl_injective

/-- `inr` is injective. -/
theorem inr_injective : Function.Injective (inr : OmegaOne → RightOrderOmegaOneTail X) :=
  Sum.inr_injective

/-- Images of `inl` and `inr` are disjoint. -/
theorem inl_ne_inr (x : X) (α : OmegaOne) : inl x ≠ inr α := Sum.inl_ne_inr

/-- Four strictly increasing points in `ω₁`. -/
private def pt0 : OmegaOne := ⊥

private def pt1 : OmegaOne := (exists_gt pt0).choose

private def pt2 : OmegaOne := (exists_gt pt1).choose

private def pt3 : OmegaOne := (exists_gt pt2).choose

private theorem pt0_lt_pt1 : pt0 < pt1 := (exists_gt pt0).choose_spec

private theorem pt1_lt_pt2 : pt1 < pt2 := (exists_gt pt1).choose_spec

private theorem pt2_lt_pt3 : pt2 < pt3 := (exists_gt pt2).choose_spec

instance nonempty : Nonempty (RightOrderOmegaOneTail X) := ⟨inr pt0⟩

instance nontrivial : Nontrivial (RightOrderOmegaOneTail X) :=
  ⟨⟨inr pt0, inr pt1, fun h ↦ pt0_lt_pt1.ne (inr_injective h)⟩⟩

variable [TopologicalSpace X]

/-- Open-set predicate defining the topology on `RightOrderOmegaOneTail X`. -/
def IsOpenSet (U : Set (RightOrderOmegaOneTail X)) : Prop :=
  IsOpen (inl ⁻¹' U) ∧
  (∀ α β : OmegaOne, β ≤ α → inr α ∈ U → inr β ∈ U) ∧
  ((∃ α : OmegaOne, inr α ∈ U) → ∀ x : X, inl x ∈ U)

instance instTopologicalSpace : TopologicalSpace (RightOrderOmegaOneTail X) where
  IsOpen := IsOpenSet
  isOpen_univ := ⟨isOpen_univ, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  isOpen_inter U V hU hV :=
    ⟨hU.1.inter hV.1,
      fun α β hβα ⟨hαU, hαV⟩ ↦ ⟨hU.2.1 α β hβα hαU, hV.2.1 α β hβα hαV⟩,
      fun ⟨α, hαU, hαV⟩ x ↦ ⟨hU.2.2 ⟨α, hαU⟩ x, hV.2.2 ⟨α, hαV⟩ x⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun α β hβα hα ↦ ?_, fun ⟨α, hα⟩ x ↦ ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · obtain ⟨U, hU, hαU⟩ := mem_sUnion.1 hα
      exact mem_sUnion.2 ⟨U, hU, (hS U hU).2.1 α β hβα hαU⟩
    · obtain ⟨U, hU, hαU⟩ := mem_sUnion.1 hα
      exact mem_sUnion.2 ⟨U, hU, (hS U hU).2.2 ⟨α, hαU⟩ x⟩

/-- Characterisation of open sets in `RightOrderOmegaOneTail X`. -/
theorem isOpen_iff {U : Set (RightOrderOmegaOneTail X)} : IsOpen U ↔ IsOpenSet U := Iff.rfl

/-- Canonical basic open set `X ⊔ {β | β ≤ α}` in `RightOrderOmegaOneTail X`. -/
def upTo (α : OmegaOne) : Set (RightOrderOmegaOneTail X) :=
  { z | match z with
    | Sum.inl _ => True
    | Sum.inr β => β ≤ α }

/-- Each `upTo α` is open. -/
theorem isOpen_upTo (α : OmegaOne) : IsOpen (upTo (X := X) α) :=
  ⟨isOpen_univ, fun _ _ hγβ hβα ↦ hγβ.trans hβα, fun _ _ ↦ trivial⟩

/-- `inl : X → RightOrderOmegaOneTail X` is continuous. -/
theorem continuous_inl : Continuous (inl : X → RightOrderOmegaOneTail X) :=
  continuous_def.2 fun _ hU ↦ hU.1

/-- `X` embeds as an open subspace of `RightOrderOmegaOneTail X`. -/
theorem isOpenEmbedding_inl : IsOpenEmbedding (inl : X → RightOrderOmegaOneTail X) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_inl inl_injective
    fun U hU ↦ ?_
  refine ⟨?_, fun α _ _ hα ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
  · rwa [preimage_image_eq U inl_injective]
  · rcases hα with ⟨x, _, hx⟩
    exact (inl_ne_inr x α hx).elim
  · rcases hα with ⟨x, _, hx⟩
    exact (inl_ne_inr x α hx).elim

/-- Every point of `X` specializes to every tail point `inr α`. -/
theorem specializes_inl_inr (x : X) (α : OmegaOne) : inl x ⤳ inr α := by
  rw [specializes_iff_forall_open]
  intro U hU hα
  exact hU.2.2 ⟨α, hα⟩ x

/-- Specialization along the `ω₁` tail follows the ordinal order. -/
theorem specializes_inr_inr {β α : OmegaOne} (hβα : β ≤ α) :
    (inr β : RightOrderOmegaOneTail X) ⤳ inr α := by
  rw [specializes_iff_forall_open]
  intro U hU hα
  exact hU.2.1 α β hβα hα

/-- `RightOrderOmegaOneTail X` is ultraconnected. -/
instance ultraconnectedSpace : UltraconnectedSpace (RightOrderOmegaOneTail X) := by
  rw [ultraconnectedSpace_iff_exists_specializes]
  intro z₁ z₂
  rcases z₁ with x₁ | α₁ <;> rcases z₂ with x₂ | α₂
  · exact ⟨inr pt0, specializes_inl_inr x₁ pt0, specializes_inl_inr x₂ pt0⟩
  · exact ⟨inr α₂, specializes_inl_inr x₁ α₂, specializes_rfl⟩
  · exact ⟨inr α₁, specializes_rfl, specializes_inl_inr x₂ α₁⟩
  · exact ⟨inr (max α₁ α₂), specializes_inr_inr (le_max_left _ _),
      specializes_inr_inr (le_max_right _ _)⟩

/-- `RightOrderOmegaOneTail X` is connected. -/
instance connectedSpace : ConnectedSpace (RightOrderOmegaOneTail X) where
  isPreconnected_univ :=
    (inferInstance : PreconnectedSpace (RightOrderOmegaOneTail X)).isPreconnected_univ
  toNonempty := inferInstance

/-- `RightOrderOmegaOneTail X` is path connected. -/
instance pathConnectedSpace : PathConnectedSpace (RightOrderOmegaOneTail X) :=
  PathPreconnectedSpace.pathConnectedSpace

/-- `RightOrderOmegaOneTail X` is T₀ if and only if `X` is T₀. -/
theorem t0Space_iff : T0Space (RightOrderOmegaOneTail X) ↔ T0Space X := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.isEmbedding.t0Space, fun _ ↦ ⟨fun z₁ z₂ hin ↦ ?_⟩⟩
  rcases z₁ with x₁ | α₁ <;> rcases z₂ with x₂ | α₂
  · have hx : Inseparable x₁ x₂ := by
      rw [inseparable_iff_forall_isOpen]
      intro U hU
      have h := inseparable_iff_forall_isOpen.1 hin (inl '' U) (isOpenEmbedding_inl.isOpenMap U hU)
      change inl x₁ ∈ inl '' U ↔ inl x₂ ∈ inl '' U at h
      simpa [inl_injective.mem_set_image] using h
    exact congrArg inl hx.eq
  · have h2 : inr α₂ ∈ inl '' univ :=
      (inseparable_iff_forall_isOpen.1 hin (inl '' univ)
        (isOpenEmbedding_inl.isOpenMap univ isOpen_univ)).1 ⟨x₁, trivial, rfl⟩
    rcases h2 with ⟨y, _, hy⟩
    exact (inl_ne_inr y α₂ hy).elim
  · have h1 : inr α₁ ∈ inl '' univ :=
      (inseparable_iff_forall_isOpen.1 hin (inl '' univ)
        (isOpenEmbedding_inl.isOpenMap univ isOpen_univ)).2 ⟨x₂, trivial, rfl⟩
    rcases h1 with ⟨y, _, hy⟩
    exact (inl_ne_inr y α₁ hy).elim
  · have h1 : α₂ ≤ α₁ :=
      (inseparable_iff_forall_isOpen.1 hin (upTo α₁) (isOpen_upTo α₁)).1 (le_rfl : α₁ ≤ α₁)
    have h2 : α₁ ≤ α₂ :=
      (inseparable_iff_forall_isOpen.1 hin (upTo α₂) (isOpen_upTo α₂)).2 (le_rfl : α₂ ≤ α₂)
    exact congrArg inr (le_antisymm h2 h1)

/-- `RightOrderOmegaOneTail X` is T₀ whenever `X` is T₀. -/
instance t0Space [T0Space X] : T0Space (RightOrderOmegaOneTail X) :=
  t0Space_iff.2 ‹_›

/-- `RightOrderOmegaOneTail X` is never T₁. -/
theorem not_t1Space : ¬T1Space (RightOrderOmegaOneTail X) := fun _ ↦
  pt0_lt_pt1.ne (inr_injective (specializes_inr_inr (X := X) pt0_lt_pt1.le).eq)

/-- `RightOrderOmegaOneTail X` is never regular. -/
theorem not_regularSpace : ¬RegularSpace (RightOrderOmegaOneTail X) := fun _ ↦ by
  have h1 : (inr pt0 : RightOrderOmegaOneTail X) ⤳ inr pt1 := specializes_inr_inr pt0_lt_pt1.le
  have h2 : (inr pt1 : RightOrderOmegaOneTail X) ⤳ inr pt0 := h1.symm
  have hle : pt1 ≤ pt0 := h2.mem_open (isOpen_upTo pt0) (le_rfl : pt0 ≤ pt0)
  exact pt0_lt_pt1.not_ge hle

/-- `RightOrderOmegaOneTail X` is completely normal if and only if `X` is completely normal. -/
theorem completelyNormalSpace_iff :
    CompletelyNormalSpace (RightOrderOmegaOneTail X) ↔ CompletelyNormalSpace X := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.isInducing.completelyNormalSpace,
    fun _ ↦ ⟨fun A B hAB hBA ↦ separatedNhds_iff_disjoint.1 ?_⟩⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, haA⟩
  · exact ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, empty_disjoint univ⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hbB⟩
  · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, disjoint_empty univ⟩
  have hno_inr : ∀ {S T : Set (RightOrderOmegaOneTail X)}, Disjoint (closure S) T →
      Disjoint S (closure T) → S.Nonempty → ∀ α : OmegaOne, inr α ∉ T := by
    intro S T hST hTS ⟨s, hsS⟩ α hαT
    rcases s with x | β
    · exact disjoint_left.1 hST
        (closure_mono (singleton_subset_iff.2 hsS) (specializes_inl_inr x α).mem_closure) hαT
    · rcases le_total β α with hβα | hαβ
      · exact disjoint_left.1 hST
          (closure_mono (singleton_subset_iff.2 hsS) (specializes_inr_inr hβα).mem_closure) hαT
      · exact disjoint_left.1 hTS hsS
          (closure_mono (singleton_subset_iff.2 hαT) (specializes_inr_inr hαβ).mem_closure)
  have hA_sub : A ⊆ range inl := fun z hz ↦ by
    rcases z with x | α
    · exact ⟨x, rfl⟩
    · exact (hno_inr hBA.symm hAB.symm ⟨b, hbB⟩ α hz).elim
  have hB_sub : B ⊆ range inl := fun z hz ↦ by
    rcases z with x | α
    · exact ⟨x, rfl⟩
    · exact (hno_inr hAB hBA ⟨a, haA⟩ α hz).elim
  have h1 : Disjoint (closure (inl ⁻¹' A)) (inl ⁻¹' B) :=
    (hAB.preimage inl).mono_left (continuous_inl.closure_preimage_subset A)
  have h2 : Disjoint (inl ⁻¹' A) (closure (inl ⁻¹' B)) :=
    (hBA.preimage inl).mono_right (continuous_inl.closure_preimage_subset B)
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
  refine ⟨inl '' U, inl '' V,
    isOpenEmbedding_inl.isOpenMap U hU, isOpenEmbedding_inl.isOpenMap V hV,
    fun z hz ↦ ?_, fun z hz ↦ ?_, disjoint_image_of_injective inl_injective hUV⟩
  · obtain ⟨x, rfl⟩ := hA_sub hz
    exact ⟨x, hAU hz, rfl⟩
  · obtain ⟨x, rfl⟩ := hB_sub hz
    exact ⟨x, hBV hz, rfl⟩

/-- `RightOrderOmegaOneTail X` is completely normal whenever `X` is completely normal. -/
instance completelyNormalSpace [CompletelyNormalSpace X] :
    CompletelyNormalSpace (RightOrderOmegaOneTail X) :=
  completelyNormalSpace_iff.2 ‹_›

/-- Every countable open cover of `RightOrderOmegaOneTail X` contains the whole space. -/
theorem univ_mem_of_countable_cover {U : Set (Set (RightOrderOmegaOneTail X))}
    (hUc : U.Countable) (hUo : ∀ u ∈ U, IsOpen u) (hU : ⋃₀ U = univ) :
    univ ∈ U := by
  classical
  by_contra huniv
  have hmiss : ∀ u : U, ∃ γ : OmegaOne, inr γ ∉ (u : Set (RightOrderOmegaOneTail X)) := by
    intro u
    by_contra hall
    push Not at hall
    have hu_eq : (u : Set (RightOrderOmegaOneTail X)) = univ := by
      refine eq_univ_of_forall fun z ↦ ?_
      rcases z with x | α
      · exact (hUo u u.property).2.2 ⟨pt0, hall pt0⟩ x
      · exact hall α
    exact huniv (hu_eq ▸ u.property)
  choose γ hγ using hmiss
  have hct : (range γ).Countable := by
    have : Countable U := hUc.to_subtype
    exact countable_range γ
  obtain ⟨β, hβ⟩ := OmegaOne.bddAbove_of_countable hct
  obtain ⟨u, huU, hβu⟩ := mem_sUnion.1 (hU ▸ mem_univ (inr β) : inr β ∈ ⋃₀ U)
  have hle : γ ⟨u, huU⟩ ≤ β := hβ ⟨⟨u, huU⟩, rfl⟩
  exact hγ ⟨u, huU⟩ ((hUo u huU).2.1 β (γ ⟨u, huU⟩) hle hβu)

/-- `RightOrderOmegaOneTail X` is countably compact. -/
instance countablyCompactSpace : CountablyCompactSpace (RightOrderOmegaOneTail X) := by
  refine ⟨isCountablyCompact_iff_countable_open_cover'.2 fun U hUo hU ↦ ?_⟩
  have huniv : univ ∈ range U :=
    univ_mem_of_countable_cover (countable_range U) (forall_mem_range.2 hUo)
      (by rw [sUnion_range]; exact eq_univ_of_forall fun z ↦ hU (mem_univ z))
  obtain ⟨n, hn⟩ := huniv
  exact ⟨{n}, Set.finite_singleton n, fun z _ ↦
    mem_iUnion₂.2 ⟨n, mem_singleton n, hn.symm ▸ mem_univ z⟩⟩

/-- `RightOrderOmegaOneTail X` is countably metacompact. -/
instance countablyMetacompactSpace : CountablyMetacompactSpace (RightOrderOmegaOneTail X) :=
  ⟨fun U hUc hUo hU ↦ by
    have huniv : univ ∈ U := univ_mem_of_countable_cover hUc hUo hU
    refine ⟨{univ}, fun _ h ↦ h ▸ isOpen_univ, by simp,
      fun _ ↦ Set.toFinite _, fun _ h ↦ ⟨univ, huniv, h ▸ Subset.rfl⟩⟩⟩

/-- `RightOrderOmegaOneTail X` is never Lindelöf. -/
theorem not_lindelofSpace : ¬LindelofSpace (RightOrderOmegaOneTail X) := by
  intro hL
  obtain ⟨s, hsc, hscov⟩ := isLindelof_univ_iff.2 hL |>.elim_countable_subcover
    (upTo (X := X)) isOpen_upTo (fun z _ ↦ mem_iUnion.2 (by
      rcases z with x | α
      · exact ⟨pt0, trivial⟩
      · exact ⟨α, (le_rfl : α ≤ α)⟩))
  obtain ⟨β, hβ⟩ := OmegaOne.bddAbove_of_countable hsc
  obtain ⟨γ, hγ⟩ := exists_gt β
  obtain ⟨α, hαs, hγα⟩ := mem_iUnion₂.1 (hscov (mem_univ (inr γ)))
  exact hγ.not_ge ((show γ ≤ α from hγα).trans (hβ hαs))

/-- `RightOrderOmegaOneTail X` is never compact. -/
theorem not_compactSpace : ¬CompactSpace (RightOrderOmegaOneTail X) := fun _ ↦
  not_lindelofSpace (X := X) inferInstance

/-- `RightOrderOmegaOneTail X` is never paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace (RightOrderOmegaOneTail X) := fun _ ↦
  not_compactSpace (X := X)
    (compactSpace_of_ultraconnectedSpace_of_metacompactSpace (X := RightOrderOmegaOneTail X))

/-- `RightOrderOmegaOneTail X` is never biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace (RightOrderOmegaOneTail X) := fun _ ↦ by
  let S₁ : Set (RightOrderOmegaOneTail X) := {inr pt0, inr pt1}
  let S₂ : Set (RightOrderOmegaOneTail X) := {inr pt2, inr pt3}
  have hpc₁ : IsPathConnected S₁ :=
    isPathConnected_iff.2 ⟨⟨inr pt0, Or.inl rfl⟩, fun a ha b hb ↦ by
      have h0 : ∀ z ∈ S₁, JoinedIn S₁ (inr pt0) z := fun z hz ↦ by
        rcases hz with rfl | rfl
        · exact JoinedIn.refl (Or.inl rfl)
        · exact (specializes_inr_inr pt0_lt_pt1.le).joinedIn (Or.inl rfl) (Or.inr rfl)
      exact (h0 a ha).symm.trans (h0 b hb)⟩
  have hpc₂ : IsPathConnected S₂ :=
    isPathConnected_iff.2 ⟨⟨inr pt2, Or.inl rfl⟩, fun a ha b hb ↦ by
      have h2 : ∀ z ∈ S₂, JoinedIn S₂ (inr pt2) z := fun z hz ↦ by
        rcases hz with rfl | rfl
        · exact JoinedIn.refl (Or.inl rfl)
        · exact (specializes_inr_inr pt2_lt_pt3.le).joinedIn (Or.inl rfl) (Or.inr rfl)
      exact (h2 a ha).symm.trans (h2 b hb)⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    rintro _ (rfl | rfl) (h | h)
    · exact (pt0_lt_pt1.trans pt1_lt_pt2).ne (inr_injective h)
    · exact ((pt0_lt_pt1.trans pt1_lt_pt2).trans pt2_lt_pt3).ne (inr_injective h)
    · exact pt1_lt_pt2.ne (inr_injective h)
    · exact (pt1_lt_pt2.trans pt2_lt_pt3).ne (inr_injective h)
  have hnt₁ : S₁.Nontrivial :=
    ⟨inr pt0, Or.inl rfl, inr pt1, Or.inr rfl, fun h ↦ pt0_lt_pt1.ne (inr_injective h)⟩
  have hnt₂ : S₂.Nontrivial :=
    ⟨inr pt2, Or.inl rfl, inr pt3, Or.inr rfl, fun h ↦ pt2_lt_pt3.ne (inr_injective h)⟩
  rcases BiconnectedSpace.subsingleton_or_subsingleton
      hpc₁.isConnected.isPreconnected hpc₂.isConnected.isPreconnected hdisj with hs | hs
  · exact hnt₁.not_subsingleton hs
  · exact hnt₂.not_subsingleton hs

/-- `RightOrderOmegaOneTail X` is scattered if and only if `X` is scattered. -/
theorem scatteredSpace_iff :
    ScatteredSpace (RightOrderOmegaOneTail X) ↔ ScatteredSpace X := by
  classical
  refine ⟨fun _ ↦ ScatteredSpace.of_injective inl_injective continuous_inl,
    fun hS ↦ ⟨fun S hpp ↦ ?_⟩⟩
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
  by_cases hX : (inl ⁻¹' S).Nonempty
  · obtain ⟨x, hxS, U, hU, hUiso⟩ := ScatteredSpace.exists_isolated hX
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
    obtain ⟨w, ⟨hwV, hwS⟩, hwx⟩ := (accPt_iff_nhds.1 (hpp (inl x) hxS)) (inl '' V)
      ((isOpenEmbedding_inl.isOpenMap V hV).mem_nhds ⟨x, hxV, rfl⟩)
    obtain ⟨y, hyV, rfl⟩ := hwV
    exact hwx (congrArg inl (hUiso ⟨hVU hyV, hwS⟩))
  · have hord : (inr ⁻¹' S).Nonempty := by
      rcases z with x | α
      · exact (hX ⟨x, hz⟩).elim
      · exact ⟨α, hz⟩
    obtain ⟨α, hαS, hαmin⟩ := wellFounded_lt.has_min (inr ⁻¹' S) hord
    obtain ⟨w, ⟨hwU, hwS⟩, hwα⟩ := (accPt_iff_nhds.1 (hpp (inr α) hαS)) (upTo α)
      ((isOpen_upTo α).mem_nhds (le_rfl : α ≤ α))
    rcases w with x | β
    · exact hX ⟨x, hwS⟩
    · have hβα : β ≤ α := hwU
      have hαβ : α ≤ β := not_lt.1 fun hlt ↦ hαmin β hwS hlt
      exact hwα (congrArg inr (le_antisymm hβα hαβ))

/-- `RightOrderOmegaOneTail X` is scattered whenever `X` is scattered. -/
instance scatteredSpace [ScatteredSpace X] : ScatteredSpace (RightOrderOmegaOneTail X) :=
  scatteredSpace_iff.2 ‹_›

/-- Every basic open set `upTo α` is path connected. -/
theorem isPathConnected_upTo (α : OmegaOne) : IsPathConnected (upTo (X := X) α) := by
  refine ⟨inr α, (le_rfl : α ≤ α), fun z hz ↦ ?_⟩
  rcases z with x | β
  · exact ((specializes_inl_inr x α).joinedIn (F := upTo α) trivial (le_rfl : α ≤ α)).symm
  · exact ((specializes_inr_inr hz).joinedIn (F := upTo α) hz (le_rfl : α ≤ α)).symm

/-- `RightOrderOmegaOneTail X` is locally connected if and only if `X` is locally connected. -/
theorem locallyConnectedSpace_iff :
    LocallyConnectedSpace (RightOrderOmegaOneTail X) ↔ LocallyConnectedSpace X := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.locallyConnectedSpace, fun _ ↦ ?_⟩
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro z S hS
  obtain ⟨W, hWS, hW, hzW⟩ := mem_nhds_iff.1 hS
  rcases z with x | α
  · obtain ⟨V, hVnhds, hVconn, hVW⟩ :=
      locallyConnectedSpace_iff_connected_subsets.1 ‹_› x (inl ⁻¹' W) (hW.1.mem_nhds hzW)
    refine ⟨inl '' V, ?_, hVconn.image inl continuous_inl.continuousOn, ?_⟩
    · change inl '' V ∈ 𝓝 (inl x)
      rw [← isOpenEmbedding_inl.map_nhds_eq x]
      exact Filter.image_mem_map hVnhds
    · rintro _ ⟨u, hu, rfl⟩
      exact hWS (hVW hu)
  · refine ⟨upTo α, (isOpen_upTo α).mem_nhds (le_rfl : α ≤ α),
      (isPathConnected_upTo α).isConnected.isPreconnected, ?_⟩
    intro w hw
    rcases w with x | β
    · exact hWS (hW.2.2 ⟨α, hzW⟩ x)
    · exact hWS (hW.2.1 α β hw hzW)

/-- `RightOrderOmegaOneTail X` is locally path connected if and only if `X` is locally path
connected. -/
theorem locallyPathConnectedSpace_iff :
    LocallyPathConnectedSpace (RightOrderOmegaOneTail X) ↔ LocallyPathConnectedSpace X := by
  refine ⟨fun _ ↦ isOpenEmbedding_inl.locallyPathConnectedSpace, fun _ ↦ ?_⟩
  constructor
  intro z
  rw [hasBasis_self]
  intro S hS
  obtain ⟨W, hWS, hW, hzW⟩ := mem_nhds_iff.1 hS
  rcases z with x | α
  · obtain ⟨V, hVnhds, hVpc, hVW⟩ :=
      (hasBasis_self.1 (LocallyPathConnectedSpace.path_connected_basis x)) (inl ⁻¹' W)
        (hW.1.mem_nhds hzW)
    refine ⟨inl '' V, ?_, hVpc.image continuous_inl, ?_⟩
    · change inl '' V ∈ 𝓝 (inl x)
      rw [← isOpenEmbedding_inl.map_nhds_eq x]
      exact Filter.image_mem_map hVnhds
    · rintro _ ⟨u, hu, rfl⟩
      exact hWS (hVW hu)
  · refine ⟨upTo α, (isOpen_upTo α).mem_nhds (le_rfl : α ≤ α), isPathConnected_upTo α, ?_⟩
    intro w hw
    rcases w with x | β
    · exact hWS (hW.2.2 ⟨α, hzW⟩ x)
    · exact hWS (hW.2.1 α β hw hzW)

/-! ### Arc connectedness and local arc connectedness -/

/-- An injective path from `inl x` to `inr α` whose points all lie in `range inl ∪ {inr α}`. -/
private theorem exists_injective_path_inl_inr [ArcConnectedSpace X] [Nontrivial X]
    (x : X) (α : OmegaOne) :
    ∃ p : Path (inl x) (inr α), Function.Injective p ∧
      ∀ t : unitInterval, (∃ y, p t = inl y) ∨ p t = inr α := by
  classical
  obtain ⟨x', hxx'⟩ := exists_ne x
  obtain ⟨q, hq⟩ := ArcConnectedSpace.exists_injective_path x x' hxx'.symm
  let g : unitInterval → RightOrderOmegaOneTail X := fun t ↦
    if t = 1 then inr α else inl (q t)
  have hg_cont : Continuous g := by
    rw [continuous_def]
    intro W hW
    by_cases hmeet : ∃ β : OmegaOne, inr β ∈ W
    · by_cases hαW : inr α ∈ W
      · have heq : g ⁻¹' W = univ := by
          refine eq_univ_of_forall fun t ↦ ?_
          change g t ∈ W
          dsimp only [g]
          split_ifs
          · exact hαW
          · exact hW.2.2 hmeet _
        rw [heq]
        exact isOpen_univ
      · have heq : g ⁻¹' W = ({1} : Set unitInterval)ᶜ := by
          ext t
          simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, g]
          split_ifs with ht
          · simp [ht, hαW]
          · simp [ht, hW.2.2 hmeet]
        rw [heq]
        exact isClosed_singleton.isOpen_compl
    · push Not at hmeet
      have heq : g ⁻¹' W = ({1} : Set unitInterval)ᶜ ∩ q ⁻¹' (inl ⁻¹' W) := by
        ext t
        simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_singleton_iff, g]
        split_ifs with ht
        · simp [ht, hmeet α]
        · simp [ht]
      rw [heq]
      exact isClosed_singleton.isOpen_compl.inter (hW.1.preimage q.continuous)
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ heq
    dsimp only [g] at heq
    split_ifs at heq with h1 h2 h2
    · exact h1.trans h2.symm
    · exact (inl_ne_inr _ _ heq.symm).elim
    · exact (inl_ne_inr _ _ heq).elim
    · exact hq (inl_injective heq)
  refine ⟨{ toFun := g
            continuous_toFun := hg_cont
            source' := by simp [g]
            target' := by simp [g] }, hg_inj, fun t ↦ ?_⟩
  change (∃ y, g t = inl y) ∨ g t = inr α
  dsimp only [g]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl ⟨q t, rfl⟩

/-- An injective path from `inr α₁` to `inr α₂` (`α₁ ≠ α₂`) whose interior lies in `range inl`. -/
private theorem exists_injective_path_inr_inr [ArcConnectedSpace X] [Nontrivial X]
    {α₁ α₂ : OmegaOne} (hne : α₁ ≠ α₂) :
    ∃ p : Path (inr α₁ : RightOrderOmegaOneTail X) (inr α₂), Function.Injective p ∧
      ∀ t : unitInterval, (∃ y, p t = inl y) ∨ p t = inr α₁ ∨ p t = inr α₂ := by
  classical
  obtain ⟨x₁, x₂, hxne⟩ := exists_pair_ne X
  obtain ⟨q, hq⟩ := ArcConnectedSpace.exists_injective_path x₁ x₂ hxne
  let g : unitInterval → RightOrderOmegaOneTail X := fun t ↦
    if t = 0 then inr α₁ else if t = 1 then inr α₂ else inl (q t)
  have hg_cont : Continuous g := by
    rw [continuous_def]
    intro W hW
    by_cases hmeet : ∃ β : OmegaOne, inr β ∈ W
    · have hsub : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → g t ∈ W := fun t h0 h1 ↦ by
        simp only [g, h0, h1, ↓reduceIte]
        exact hW.2.2 hmeet _
      have hopen : IsOpen ((g ⁻¹' W)ᶜᶜ) := by
        have hfin : (g ⁻¹' W)ᶜ ⊆ ({0, 1} : Set unitInterval) := by
          intro t ht
          by_contra hnot
          simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
          exact ht (hsub t hnot.1 hnot.2)
        have hcl : IsClosed (g ⁻¹' W)ᶜ :=
          ((Set.finite_singleton (1 : unitInterval)).insert 0 |>.subset hfin).isClosed
        exact hcl.isOpen_compl
      rwa [compl_compl] at hopen
    · push Not at hmeet
      have heq : g ⁻¹' W = ({0, 1} : Set unitInterval)ᶜ ∩ q ⁻¹' (inl ⁻¹' W) := by
        ext t
        simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_insert_iff,
          mem_singleton_iff, not_or, g]
        by_cases h0 : t = 0
        · simp [h0, hmeet α₁]
        · by_cases h1 : t = 1
          · simp [h1, hmeet α₂]
          · simp [h0, h1]
      rw [heq]
      exact (((Set.finite_singleton (1 : unitInterval)).insert 0).isClosed.isOpen_compl).inter
        (hW.1.preimage q.continuous)
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ heq
    dsimp only [g] at heq
    by_cases h10 : t₁ = 0 <;> by_cases h20 : t₂ = 0
    · exact h10.trans h20.symm
    · simp only [h10, h20, ↓reduceIte] at heq
      split_ifs at heq with h21
      · exact (hne (inr_injective heq)).elim
      · exact (inl_ne_inr _ _ heq.symm).elim
    · simp only [h10, h20, ↓reduceIte] at heq
      split_ifs at heq with h11
      · exact (hne (inr_injective heq.symm)).elim
      · exact (inl_ne_inr _ _ heq).elim
    · simp only [h10, h20, ↓reduceIte] at heq
      by_cases h11 : t₁ = 1 <;> by_cases h21 : t₂ = 1
      · exact h11.trans h21.symm
      · simp only [h11, h21, ↓reduceIte] at heq
        exact (inl_ne_inr _ _ heq.symm).elim
      · simp only [h11, h21, ↓reduceIte] at heq
        exact (inl_ne_inr _ _ heq).elim
      · simp only [h11, h21, ↓reduceIte] at heq
        exact hq (inl_injective heq)
  refine ⟨{ toFun := g
            continuous_toFun := hg_cont
            source' := by simp [g]
            target' := by simp [g] }, hg_inj, fun t ↦ ?_⟩
  change (∃ y, g t = inl y) ∨ g t = inr α₁ ∨ g t = inr α₂
  dsimp only [g]
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨q t, rfl⟩

/-- Every basic open set `upTo α` is arc connected when `X` is arc connected and nontrivial. -/
theorem arcConnectedSpace_upTo [ArcConnectedSpace X] [Nontrivial X] (α : OmegaOne) :
    ArcConnectedSpace (upTo (X := X) α) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  have lift : ∀ {u v : upTo (X := X) α} (p : Path u.val v.val), Function.Injective p →
      (∀ t, p t ∈ upTo α) → ∃ q : Path u v, Function.Injective q := fun p hp hmem ↦
    ⟨{ toFun := fun t ↦ ⟨p t, hmem t⟩
       continuous_toFun := p.continuous.subtype_mk _
       source' := Subtype.ext p.source
       target' := Subtype.ext p.target },
     fun _ _ h ↦ hp (congrArg Subtype.val h)⟩
  rcases z₁ with ⟨x₁ | β₁, h₁⟩ <;> rcases z₂ with ⟨x₂ | β₂, h₂⟩
  · have hx : x₁ ≠ x₂ := fun h ↦ hne (Subtype.ext (congrArg inl h))
    obtain ⟨q, hq⟩ := ArcConnectedSpace.exists_injective_path x₁ x₂ hx
    exact lift (q.map continuous_inl) (inl_injective.comp hq) fun _ ↦ trivial
  · obtain ⟨p, hp, hmem⟩ := exists_injective_path_inl_inr x₁ β₂
    refine lift (u := ⟨inl x₁, h₁⟩) (v := ⟨inr β₂, h₂⟩) p hp fun t ↦ ?_
    rcases hmem t with ⟨y, hy⟩ | hy
    · rw [hy]; trivial
    · rw [hy]; exact h₂
  · obtain ⟨p, hp, hmem⟩ := exists_injective_path_inl_inr x₂ β₁
    refine lift (u := ⟨inr β₁, h₁⟩) (v := ⟨inl x₂, h₂⟩) p.symm
      (hp.comp unitInterval.symm_bijective.injective) fun t ↦ ?_
    rcases hmem (unitInterval.symm t) with ⟨y, hy⟩ | hy
    · change p (unitInterval.symm t) ∈ upTo α
      rw [hy]; trivial
    · change p (unitInterval.symm t) ∈ upTo α
      rw [hy]; exact h₁
  · have hβ : β₁ ≠ β₂ := fun h ↦ hne (Subtype.ext (congrArg inr h))
    obtain ⟨p, hp, hmem⟩ := exists_injective_path_inr_inr (X := X) hβ
    refine lift (u := ⟨inr β₁, h₁⟩) (v := ⟨inr β₂, h₂⟩) p hp fun t ↦ ?_
    rcases hmem t with ⟨y, hy⟩ | hy | hy
    · rw [hy]; trivial
    · rw [hy]; exact h₁
    · rw [hy]; exact h₂

/-- `RightOrderOmegaOneTail X` is arc connected whenever `X` is arc connected and nontrivial. -/
instance arcConnectedSpace [ArcConnectedSpace X] [Nontrivial X] :
    ArcConnectedSpace (RightOrderOmegaOneTail X) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  rcases z₁ with x₁ | α₁ <;> rcases z₂ with x₂ | α₂
  · have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg inl h)
    obtain ⟨q, hq⟩ := ArcConnectedSpace.exists_injective_path x₁ x₂ hx
    exact ⟨q.map continuous_inl, inl_injective.comp hq⟩
  · obtain ⟨p, hp, _⟩ := exists_injective_path_inl_inr x₁ α₂
    exact ⟨p, hp⟩
  · obtain ⟨p, hp, _⟩ := exists_injective_path_inl_inr x₂ α₁
    exact ⟨p.symm, hp.comp unitInterval.symm_bijective.injective⟩
  · have hα : α₁ ≠ α₂ := fun h ↦ hne (congrArg inr h)
    obtain ⟨p, hp, _⟩ := exists_injective_path_inr_inr (X := X) hα
    exact ⟨p, hp⟩

/-- `RightOrderOmegaOneTail X` is locally arc connected whenever `X` is locally arc connected,
arc connected, and nontrivial. -/
instance locallyArcConnectedSpace [LocallyArcConnectedSpace X] [ArcConnectedSpace X]
    [Nontrivial X] : LocallyArcConnectedSpace (RightOrderOmegaOneTail X) := by
  refine ⟨fun z U hU hz ↦ ?_⟩
  rcases z with x | α
  · obtain ⟨V, hV, hxV, hVU, hVarc⟩ :=
      LocallyArcConnectedSpace.exists_open x (inl ⁻¹' U) hU.1 hz
    refine ⟨inl '' V, isOpenEmbedding_inl.isOpenMap V hV, ⟨x, hxV, rfl⟩,
      image_subset_iff.2 hVU, ?_⟩
    refine ⟨fun a b hab ↦ ?_⟩
    obtain ⟨xa, hxaV, hxa⟩ := a.property
    obtain ⟨xb, hxbV, hxb⟩ := b.property
    have hxne : (⟨xa, hxaV⟩ : V) ≠ ⟨xb, hxbV⟩ := fun h ↦
      hab (Subtype.ext (hxa.symm.trans ((congrArg (fun v : V ↦ inl v.val) h).trans hxb)))
    obtain ⟨q, hq⟩ := hVarc.exists_injective_path ⟨xa, hxaV⟩ ⟨xb, hxbV⟩ hxne
    refine ⟨{ toFun := fun t ↦ ⟨inl (q t).val, ⟨(q t).val, (q t).property, rfl⟩⟩
              continuous_toFun :=
                (continuous_inl.comp (continuous_subtype_val.comp q.continuous)).subtype_mk _
              source' := Subtype.ext (by simpa [q.source] using hxa)
              target' := Subtype.ext (by simpa [q.target] using hxb) },
      fun _ _ h ↦ hq (Subtype.ext (inl_injective (congrArg Subtype.val h)))⟩
  · refine ⟨upTo α, isOpen_upTo α, (le_rfl : α ≤ α), fun w hw ↦ ?_, arcConnectedSpace_upTo α⟩
    rcases w with x | β
    · exact hU.2.2 ⟨α, hz⟩ x
    · exact hU.2.1 α β hw hz

/-- Local arc connectedness reflects to the open subspace `X`. -/
theorem not_locallyArcConnectedSpace_of_not (h : ¬LocallyArcConnectedSpace X) :
    ¬LocallyArcConnectedSpace (RightOrderOmegaOneTail X) := fun hLA ↦ by
  refine h ⟨fun x U hUo hxU ↦ ?_⟩
  obtain ⟨W, hWo, hxW, hWU, hWarc⟩ :=
    hLA.exists_open (inl x) (inl '' U) (isOpenEmbedding_inl.isOpenMap U hUo) ⟨x, hxU, rfl⟩
  refine ⟨inl ⁻¹' W, hWo.preimage continuous_inl, hxW, fun y hy ↦ ?_, ?_⟩
  · obtain ⟨u, huU, hueq⟩ := hWU hy
    exact inl_injective hueq ▸ huU
  · let e : (inl ⁻¹' W : Set X) ≃ₜ W :=
      { toFun := fun y ↦ ⟨inl y.val, y.property⟩
        invFun := fun z ↦ ⟨(hWU z.property).choose, by
          have hspec := (hWU z.property).choose_spec
          change inl (hWU z.property).choose ∈ W
          rw [hspec.2]
          exact z.property⟩
        left_inv := fun y ↦ Subtype.ext (inl_injective (hWU y.property).choose_spec.2)
        right_inv := fun z ↦ Subtype.ext (hWU z.property).choose_spec.2
        continuous_toFun := (continuous_inl.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          rw [continuous_induced_rng, isOpenEmbedding_inl.isInducing.continuous_iff]
          convert continuous_subtype_val using 1
          ext z
          exact (hWU z.property).choose_spec.2 }
    exact (Homeomorph.arcConnectedSpace_iff e).2 hWarc

/-- Any injective path in `RightOrderOmegaOneTail X` starting at `inl x` yields an injective
continuous map `unitInterval → X` starting at `x`. -/
private theorem exists_injective_continuous_unitInterval_of_arcConnectedSpace
    [ArcConnectedSpace (RightOrderOmegaOneTail X)] (x : X) :
    ∃ f : unitInterval → X, Continuous f ∧ Function.Injective f ∧ f 0 = x := by
  classical
  obtain ⟨γ, hγ⟩ := ArcConnectedSpace.exists_injective_path (inl x) (inr pt0) (inl_ne_inr x pt0)
  have hopen : IsOpen (γ ⁻¹' range inl) :=
    isOpenEmbedding_inl.isOpen_range.preimage γ.continuous
  have h0 : (0 : unitInterval) ∈ γ ⁻¹' range inl := ⟨x, γ.source.symm⟩
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 hopen 0 h0
  let ε : ℝ := min (δ / 2) 1
  have hεpos : 0 < ε := lt_min (half_pos hδpos) zero_lt_one
  have hεle1 : ε ≤ 1 := min_le_right _ _
  have hεltδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδpos)
  let scale : unitInterval → unitInterval := fun t ↦
    ⟨t.val * ε, mul_nonneg t.property.1 hεpos.le,
      (mul_le_mul_of_nonneg_right t.property.2 hεpos.le).trans (by simpa using hεle1)⟩
  have hscale_cont : Continuous scale :=
    (continuous_subtype_val.mul continuous_const).subtype_mk _
  have hscale_inj : Function.Injective scale := fun t₁ t₂ h ↦ by
    have hv : t₁.val * ε = t₂.val * ε := congrArg Subtype.val h
    exact Subtype.ext (mul_right_cancel₀ hεpos.ne' hv)
  have hscale_mem : ∀ t : unitInterval, scale t ∈ Metric.ball (0 : unitInterval) δ := fun t ↦ by
    change |t.val * ε - 0| < δ
    rw [sub_zero, abs_of_nonneg (mul_nonneg t.property.1 hεpos.le)]
    exact ((mul_le_mul_of_nonneg_right t.property.2 hεpos.le).trans (by simp)).trans_lt hεltδ
  have hlift : ∀ t : unitInterval, ∃ y : X, inl y = γ (scale t) :=
    fun t ↦ hδsub (hscale_mem t)
  choose f hf using hlift
  have hf_cont : Continuous f := by
    rw [isOpenEmbedding_inl.isInducing.continuous_iff]
    have hcomp : (inl ∘ f) = γ ∘ scale := funext hf
    rw [hcomp]
    exact γ.continuous.comp hscale_cont
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦
    hscale_inj (hγ ((hf t₁).symm.trans ((congrArg inl h).trans (hf t₂))))
  have hf0 : f 0 = x := by
    apply inl_injective
    have hs0 : scale 0 = 0 := Subtype.ext (by simp [scale])
    rw [hf 0, hs0, γ.source]
  exact ⟨f, hf_cont, hf_inj, hf0⟩

/-- If `X` has an isolated point, `RightOrderOmegaOneTail X` is not arc connected. -/
theorem not_arcConnectedSpace_of_hasIsolatedPoint (h : HasIsolatedPoint X) :
    ¬ArcConnectedSpace (RightOrderOmegaOneTail X) := fun _ ↦ by
  obtain ⟨x, hx⟩ := h
  obtain ⟨f, hfc, hfinj, hf0⟩ :=
    exists_injective_continuous_unitInterval_of_arcConnectedSpace (X := X) x
  have hpre : f ⁻¹' {x} = {0} := by
    ext t
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun ht ↦ hfinj (ht.trans hf0.symm), fun ht ↦ ht ▸ hf0⟩
  have ho : IsOpen ({0} : Set unitInterval) := hpre ▸ hx.preimage hfc
  have hall : ({0} : Set unitInterval) = univ :=
    IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ (singleton_nonempty 0)
  have h1 : (1 : unitInterval) ∈ ({0} : Set unitInterval) := hall ▸ mem_univ 1
  exact one_ne_zero h1

/-- If `X` is nonempty of cardinality strictly below continuum, `RightOrderOmegaOneTail X` is not
arc connected. -/
theorem not_arcConnectedSpace_of_cardinalityLessThanContinuum [Nonempty X]
    (h : CardinalityLessThanContinuum X) :
    ¬ArcConnectedSpace (RightOrderOmegaOneTail X) := fun _ ↦ by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨f, -, hfinj, -⟩ :=
    exists_injective_continuous_unitInterval_of_arcConnectedSpace (X := X) x
  let g : ULift unitInterval → X := fun t ↦ f t.down
  have hginj : Function.Injective g := fun t₁ t₂ heq ↦ ULift.ext (hfinj heq)
  have hcard : Cardinal.mk (ULift unitInterval) ≤ Cardinal.mk X :=
    Cardinal.mk_le_of_injective hginj
  have hcont : Cardinal.continuum = Cardinal.mk (ULift unitInterval) := by
    rw [Cardinal.mk_uLift, show Cardinal.mk unitInterval = Cardinal.continuum from
      Cardinal.mk_Icc_real zero_lt_one, Cardinal.lift_continuum]
  exact not_lt_of_ge (hcont.le.trans hcard) h

/-- If `X` is nonempty and totally path disconnected, `RightOrderOmegaOneTail X` is not arc
connected. -/
theorem not_arcConnectedSpace_of_totallyPathDisconnectedSpace [Nonempty X]
    [TotallyPathDisconnectedSpace X] :
    ¬ArcConnectedSpace (RightOrderOmegaOneTail X) := fun _ ↦ by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨f, hfc, hfinj, -⟩ :=
    exists_injective_continuous_unitInterval_of_arcConnectedSpace (X := X) x
  have heq : f 0 = f 1 := TotallyPathDisconnectedSpace.eq_of_joined _ _
    ⟨{ toFun := f, continuous_toFun := hfc, source' := rfl, target' := rfl }⟩
  exact zero_ne_one (hfinj heq)

end RightOrderOmegaOneTail

end TopologyByExample
