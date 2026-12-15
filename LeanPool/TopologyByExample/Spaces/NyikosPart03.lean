/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NyikosPart02
public import LeanPool.TopologyByExample.Theorems.CompleteArcSpace
public import LeanPool.TopologyByExample.Theorems.CompleteBernsteinSpace
public import LeanPool.TopologyByExample.Theorems.CountableClopenEnvelopes
public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactDecreasing
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.Dowker
public import LeanPool.TopologyByExample.Theorems.DowkerInterval

/-!
# Nyikos's spaces and related constructions (part 3)

Consolidated module combining the following components:
- `NyikosCovering`: The ascending-height cover obstruction
- `NyikosNormal`: Normality of the Nyikos space and its finite-height strips
- `NyikosSeparable`: Hereditary separability of the Nyikos space
- `NyikosOpenRows`: Horizontal traces of open sets in the Nyikos space
- `NyikosHereditaryNormal`: Hereditary normality of the actual Nyikos construction
- `NyikosDowker`: Nyikos's diamond Dowker space on the original carrier
- `NyikosPublicationResults`: Combined statements for the Nyikos construction
- `NyikosArcSpace`: The complete arc space over Nyikos's diamond Dowker space
- `NyikosBernsteinSpace`: The complete Bernstein space over Nyikos's diamond Dowker space

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## The ascending-height cover obstruction -/

noncomputable section
open Set Filter Topology
open scoped Cardinal

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

variable (E : StripEnumeration) (G : GuessingLadderSystem)

/-- The point with specified original ordinal coordinate and vertical height. -/
def rowPoint (k : ℕ) (b : OmegaOne) : BlockSpace E G := physicalEquiv.symm (b, k)

/-- The physical coordinates of a horizontal-row point are the specified ones. -/
@[simp]
theorem physicalEquiv_rowPoint (k : ℕ) (b : OmegaOne) :
    physicalEquiv (rowPoint E G k b) = (b, k) := physicalEquiv.apply_symm_apply _

/-- A horizontal-row point has its specified height. -/
theorem rowPoint_height (k : ℕ) (b : OmegaOne) : (rowPoint E G k b).2.2 = k :=
  congrArg Prod.snd (physicalEquiv_rowPoint E G k b)

/-- A guessed ladder row is contained in every uncountable subset of one horizontal row. -/
theorem exists_ladderRow_subset (S : Set (BlockSpace E G)) (k : ℕ)
    (hrow : S ⊆ {x | x.2.2 = k}) (hS : ¬ S.Countable) :
    ∃ a : OmegaOne, ∃ ha : 0 < a.toOrd.val, ladderRow E G a ha k ⊆ S := by
  let A : Set OmegaOne := {b | rowPoint E G k b ∈ S}
  have hA : ¬ A.Countable := by
    intro h
    apply hS
    apply (h.image (rowPoint E G k)).mono
    intro x hx
    refine ⟨(physicalEquiv x).1, ?_, ?_⟩
    · have he : rowPoint E G k (physicalEquiv x).1 = x := by
        apply physicalEquiv.injective
        rw [physicalEquiv_rowPoint]
        exact Prod.ext rfl (hrow hx).symm
      change rowPoint E G k (physicalEquiv x).1 ∈ S
      rw [he]
      exact hx
    · apply physicalEquiv.injective
      rw [physicalEquiv_rowPoint]
      exact Prod.ext rfl (hrow hx).symm
  obtain ⟨c, hc⟩ := G.guesses A hA
  obtain ⟨a, ha, hac⟩ := exists_blockStart c
  have hladder : ladderRow E G a ha k ⊆ S := by
    rintro x ⟨n, rfl⟩
    have h := hc (mem_range_self n)
    rw [← hac] at h
    exact h
  exact ⟨a, ha, hladder⟩

/-- An uncountable set confined to one row closes over a full upper-right rectangle. -/
theorem uncountable_row_closure (S : Set (BlockSpace E G)) (k : ℕ)
    (hrow : S ⊆ {x | x.2.2 = k}) (hS : ¬ S.Countable) :
    ∃ a : OmegaOne, ∃ _ha : 0 < a.toOrd.val,
      {x : BlockSpace E G | blockCoordinate a 0 ≤ (physicalEquiv x).1 ∧ k ≤ x.2.2} ⊆
        closure S := by
  obtain ⟨a, ha, hladder⟩ := exists_ladderRow_subset E G S k hrow hS
  exact ⟨a, ha, (upper_rectangle_subset_closure_ladderRow E G a ha k).trans
    (closure_mono hladder)⟩

/-- Any uncountable subset has an uncountable horizontal trace. -/
theorem exists_uncountable_row (S : Set (BlockSpace E G)) (hS : ¬ S.Countable) :
    ∃ k : ℕ, ¬ {x : BlockSpace E G | x ∈ S ∧ x.2.2 = k}.Countable := by
  by_contra h
  push Not at h
  apply hS
  apply (countable_iUnion h).mono
  intro x hx
  exact mem_iUnion.2 ⟨x.2.2, hx, rfl⟩

/-- The closure of every uncountable set contains an upper-right rectangle. -/
theorem uncountable_closure (S : Set (BlockSpace E G)) (hS : ¬ S.Countable) :
    ∃ a : OmegaOne, ∃ k : ℕ,
      {x : BlockSpace E G | blockCoordinate a 0 ≤ (physicalEquiv x).1 ∧ k ≤ x.2.2} ⊆
        closure S := by
  obtain ⟨k, hk⟩ := exists_uncountable_row E G S hS
  obtain ⟨a, _, ha⟩ := uncountable_row_closure E G
    {x | x ∈ S ∧ x.2.2 = k} k (fun _ hx ↦ hx.2) hk
  exact ⟨a, k, ha.trans (closure_mono (fun _ hx ↦ hx.1))⟩

/-- A closed subset of a finite-height strip must be countable. -/
theorem countable_closed_subset_height {F : Set (BlockSpace E G)} (hF : IsClosed F)
    (n : ℕ) (hFn : F ⊆ {x | x.2.2 < n}) : F.Countable := by
  by_contra hcount
  obtain ⟨a, k, hrect⟩ := uncountable_closure E G F hcount
  let x := rowPoint E G (max k n) (blockCoordinate a 0)
  have hx : x ∈ closure F := hrect ⟨by rw [physicalEquiv_rowPoint],
    by rw [rowPoint_height]; exact le_max_left k n⟩
  rw [hF.closure_eq] at hx
  have hn := hFn hx
  have hheight : x.2.2 = max k n := rowPoint_height E G _ _
  change x.2.2 < n at hn
  rw [hheight] at hn
  exact (not_lt_of_ge (le_max_right k n)) hn

/-- The block-coordinate carrier has cardinality exactly `ℵ₁`. -/
theorem cardinal_blockSpace : Cardinal.mk (BlockSpace E G) = ℵ₁ :=
  (Cardinal.mk_congr (show BlockSpace E G ≃ OrdinalStrip from physicalEquiv)).trans
    cardinal_ordinalStrip

/-- The constructed carrier is uncountable. -/
theorem not_countable_blockSpace : ¬ Countable (BlockSpace E G) := by
  intro hc
  let := hc
  have h := Cardinal.mk_le_aleph0 (α := BlockSpace E G)
  rw [cardinal_blockSpace E G] at h
  exact Cardinal.aleph0_lt_aleph_one.not_ge h

/-- The ascending finite-height cover has no countable closed shrinking. -/
theorem not_countablyMetacompactSpace : ¬ CountablyMetacompactSpace (BlockSpace E G) := by
  intro hc
  let := hc
  let F (n : ℕ) : Set (BlockSpace E G) := {x | n ≤ x.2.2}
  have hFclosed (n : ℕ) : IsClosed (F n) := by
    convert (isOpen_global_height_lt E G n).isClosed_compl using 1
    ext x
    change n ≤ x.2.2 ↔ ¬ x.2.2 < n
    exact ⟨not_lt_of_ge, le_of_not_gt⟩
  have hFmono : Antitone F := fun _ _ h _ hx ↦ h.trans hx
  have hFempty : ⋂ n, F n = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    exact (Nat.not_succ_le_self x.2.2) (mem_iInter.1 hx (x.2.2 + 1))
  obtain ⟨U, hUo, hFU, hUempty⟩ :=
    exists_open_supersets_of_countablyMetacompactSpace F hFclosed hFmono hFempty
  have hcount (n : ℕ) : (U n)ᶜ.Countable := by
    apply countable_closed_subset_height E G (hUo n).isClosed_compl n
    intro x hx
    change x.2.2 < n
    exact lt_of_not_ge (fun hn ↦ hx (hFU n hn))
  have hcUnion := countable_iUnion hcount
  have he : ⋃ n, (U n)ᶜ = univ := by rw [← compl_iInter, hUempty, compl_empty]
  rw [he, countable_univ_iff] at hcUnion
  exact not_countable_blockSpace E G hcUnion

end TopologyByExample.NyikosDowker
end

/-! ## Normality of the Nyikos space and its finite-height strips -/

noncomputable section
open Set Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

variable (E : StripEnumeration) (G : GuessingLadderSystem)

/-- The globally preserved Z record is clopen. -/
theorem isClopen_z (a : OmegaOne) :
    IsClopen (show Set (BlockSpace E G) from (stageFamily E G a).record zIndex |>.carrier) := by
  have hv := global_record_valid E G a zIndex
  refine ⟨?_, hv.isOpen⟩
  have hc := hv.closed
  rw [(stageFamily_good E G a).z_cut] at hc
  exact hc

/-- Every countable closed set is captured by its scheduled Z record. -/
theorem countableClopenEnvelopes : HasCountableClopenEnvelopes (BlockSpace E G) := by
  intro F hF hc
  obtain ⟨a, ha, he⟩ := exists_scheduled E F hc
  have hs : IsClosed ((stageFamily E G a).point ⁻¹' scheduled E a ha) := by
    rw [he]
    exact hF.preimage (isOpenEmbedding_stageInclusion E G a).continuous
  refine ⟨(stageFamily E G a).record zIndex |>.carrier, isClopen_z E G a,
    Record.countable _, ?_⟩
  exact he ▸ (stageFamily_selected E G a).closed_cover ha hs

/-- Two disjoint closed sets in the full space have a countable member. -/
theorem countable_or_countable_of_disjoint_closed {A B : Set (BlockSpace E G)}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    A.Countable ∨ B.Countable := by
  by_contra hn
  push Not at hn
  obtain ⟨a, j, ha⟩ := uncountable_closure E G A hn.1
  obtain ⟨b, k, hb⟩ := uncountable_closure E G B hn.2
  let x := rowPoint E G (max j k) (max (blockCoordinate a 0) (blockCoordinate b 0))
  have hxA : x ∈ closure A := ha ⟨by
    rw [physicalEquiv_rowPoint]; exact le_max_left _ _, by
    rw [rowPoint_height]; exact le_max_left _ _⟩
  have hxB : x ∈ closure B := hb ⟨by
    rw [physicalEquiv_rowPoint]; exact le_max_right _ _, by
    rw [rowPoint_height]; exact le_max_right _ _⟩
  rw [hA.closure_eq] at hxA
  rw [hB.closure_eq] at hxB
  exact disjoint_left.1 hd hxA hxB

instance : NormalSpace (BlockSpace E G) :=
  normalSpace_of_countable_clopen_envelopes (countableClopenEnvelopes E G)
    (fun _ _ ↦ countable_or_countable_of_disjoint_closed E G)

/-- The open subspace below a finite vertical height. -/
def HeightSpace (k : ℕ) := {x : BlockSpace E G // x.2.2 < k}

instance (k : ℕ) : TopologicalSpace (HeightSpace E G k) := inferInstanceAs
  (TopologicalSpace {x : BlockSpace E G // x.2.2 < k})

instance (k : ℕ) : T2Space (HeightSpace E G k) := inferInstanceAs
  (T2Space {x : BlockSpace E G // x.2.2 < k})

instance (k : ℕ) : ZeroDimensionalSpace (HeightSpace E G k) :=
  zeroDimensionalSpace_of_isInducing
    (show IsEmbedding (Subtype.val : HeightSpace E G k → BlockSpace E G) from
      IsEmbedding.subtypeVal).isInducing

instance (k : ℕ) : LocallyCompactSpace (HeightSpace E G k) :=
  (isOpen_global_height_lt E G k).isOpenEmbedding_subtypeVal.locallyCompactSpace

/-- Both the Z and the W record supply countable clopen envelopes in a strip. -/
theorem height_countableClopenEnvelopes (k : ℕ) :
    HasCountableClopenEnvelopes (HeightSpace E G k) := by
  intro F hF hc
  let A : Set (BlockSpace E G) := Subtype.val '' F
  obtain ⟨a, ha, he⟩ := exists_scheduled E A (hc.image Subtype.val)
  have hheight : scheduled E a ha ⊆ {x | x.2.2 < k} := by
    rw [he]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hclosed : IsClosed ((fun x : {x : (stageFamily E G a).Space | x.val.2.2 < k} ↦
      x.val.val) ⁻¹' scheduled E a ha) := by
    let f : {x : (stageFamily E G a).Space | x.val.2.2 < k} → HeightSpace E G k :=
      fun x ↦ ⟨stageInclusion E G a x.val, x.property⟩
    have hf : Continuous f := ((isOpenEmbedding_stageInclusion E G a).continuous.comp
      continuous_subtype_val).subtype_mk _
    have hp : f ⁻¹' F = (fun x : {x : (stageFamily E G a).Space | x.val.2.2 < k} ↦
        x.val.val) ⁻¹' A := by
      ext x
      change f x ∈ F ↔ (f x).val ∈ Subtype.val '' F
      exact (Subtype.val_injective.mem_set_image).symm
    rw [he, ← hp]
    exact hF.preimage hf
  have hz : ∀ (r : Record), r.carrier.Countable →
      IsClopen ((Subtype.val : HeightSpace E G k → BlockSpace E G) ⁻¹' r.carrier) →
      A ⊆ r.carrier → ∃ Z : Set (HeightSpace E G k),
        IsClopen Z ∧ Z.Countable ∧ F ⊆ Z := by
    intro r hr hro hAr
    refine ⟨Subtype.val ⁻¹' r.carrier, hro, hr.preimage Subtype.val_injective, ?_⟩
    exact fun x hx ↦ hAr ⟨x, hx, rfl⟩
  rcases (stageFamily_selected E G a).relative_cover ha k hheight hclosed with h | h
  · apply hz ((stageFamily E G a).record zIndex) (Record.countable _)
      ((isClopen_z E G a).preimage continuous_subtype_val)
    exact he ▸ h
  · apply hz ((stageFamily E G a).record (wIndex k)) (Record.countable _)
    · have hv := global_record_valid E G a (wIndex k)
      refine ⟨?_, hv.isOpen.preimage continuous_subtype_val⟩
      rw [← isOpen_compl_iff]
      have ho : IsOpen {x : BlockSpace E G | x.2.2 < k ∧
          x ∉ ((stageFamily E G a).record (wIndex k)).carrier} := by
        have hc := hv.closed
        rw [(stageFamily_good E G a).w_cut k] at hc
        exact hc
      convert ho.preimage (continuous_subtype_val (p := fun x : BlockSpace E G ↦ x.2.2 < k))
        using 1
      ext x
      exact ⟨fun hx ↦ ⟨x.property, hx⟩, fun hx ↦ hx.2⟩
    · exact he ▸ h

/-- Two disjoint relatively closed sets in a finite-height strip have a countable member. -/
theorem height_countable_or_countable_of_disjoint_closed (k : ℕ)
    {A B : Set (HeightSpace E G k)} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) : A.Countable ∨ B.Countable := by
  have rect {S : Set (HeightSpace E G k)} (hS : ¬ S.Countable) :
      ∃ a : OmegaOne, ∃ j < k,
        {x : BlockSpace E G | blockCoordinate a 0 ≤ (physicalEquiv x).1 ∧ j ≤ x.2.2} ⊆
          closure (Subtype.val '' S) := by
    have hi : ¬ (Subtype.val '' S).Countable := fun h ↦
      hS (countable_of_injective_of_countable_image Subtype.val_injective.injOn h)
    obtain ⟨j, hj⟩ := exists_uncountable_row E G (Subtype.val '' S) hi
    have hne : {x : BlockSpace E G | x ∈ Subtype.val '' S ∧ x.2.2 = j}.Nonempty :=
      Set.nonempty_iff_ne_empty.2 (fun he ↦ hj (he ▸ countable_empty))
    obtain ⟨x, ⟨y, hy, rfl⟩, hxy⟩ := hne
    obtain ⟨a, _, ha⟩ := uncountable_row_closure E G
      {x | x ∈ Subtype.val '' S ∧ x.2.2 = j} j (fun _ hx ↦ hx.2) hj
    exact ⟨a, j, hxy ▸ y.property, ha.trans (closure_mono (fun _ hx ↦ hx.1))⟩
  by_contra hn
  push Not at hn
  obtain ⟨a, j, hj, ha⟩ := rect hn.1
  obtain ⟨b, l, hl, hb⟩ := rect hn.2
  let x : HeightSpace E G k := ⟨rowPoint E G (max j l)
    (max (blockCoordinate a 0) (blockCoordinate b 0)), by
      rw [rowPoint_height]; exact max_lt hj hl⟩
  have hi : IsEmbedding (Subtype.val : HeightSpace E G k → BlockSpace E G) :=
    IsEmbedding.subtypeVal
  have hxA : x ∈ closure A := by
    have he : closure A = (Subtype.val : HeightSpace E G k → BlockSpace E G) ⁻¹'
        closure (Subtype.val '' A) := hi.closure_eq_preimage_closure_image A
    rw [he]
    apply ha
    exact ⟨by rw [physicalEquiv_rowPoint]; exact le_max_left _ _, by
      rw [rowPoint_height]; exact le_max_left _ _⟩
  have hxB : x ∈ closure B := by
    have he : closure B = (Subtype.val : HeightSpace E G k → BlockSpace E G) ⁻¹'
        closure (Subtype.val '' B) := hi.closure_eq_preimage_closure_image B
    rw [he]
    apply hb
    exact ⟨by rw [physicalEquiv_rowPoint]; exact le_max_right _ _, by
      rw [rowPoint_height]; exact le_max_right _ _⟩
  rw [hA.closure_eq] at hxA
  rw [hB.closure_eq] at hxB
  exact disjoint_left.1 hd hxA hxB

instance (k : ℕ) : NormalSpace (HeightSpace E G k) :=
  normalSpace_of_countable_clopen_envelopes (height_countableClopenEnvelopes E G k)
    (fun _ _ ↦ height_countable_or_countable_of_disjoint_closed E G k)

end TopologyByExample.NyikosDowker
end

/-! ## Hereditary separability of the Nyikos space -/

noncomputable section
open Set Filter Topology TopologicalSpace

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

variable (E : StripEnumeration) (G : GuessingLadderSystem)

/-- Any subset with bounded physical first coordinates is countable. -/
theorem countable_of_bounded {S : Set (BlockSpace E G)} (b : OmegaOne)
    (hS : ∀ x ∈ S, (physicalEquiv x).1 < b) : S.Countable :=
  Record.countable { carrier := S, bound := b, support := hS, cut := none }

/-- Each horizontal trace contains a countable subset dense in that trace. -/
theorem exists_countable_dense_row_subset (S : Set (BlockSpace E G)) (k : ℕ)
    (hrow : S ⊆ {x | x.2.2 = k}) :
    ∃ D : Set (BlockSpace E G), D.Countable ∧ D ⊆ S ∧ S ⊆ closure D := by
  by_cases hS : S.Countable
  · exact ⟨S, hS, subset_rfl, subset_closure⟩
  · obtain ⟨a, ha, hladder⟩ := exists_ladderRow_subset E G S k hrow hS
    let B : Set (BlockSpace E G) := {x | x ∈ S ∧ (physicalEquiv x).1 < blockCoordinate a 0}
    have hB : B.Countable := countable_of_bounded E G (blockCoordinate a 0) (fun _ hx ↦ hx.2)
    have hL : (ladderRow E G a ha k).Countable := countable_range _
    refine ⟨ladderRow E G a ha k ∪ B, hL.union hB, union_subset hladder (fun _ hx ↦ hx.1), ?_⟩
    intro x hx
    by_cases hfirst : (physicalEquiv x).1 < blockCoordinate a 0
    · exact subset_closure (Or.inr ⟨hx, hfirst⟩)
    · apply closure_mono (subset_union_left : ladderRow E G a ha k ⊆ _) _
      exact upper_rectangle_subset_closure_ladderRow E G a ha k
        ⟨le_of_not_gt hfirst, (hrow hx).ge⟩

/-- Every subset contains a countable subset dense in it. -/
theorem exists_countable_dense_subset (S : Set (BlockSpace E G)) :
    ∃ D : Set (BlockSpace E G), D.Countable ∧ D ⊆ S ∧ S ⊆ closure D := by
  classical
  have h (k : ℕ) := exists_countable_dense_row_subset E G
    {x | x ∈ S ∧ x.2.2 = k} k (fun _ hx ↦ hx.2)
  choose D hDc hDS hDense using h
  refine ⟨⋃ k, D k, countable_iUnion hDc, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact (hDS k hk).1
  · intro x hx
    exact closure_mono (subset_iUnion D x.2.2) (hDense x.2.2 ⟨hx, rfl⟩)

/-- Every subspace of the actual constructed space is separable. -/
theorem separableSpace_subspace (S : Set (BlockSpace E G)) : SeparableSpace S := by
  obtain ⟨D, hDc, hDS, hDense⟩ := exists_countable_dense_subset E G S
  rw [separableSpace_iff]
  refine ⟨(Subtype.val : S → BlockSpace E G) ⁻¹' D,
    hDc.preimage Subtype.val_injective, ?_⟩
  apply Subtype.dense_iff.2
  have he : (Subtype.val : S → BlockSpace E G) '' (Subtype.val ⁻¹' D) = D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hDS hx⟩, hx, rfl⟩
  rw [he]
  exact hDense

/-- In particular the constructed space is separable. -/
instance : SeparableSpace (BlockSpace E G) := by
  obtain ⟨D, hDc, _, hDense⟩ := exists_countable_dense_subset E G univ
  exact ⟨⟨D, hDc, fun _ ↦ hDense (mem_univ _)⟩⟩

end TopologyByExample.NyikosDowker
end

/-! ## Horizontal traces of open sets in the Nyikos space -/

noncomputable section
open Set Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

variable (E : StripEnumeration) (G : GuessingLadderSystem)

/-- Every full horizontal row is uncountable. -/
theorem not_countable_row (k : ℕ) : ¬ {x : BlockSpace E G | x.2.2 = k}.Countable := by
  intro hc
  obtain ⟨b, hb⟩ := exists_bound_of_countable (hc.image (fun x ↦ (physicalEquiv x).1))
  have h := hb ⟨rowPoint E G k b, rowPoint_height E G k b,
    congrArg Prod.fst (physicalEquiv_rowPoint E G k b)⟩
  exact lt_irrefl b h

/-- An uncountable complementary row forces the open upper part to be bounded. -/
theorem bounded_upper_part_of_uncountable_compl_row {U : Set (BlockSpace E G)}
    (hU : IsOpen U) (k : ℕ) (hc : ¬ {x | x ∉ U ∧ x.2.2 = k}.Countable) :
    ∃ a : OmegaOne, ∀ x ∈ U, k ≤ x.2.2 → (physicalEquiv x).1 < blockCoordinate a 0 := by
  obtain ⟨a, _, ha⟩ := uncountable_row_closure E G
    {x | x ∉ U ∧ x.2.2 = k} k (fun _ hx ↦ hx.2) hc
  refine ⟨a, fun x hx hk ↦ ?_⟩
  by_contra hn
  have hxc : x ∈ closure {x | x ∉ U ∧ x.2.2 = k} := ha ⟨le_of_not_gt hn, hk⟩
  have hs : {x : BlockSpace E G | x ∉ U ∧ x.2.2 = k} ⊆ Uᶜ := fun _ hx ↦ hx.1
  exact (closure_minimal hs hU.isClosed_compl hxc) hx

/-- Each horizontal trace of an open set is countable or co-countable. -/
theorem open_row_dichotomy {U : Set (BlockSpace E G)} (hU : IsOpen U) (k : ℕ) :
    {x | x ∈ U ∧ x.2.2 = k}.Countable ∨ {x | x ∉ U ∧ x.2.2 = k}.Countable := by
  by_cases hc : {x : BlockSpace E G | x ∉ U ∧ x.2.2 = k}.Countable
  · exact Or.inr hc
  · obtain ⟨a, ha⟩ := bounded_upper_part_of_uncountable_compl_row E G hU k hc
    exact Or.inl (countable_of_bounded E G (blockCoordinate a 0)
      (fun x hx ↦ ha x hx.1 hx.2.ge))

/-- A countable open row has an uncountable complementary row. -/
theorem uncountable_compl_row_of_countable {U : Set (BlockSpace E G)} (k : ℕ)
    (hc : {x | x ∈ U ∧ x.2.2 = k}.Countable) :
    ¬ {x | x ∉ U ∧ x.2.2 = k}.Countable := by
  intro hn
  apply not_countable_row E G k
  apply (hc.union hn).mono
  intro x hx
  by_cases hxu : x ∈ U
  · exact Or.inl ⟨hxu, hx⟩
  · exact Or.inr ⟨hxu, hx⟩

/-- If every row trace is uncountable, the open set has countable complement. -/
theorem countable_compl_of_uncountable_rows {U : Set (BlockSpace E G)} (hU : IsOpen U)
    (h : ∀ k, ¬ {x | x ∈ U ∧ x.2.2 = k}.Countable) : Uᶜ.Countable := by
  have hc (k : ℕ) : {x : BlockSpace E G | x ∉ U ∧ x.2.2 = k}.Countable :=
    (open_row_dichotomy E G hU k).resolve_left (h k)
  apply (countable_iUnion hc).mono
  exact fun x hx ↦ mem_iUnion.2 ⟨x.2.2, hx, rfl⟩

/-- Below the first countable row, the omitted points form a countable set. -/
theorem countable_compl_below_first {U : Set (BlockSpace E G)} (hU : IsOpen U) (k : ℕ)
    (h : ∀ j < k, ¬ {x | x ∈ U ∧ x.2.2 = j}.Countable) :
    {x : BlockSpace E G | x ∉ U ∧ x.2.2 < k}.Countable := by
  have hc (j : Fin k) : {x : BlockSpace E G | x ∉ U ∧ x.2.2 = j.val}.Countable :=
    (open_row_dichotomy E G hU j.val).resolve_left (h j.val j.isLt)
  apply (countable_iUnion hc).mono
  exact fun x hx ↦ mem_iUnion.2 ⟨⟨x.2.2, hx.2⟩, hx.1, rfl⟩

/-- A G record captures all points of an open set above its first countable row. -/
theorem exists_g_cover_upper {U : Set (BlockSpace E G)} (hU : IsOpen U) (k : ℕ)
    (hc : {x | x ∈ U ∧ x.2.2 = k}.Countable) :
    ∃ a : OmegaOne, ∀ x ∈ U, k ≤ x.2.2 →
      x ∈ ((stageFamily E G a).record (gIndex k)).carrier := by
  obtain ⟨a, ha⟩ := bounded_upper_part_of_uncountable_compl_row E G hU k
    (uncountable_compl_row_of_countable E G k hc)
  refine ⟨a, fun x hx hk ↦ ?_⟩
  have hxa : x.1 < a := (blockCoordinate_lt_start_iff x.1 a x.2.1).1 (ha x hx hk)
  exact (stageFamily_good E G a).g_contains k ⟨x, hxa⟩ hk

/-- The complement of a G record is open within the corresponding finite-height strip. -/
theorem isOpen_height_sdiff_g (a : OmegaOne) (k : ℕ) :
    IsOpen {x : BlockSpace E G | x.2.2 < k ∧
      x ∉ ((stageFamily E G a).record (gIndex k)).carrier} := by
  have hc := (global_record_valid E G a (gIndex k)).closed
  rw [(stageFamily_good E G a).g_cut k] at hc
  exact hc

end TopologyByExample.NyikosDowker
end

/-! ## Hereditary normality of the actual Nyikos construction -/

noncomputable section
open Set Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

variable (E : StripEnumeration) (G : GuessingLadderSystem)

/-- A first countable horizontal trace gives a normal open subspace. -/
theorem normalSpace_open_of_first_countable_row {U : Set (BlockSpace E G)}
    (hU : IsOpen U) (k : ℕ) (hk : {x | x ∈ U ∧ x.2.2 = k}.Countable)
    (hmin : ∀ j < k, ¬ {x | x ∈ U ∧ x.2.2 = j}.Countable) : NormalSpace U := by
  obtain ⟨a, ha⟩ := exists_g_cover_upper E G hU k hk
  let C : Set (BlockSpace E G) := ((stageFamily E G a).record (gIndex k)).carrier
  have hCo : IsOpen C := (global_record_valid E G a (gIndex k)).isOpen
  have hCc : C.Countable := Record.countable _
  have hsmall := countable_compl_below_first E G hU k hmin
  let V : Set U := Subtype.val ⁻¹' C
  have hbelow (x : U) (hx : x ∉ V) : x.val.2.2 < k :=
    lt_of_not_ge (fun hn ↦ hx (ha x.val x.property hn))
  have hV : IsClopen V := by
    refine ⟨?_, hCo.preimage continuous_subtype_val⟩
    rw [← isOpen_compl_iff]
    have he : Vᶜ = (Subtype.val : U → BlockSpace E G) ⁻¹'
        {x | x.2.2 < k ∧ x ∉ C} := by
      ext x
      exact ⟨fun hx ↦ ⟨hbelow x hx, hx⟩, fun hx ↦ hx.2⟩
    rw [he]
    exact (isOpen_height_sdiff_g E G a k).preimage continuous_subtype_val
  let : LocallyCompactSpace U := hU.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : Countable V := (hCc.preimage Subtype.val_injective).to_subtype
  let : LocallyCompactSpace V := hV.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let : SigmaCompactSpace V := sigmaCompactSpace_of_countable
  let : NormalSpace V := inferInstance
  let R : Set (HeightSpace E G k) := {x | x.val ∈ U ∧ x.val ∉ C}
  have hRo : IsOpen R := by
    have ho := (hU.inter (isOpen_height_sdiff_g E G a k)).preimage
      (continuous_subtype_val (p := fun x : BlockSpace E G ↦ x.2.2 < k))
    have he : R = (Subtype.val : HeightSpace E G k → BlockSpace E G) ⁻¹'
        (U ∩ {x | x.2.2 < k ∧ x ∉ C}) := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.1, x.property, hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩
    rw [he]
    exact ho
  have hRc : Rᶜ.Countable := by
    apply ((hsmall.union hCc).preimage
      (Subtype.val_injective : Function.Injective (Subtype.val : HeightSpace E G k →
        BlockSpace E G))).mono
    intro x hx
    by_cases hxU : x.val ∈ U
    · exact Or.inr (by by_contra hn; exact hx ⟨hxU, hn⟩)
    · exact Or.inl ⟨hxU, x.property⟩
  let : NormalSpace R := normalSpace_of_open_countable_compl
    (height_countableClopenEnvelopes E G k) hRo hRc
  let e : (Vᶜ : Set U) ≃ₜ R :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨⟨x.val.val, hbelow x.val x.property⟩,
            x.val.property, x.property⟩
          invFun := fun x ↦ ⟨⟨x.val.val, x.property.1⟩, x.property.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      continuous_toFun := by
        apply Continuous.subtype_mk
        change Continuous (fun x : (Vᶜ : Set U) ↦
          (⟨x.val.val, hbelow x.val x.property⟩ : HeightSpace E G k))
        exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        apply Continuous.subtype_mk
        change Continuous (fun x : R ↦ (⟨x.val.val, x.property.1⟩ : U))
        have hc₁ : Continuous (Subtype.val : R → HeightSpace E G k) :=
          continuous_subtype_val
        have hc₂ : Continuous (Subtype.val : HeightSpace E G k → BlockSpace E G) :=
          continuous_subtype_val
        exact (hc₂.comp hc₁).subtype_mk _ }
  let : NormalSpace (Vᶜ : Set U) := e.symm.normalSpace
  exact normalSpace_of_isClopen hV

/-- Every open subspace of the actual constructed topology is normal. -/
theorem normalSpace_open (U : Set (BlockSpace E G)) (hU : IsOpen U) : NormalSpace U := by
  classical
  by_cases h : ∃ k : ℕ, {x | x ∈ U ∧ x.2.2 = k}.Countable
  · exact normalSpace_open_of_first_countable_row E G hU (Nat.find h) (Nat.find_spec h)
      (fun j hj ↦ Nat.find_min h hj)
  · push Not at h
    exact normalSpace_of_open_countable_compl (countableClopenEnvelopes E G) hU
      (countable_compl_of_uncountable_rows E G hU h)

instance : CompletelyNormalSpace (BlockSpace E G) :=
  CompletelyNormalSpace.of_forall_isOpen_normalSpace (normalSpace_open E G)

end TopologyByExample.NyikosDowker
end

/-! ## Nyikos's diamond Dowker space on the original carrier -/

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Cardinal

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

variable (E : StripEnumeration) (G : GuessingLadderSystem)

instance : ScatteredSpace (BlockSpace E G) := by
  refine scatteredSpace_iff_exists_isolated.2 fun S hS ↦ ?_
  obtain ⟨_, ⟨x, hx, rfl⟩, hmin⟩ := wellFounded_lt.has_min _ (hS.image (fun x ↦ x.1))
  refine ⟨x, hx, basic E G x.1 x.2 0,
    (hasBasis_basic E G x.1 x.2).mem_of_mem trivial, ?_⟩
  rintro y ⟨hy, hyS⟩
  rcases basic_support E G x.1 x.2 0 hy with he | he
  · exact he
  · exact False.elim (hmin y.1 ⟨y, hyS, rfl⟩ he.1)

instance : CompletelyNormalSpace (PhysicalSpace E G) :=
  (physicalHomeomorph E G).isInducing.completelyNormalSpace

instance : SeparableSpace (PhysicalSpace E G) :=
  (physicalHomeomorph E G).isOpenEmbedding.separableSpace

instance : ScatteredSpace (PhysicalSpace E G) :=
  ScatteredSpace.of_injective (physicalHomeomorph E G).injective
    (physicalHomeomorph E G).continuous

instance : Nonempty (PhysicalSpace E G) := inferInstanceAs (Nonempty OrdinalStrip)

instance : Infinite (PhysicalSpace E G) :=
  Cardinal.aleph0_le_mk_iff.1 (by
    rw [cardinal_physicalSpace E G]
    exact Cardinal.aleph0_le_aleph 1)

instance : Nontrivial (PhysicalSpace E G) := inferInstance

/-- Every subspace of the original-carrier topology is separable. -/
theorem physical_separableSpace_subspace (S : Set (PhysicalSpace E G)) : SeparableSpace S := by
  let e := (physicalHomeomorph E G).isEmbedding.homeomorphImage S
  let : SeparableSpace (physicalHomeomorph E G '' S) :=
    separableSpace_subspace E G _
  exact e.isOpenEmbedding.separableSpace

/-- Every point in the original carrier has a countable open neighbourhood. -/
theorem physical_exists_countable_open_nhds (x : PhysicalSpace E G) :
    ∃ U : Set (PhysicalSpace E G), U.Countable ∧ IsOpen U ∧ x ∈ U := by
  obtain ⟨U, hc, ho, hx⟩ := exists_countable_open_nhds E G (physicalHomeomorph E G x)
  exact ⟨physicalHomeomorph E G ⁻¹' U, hc.preimage (physicalHomeomorph E G).injective,
    ho.preimage (physicalHomeomorph E G).continuous, hx⟩

/-- The original-carrier space has no point-finite refinement of every countable open cover. -/
theorem physical_not_countablyMetacompactSpace :
    ¬CountablyMetacompactSpace (PhysicalSpace E G) := fun h ↦
  not_countablyMetacompactSpace E G
    ((Homeomorph.countablyMetacompactSpace_iff (physicalHomeomorph E G)).mp h)

/-- The original-carrier space is not countably paracompact. -/
theorem physical_not_countablyParacompactSpace :
    ¬CountablyParacompactSpace (PhysicalSpace E G) := by
  intro h
  let := h
  exact physical_not_countablyMetacompactSpace E G inferInstance

/-- The product of the original-carrier space with the unit interval is not normal. -/
theorem physical_not_normalSpace_prod_unitInterval :
    ¬NormalSpace (PhysicalSpace E G × unitInterval) :=
  not_normalSpace_prod_unitInterval_of_not_countablyParacompactSpace
    (physical_not_countablyParacompactSpace E G)

/-- The delayed enumeration chosen from diamond. -/
def diamondEnumeration (h : Diamond) : StripEnumeration := Classical.choice h.stripEnumeration

/-- The whole-ladder guessing system chosen from diamond. -/
def diamondLadders (h : Diamond) : GuessingLadderSystem := Classical.choice h.guessing_ladders

/-- Nyikos's actual diamond construction on `ω₁ × ℕ`. -/
abbrev Space (h : Diamond) := PhysicalSpace (diamondEnumeration h) (diamondLadders h)

/-- The conditional construction has cardinality exactly `ℵ₁`. -/
theorem cardinal_space (h : Diamond) : Cardinal.mk (Space h) = ℵ₁ :=
  cardinal_physicalSpace _ _

/-- Diamond identifies this cardinality with the continuum. -/
theorem cardinal_space_continuum (h : Diamond) : Cardinal.mk (Space h) = Cardinal.continuum :=
  (cardinal_space h).trans h.continuum_hypothesis.symm

end TopologyByExample.NyikosDowker
end

/-! ## Combined statements for the Nyikos construction -/

noncomputable section
open Set Filter Topology

namespace TopologyByExample.NyikosDowker

open OrdinalCombinatorics

variable (E : StripEnumeration) (G : GuessingLadderSystem)

/-- The recursively chosen neighbourhood expressed in the original physical coordinates. -/
def physicalBasic (x : PhysicalSpace E G) (n : ℕ) : Set (PhysicalSpace E G) :=
  physicalHomeomorph E G ⁻¹'
    basic E G (physicalHomeomorph E G x).1 (physicalHomeomorph E G x).2 n

/-- Compact clopen neighbourhood bases and the exact open embeddings of earlier stages. -/
theorem compact_clopen_bases_and_stages :
    (∀ x : PhysicalSpace E G,
      (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (physicalBasic E G x) ∧
      ∀ n, IsCompact (physicalBasic E G x n) ∧ IsClopen (physicalBasic E G x n)) ∧
    (∀ a : OmegaOne, IsOpenEmbedding
      ((physicalHomeomorph E G).symm ∘ stageInclusion E G a)) := by
  constructor
  · intro x
    constructor
    · exact (physicalHomeomorph E G).isInducing.nhds_eq_comap x ▸
        (hasBasis_basic E G (physicalHomeomorph E G x).1
          (physicalHomeomorph E G x).2).comap (physicalHomeomorph E G)
    · intro n
      exact ⟨(physicalHomeomorph E G).isCompact_preimage.2 (isCompact_basic E G _ _ n),
        (isClopen_basic E G _ _ n).preimage (physicalHomeomorph E G).continuous⟩
  · intro a
    exact (physicalHomeomorph E G).symm.isOpenEmbedding.comp
      (isOpenEmbedding_stageInclusion E G a)

/-- Countable clopen envelopes together with normality of the whole constructed space. -/
theorem normal_and_countable_envelopes :
    NormalSpace (BlockSpace E G) ∧ HasCountableClopenEnvelopes (BlockSpace E G) :=
  ⟨inferInstance, countableClopenEnvelopes E G⟩

/-- Countable clopen envelopes and normality hold in every finite-height strip. -/
theorem height_normal_and_countable_envelopes (k : ℕ) :
    NormalSpace (HeightSpace E G k) ∧ HasCountableClopenEnvelopes (HeightSpace E G k) :=
  ⟨inferInstance, height_countableClopenEnvelopes E G k⟩

/-- Both the specified-ladder and arbitrary-uncountable-set closure conclusions. -/
theorem ladder_and_uncountable_closures :
    (∀ (a : OmegaOne) (ha : 0 < a.toOrd.val) (k : ℕ),
      {x : BlockSpace E G | blockCoordinate a 0 ≤ (physicalEquiv x).1 ∧ k ≤ x.2.2} ⊆
        closure (ladderRow E G a ha k)) ∧
    (∀ S : Set (BlockSpace E G), ¬ S.Countable → ∃ a : OmegaOne, ∃ k : ℕ,
      {x : BlockSpace E G | blockCoordinate a 0 ≤ (physicalEquiv x).1 ∧ k ≤ x.2.2} ⊆
        closure S) :=
  ⟨upper_rectangle_subset_closure_ladderRow E G, uncountable_closure E G⟩

end TopologyByExample.NyikosDowker
end

/-! ## The complete arc space over Nyikos's diamond Dowker space -/

noncomputable section
namespace TopologyByExample

open OrdinalCombinatorics

/-- The complete arc space over Nyikos's diamond Dowker space. -/
abbrev NyikosArcSpace (hdiam : Diamond) : Type := CompleteArcSpace (NyikosDowker.Space hdiam)

namespace NyikosArcSpace

/-- `NyikosArcSpace hdiam` is nonempty. -/
theorem nonempty (hdiam : Diamond) : Nonempty (NyikosArcSpace hdiam) := inferInstance

/-- `NyikosArcSpace hdiam` is nontrivial. -/
theorem nontrivial (hdiam : Diamond) : Nontrivial (NyikosArcSpace hdiam) := inferInstance

/-- `NyikosArcSpace hdiam` is Hausdorff. -/
theorem t2Space (hdiam : Diamond) : T2Space (NyikosArcSpace hdiam) := inferInstance

/-- `NyikosArcSpace hdiam` is completely normal. -/
theorem completelyNormalSpace (hdiam : Diamond) : CompletelyNormalSpace (NyikosArcSpace hdiam) :=
  inferInstance

/-- `NyikosArcSpace hdiam` is not countably metacompact. -/
theorem not_countablyMetacompactSpace (hdiam : Diamond) :
    ¬CountablyMetacompactSpace (NyikosArcSpace hdiam) :=
  CompleteArcSpace.not_countablyMetacompactSpace_of_not
    (NyikosDowker.physical_not_countablyMetacompactSpace _ _)

/-- `NyikosArcSpace hdiam` is not perfectly normal. -/
theorem not_perfectlyNormalSpace (hdiam : Diamond) :
    ¬PerfectlyNormalSpace (NyikosArcSpace hdiam) := by
  refine CompleteArcSpace.not_perfectlyNormalSpace_of_not fun h ↦ ?_
  let := h
  exact NyikosDowker.physical_not_countablyParacompactSpace
    (NyikosDowker.diamondEnumeration hdiam) (NyikosDowker.diamondLadders hdiam) inferInstance

/-- `NyikosArcSpace hdiam` is connected. -/
theorem connectedSpace (hdiam : Diamond) : ConnectedSpace (NyikosArcSpace hdiam) := inferInstance

/-- `NyikosArcSpace hdiam` is preconnected. -/
theorem preconnectedSpace (hdiam : Diamond) : PreconnectedSpace (NyikosArcSpace hdiam) :=
  inferInstance

/-- `NyikosArcSpace hdiam` is locally path connected. -/
theorem locallyPathConnectedSpace (hdiam : Diamond) :
    LocallyPathConnectedSpace (NyikosArcSpace hdiam) := inferInstance

/-- `NyikosArcSpace hdiam` is arc connected. -/
theorem arcConnectedSpace (hdiam : Diamond) : ArcConnectedSpace (NyikosArcSpace hdiam) :=
  inferInstance

/-- `NyikosArcSpace hdiam` is locally arc connected. -/
theorem locallyArcConnectedSpace (hdiam : Diamond) :
    LocallyArcConnectedSpace (NyikosArcSpace hdiam) := inferInstance

end NyikosArcSpace

end TopologyByExample
end

/-! ## The complete Bernstein space over Nyikos's diamond Dowker space -/

noncomputable section
namespace TopologyByExample

open OrdinalCombinatorics

/-- The complete Bernstein space over Nyikos's diamond Dowker space. -/
abbrev NyikosBernsteinSpace (hdiam : Diamond) : Type :=
  CompleteBernsteinSpace (NyikosDowker.Space hdiam)

namespace NyikosBernsteinSpace

/-- `NyikosBernsteinSpace hdiam` is nonempty. -/
theorem nonempty (hdiam : Diamond) : Nonempty (NyikosBernsteinSpace hdiam) := inferInstance

/-- `NyikosBernsteinSpace hdiam` is nontrivial. -/
theorem nontrivial (hdiam : Diamond) : Nontrivial (NyikosBernsteinSpace hdiam) := inferInstance

/-- `NyikosBernsteinSpace hdiam` is Hausdorff. -/
theorem t2Space (hdiam : Diamond) : T2Space (NyikosBernsteinSpace hdiam) := inferInstance

/-- `NyikosBernsteinSpace hdiam` is completely normal. -/
theorem completelyNormalSpace (hdiam : Diamond) :
    CompletelyNormalSpace (NyikosBernsteinSpace hdiam) :=
  inferInstance

/-- `NyikosBernsteinSpace hdiam` is not countably metacompact. -/
theorem not_countablyMetacompactSpace (hdiam : Diamond) :
    ¬CountablyMetacompactSpace (NyikosBernsteinSpace hdiam) :=
  CompleteBernsteinSpace.not_countablyMetacompactSpace_of_not
    (NyikosDowker.physical_not_countablyMetacompactSpace _ _)

/-- `NyikosBernsteinSpace hdiam` is not perfectly normal. -/
theorem not_perfectlyNormalSpace (hdiam : Diamond) :
    ¬PerfectlyNormalSpace (NyikosBernsteinSpace hdiam) := by
  refine CompleteBernsteinSpace.not_perfectlyNormalSpace_of_not fun h ↦ ?_
  let := h
  exact NyikosDowker.physical_not_countablyParacompactSpace
    (NyikosDowker.diamondEnumeration hdiam) (NyikosDowker.diamondLadders hdiam) inferInstance

/-- `NyikosBernsteinSpace hdiam` is connected. -/
theorem connectedSpace (hdiam : Diamond) : ConnectedSpace (NyikosBernsteinSpace hdiam) :=
  inferInstance

/-- `NyikosBernsteinSpace hdiam` is preconnected. -/
theorem preconnectedSpace (hdiam : Diamond) : PreconnectedSpace (NyikosBernsteinSpace hdiam) :=
  inferInstance

/-- `NyikosBernsteinSpace hdiam` is locally connected. -/
theorem locallyConnectedSpace (hdiam : Diamond) :
    LocallyConnectedSpace (NyikosBernsteinSpace hdiam) := inferInstance

/-- `NyikosBernsteinSpace hdiam` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace (hdiam : Diamond) :
    TotallyPathDisconnectedSpace (NyikosBernsteinSpace hdiam) := inferInstance

/-- `NyikosBernsteinSpace hdiam` is not strongly connected. -/
theorem not_stronglyConnectedSpace (hdiam : Diamond) :
    ¬StronglyConnectedSpace (NyikosBernsteinSpace hdiam) :=
  CompleteBernsteinSpace.not_stronglyConnectedSpace

/-- `NyikosBernsteinSpace hdiam` is not biconnected. -/
theorem not_biconnectedSpace (hdiam : Diamond) :
    ¬BiconnectedSpace (NyikosBernsteinSpace hdiam) :=
  CompleteBernsteinSpace.not_biconnectedSpace

end NyikosBernsteinSpace

end TopologyByExample
end
