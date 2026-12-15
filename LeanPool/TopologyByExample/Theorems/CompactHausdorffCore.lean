/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Zorn
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
public import LeanPool.TopologyByExample.Theorems.ChartCardinality
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.Separation

/-!
# Core ZFC obstruction theorems for Compact Hausdorff spaces

This file proves core ZFC implications connecting cardinality, weight, hereditary separability,
hereditary paracompactness, countable tightness, radiality, sequential compactness, nontrivial
convergent sequences, and scatteredness:

* Cardinality and weight bridges:
  `cardinalityLessThanContinuum_le`, `cardinalityContinuum_le`,
  `cardinalityContinuum_of_le_of_not_lt`, `cardinalityAtMostContinuum_le_two_to_c`,
  `secondCountable_t0_cardinalityAtMostContinuum`, `secondCountable_weightAtMostContinuum`,
  `separable_regular_weightAtMostContinuum`, `compact_t2_cardinalityAtMostContinuum_weight`,
  `weightAtMostContinuum_t0_cardinalityAtMostTwoToContinuum`.
* Hereditary separability and paracompactness:
  `hereditarilySeparable_separable`, `secondCountable_hereditarilySeparable`,
  `countable_hereditarilySeparable`, `hereditarilySeparable_countablyTight`,
  `linearlyOrderable_separable_hereditarilySeparable`, `hereditarilyParacompact_paracompact`,
  `hereditarilyParacompact_t2_completelyNormal`,
  `hereditarilyLindelof_regular_hereditarilyParacompact`,
  `metrizable_hereditarilyParacompact`.
* Tightness, radiality, convergent sequences, and scattered compacta:
  `sequential_countablyTight`, `frechetUrysohn_radial`, `radial_countablyTight_frechetUrysohn`,
  `linearlyOrderable_radial`, `radial_compact_t2_seqCompact`,
  `seqCompact_infinite_hasNontrivialConvergentSequence`,
  `finite_not_hasNontrivialConvergentSequence`,
  `sequentiallyDiscrete_not_hasNontrivialConvergentSequence`,
  `not_hasNontrivialConvergentSequence_t1_sequentiallyDiscrete`,
  `compact_t2_countable_scattered`, `compact_t2_scattered_seqCompact`,
  `compact_t2_scattered_firstCountable_countable`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.CompactHausdorff

universe u

/-! ### Helper for order-topology neighbourhoods -/

/-- In an order topology on a linear order, every neighbourhood of `x` contains one of `univ`,
`Ioi a` (`a < x`), `Iio b` (`x < b`), or `Ioo a b` (`a < x < b`). -/
theorem orderTopology_nhds_cases {α : Type u} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {x : α} {V : Set α} (hV : V ∈ 𝓝 x) :
    (∀ y : α, y ∈ V) ∨
      (∃ a, a < x ∧ Ioi a ⊆ V) ∨
      (∃ b, x < b ∧ Iio b ⊆ V) ∨
      (∃ a b, a < x ∧ x < b ∧ Ioo a b ⊆ V) := by
  obtain ⟨U, hUV, hUo, hxU⟩ := mem_nhds_iff.1 hV
  have hgen : TopologicalSpace.GenerateOpen {s : Set α | ∃ a, s = Ioi a ∨ s = Iio a} U := by
    rwa [OrderTopology.topology_eq_generate_intervals (α := α)] at hUo
  suffices h : ∀ {W : Set α},
      TopologicalSpace.GenerateOpen {s : Set α | ∃ a, s = Ioi a ∨ s = Iio a} W → x ∈ W →
      (W = Set.univ) ∨ (∃ a, a < x ∧ Ioi a ⊆ W) ∨ (∃ b, x < b ∧ Iio b ⊆ W) ∨
        (∃ a b, a < x ∧ x < b ∧ Ioo a b ⊆ W) by
    rcases h hgen hxU with rfl | ⟨a, ha, hsub⟩ | ⟨b, hb, hsub⟩ | ⟨a, b, ha, hb, hsub⟩
    · exact Or.inl fun y ↦ hUV (mem_univ y)
    · exact Or.inr (Or.inl ⟨a, ha, hsub.trans hUV⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b, hb, hsub.trans hUV⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, ha, hb, hsub.trans hUV⟩))
  intro W hW
  induction hW with
  | basic s hs =>
    intro hxs
    rcases hs with ⟨a, rfl | rfl⟩
    · exact Or.inr (Or.inl ⟨a, hxs, Subset.rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, hxs, Subset.rfl⟩))
  | univ =>
    intro _; exact Or.inl rfl
  | inter s t _ _ ihs iht =>
    intro ⟨hxs, hxt⟩
    rcases ihs hxs with rfl | ⟨a₁, ha₁, hs₁⟩ | ⟨b₁, hb₁, hs₁⟩ | ⟨a₁, b₁, ha₁, hb₁, hs₁⟩
    · rcases iht hxt with rfl | ⟨a₂, ha₂, ht₂⟩ | ⟨b₂, hb₂, ht₂⟩ | ⟨a₂, b₂, ha₂, hb₂, ht₂⟩
      · exact Or.inl (univ_inter _)
      · exact Or.inr (Or.inl ⟨a₂, ha₂, fun y hy ↦ ⟨trivial, ht₂ hy⟩⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨b₂, hb₂, fun y hy ↦ ⟨trivial, ht₂ hy⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a₂, b₂, ha₂, hb₂, fun y hy ↦ ⟨trivial, ht₂ hy⟩⟩))
    · rcases iht hxt with rfl | ⟨a₂, ha₂, ht₂⟩ | ⟨b₂, hb₂, ht₂⟩ | ⟨a₂, b₂, ha₂, hb₂, ht₂⟩
      · exact Or.inr (Or.inl ⟨a₁, ha₁, fun y hy ↦ ⟨hs₁ hy, trivial⟩⟩)
      · exact Or.inr (Or.inl ⟨max a₁ a₂, max_lt ha₁ ha₂, fun y hy ↦
          ⟨hs₁ (lt_of_le_of_lt (le_max_left _ _) hy), ht₂ (lt_of_le_of_lt (le_max_right _ _) hy)⟩⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨a₁, b₂, ha₁, hb₂, fun y ⟨h1, h2⟩ ↦ ⟨hs₁ h1, ht₂ h2⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨max a₁ a₂, b₂, max_lt ha₁ ha₂, hb₂, fun y ⟨h1, h2⟩ ↦
          ⟨hs₁ (lt_of_le_of_lt (le_max_left _ _) h1),
            ht₂ ⟨lt_of_le_of_lt (le_max_right _ _) h1, h2⟩⟩⟩))
    · rcases iht hxt with rfl | ⟨a₂, ha₂, ht₂⟩ | ⟨b₂, hb₂, ht₂⟩ | ⟨a₂, b₂, ha₂, hb₂, ht₂⟩
      · exact Or.inr (Or.inr (Or.inl ⟨b₁, hb₁, fun y hy ↦ ⟨hs₁ hy, trivial⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a₂, b₁, ha₂, hb₁, fun y ⟨h1, h2⟩ ↦ ⟨hs₁ h2, ht₂ h1⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨min b₁ b₂, lt_min hb₁ hb₂, fun y hy ↦
          ⟨hs₁ (lt_of_lt_of_le hy (min_le_left _ _)), ht₂ (lt_of_lt_of_le hy (min_le_right _ _))⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a₂, min b₁ b₂, ha₂, lt_min hb₁ hb₂, fun y ⟨h1, h2⟩ ↦
          ⟨hs₁ (lt_of_lt_of_le h2 (min_le_left _ _)),
            ht₂ ⟨h1, lt_of_lt_of_le h2 (min_le_right _ _)⟩⟩⟩))
    · rcases iht hxt with rfl | ⟨a₂, ha₂, ht₂⟩ | ⟨b₂, hb₂, ht₂⟩ | ⟨a₂, b₂, ha₂, hb₂, ht₂⟩
      · exact Or.inr (Or.inr (Or.inr ⟨a₁, b₁, ha₁, hb₁, fun y hy ↦ ⟨hs₁ hy, trivial⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨max a₁ a₂, b₁, max_lt ha₁ ha₂, hb₁, fun y ⟨h1, h2⟩ ↦
          ⟨hs₁ ⟨lt_of_le_of_lt (le_max_left _ _) h1, h2⟩,
            ht₂ (lt_of_le_of_lt (le_max_right _ _) h1)⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a₁, min b₁ b₂, ha₁, lt_min hb₁ hb₂, fun y ⟨h1, h2⟩ ↦
          ⟨hs₁ ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩,
            ht₂ (lt_of_lt_of_le h2 (min_le_right _ _))⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨max a₁ a₂, min b₁ b₂, max_lt ha₁ ha₂, lt_min hb₁ hb₂,
          fun y ⟨h1, h2⟩ ↦
            ⟨hs₁ ⟨lt_of_le_of_lt (le_max_left _ _) h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩,
              ht₂ ⟨lt_of_le_of_lt (le_max_right _ _) h1, lt_of_lt_of_le h2 (min_le_right _ _)⟩⟩⟩))
  | sUnion S _ ih =>
    intro hxS
    rcases mem_sUnion.1 hxS with ⟨T, hTS, hxT⟩
    rcases ih T hTS hxT with rfl | ⟨a, ha, hsub⟩ | ⟨b, hb, hsub⟩ | ⟨a, b, ha, hb, hsub⟩
    · exact Or.inl (eq_univ_of_subset (subset_sUnion_of_mem hTS) rfl)
    · exact Or.inr (Or.inl ⟨a, ha, hsub.trans (subset_sUnion_of_mem hTS)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b, hb, hsub.trans (subset_sUnion_of_mem hTS)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, ha, hb, hsub.trans (subset_sUnion_of_mem hTS)⟩))

/-! ### Cardinality bridges (pure set-theoretic) -/

section CardinalityOnly

variable {X : Type u}

/-- A set of cardinality strictly smaller than `𝔠` has cardinality at most `𝔠`. -/
theorem cardinalityLessThanContinuum_le (h : Cardinal.mk X < Cardinal.continuum) :
    Cardinal.mk X ≤ Cardinal.continuum := h.le

/-- A set of cardinality `𝔠` has cardinality at most `𝔠`. -/
theorem cardinalityContinuum_le (h : Cardinal.mk X = Cardinal.continuum) :
    Cardinal.mk X ≤ Cardinal.continuum := h.le

/-- A set of cardinality at most `𝔠` and not strictly smaller than `𝔠` has cardinality `𝔠`. -/
theorem cardinalityContinuum_of_le_of_not_lt (hle : Cardinal.mk X ≤ Cardinal.continuum)
    (hnlt : ¬ Cardinal.mk X < Cardinal.continuum) : Cardinal.mk X = Cardinal.continuum :=
  le_antisymm hle (le_of_not_gt hnlt)

/-- Cardinality at most `𝔠` implies cardinality at most `2 ^ 𝔠`. -/
theorem cardinalityAtMostContinuum_le_two_to_c (h : Cardinal.mk X ≤ Cardinal.continuum) :
    Cardinal.mk X ≤ 2 ^ Cardinal.continuum :=
  h.trans (Cardinal.cantor Cardinal.continuum).le

end CardinalityOnly

/-! ### Weight and cardinality in topological spaces -/

variable {X : Type u} [TopologicalSpace X]

/-- Every second countable `T₀` space has cardinality at most `𝔠`. -/
theorem secondCountable_t0_cardinalityAtMostContinuum [SecondCountableTopology X] [T0Space X] :
    Cardinal.mk X ≤ Cardinal.continuum := by
  let B := countableBasis X
  have hB : IsTopologicalBasis B := isBasis_countableBasis X
  have hBc : B.Countable := countable_countableBasis X
  let φ : X → Set B := fun x ↦ {U : B | x ∈ U.val}
  have hinj : Injective φ := by
    intro x y hxy
    refine Inseparable.eq (inseparable_iff_forall_isOpen.2 fun U hUo ↦ ?_)
    constructor <;> intro hx
    · obtain ⟨V, hVB, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx hUo
      have hyV : y ∈ V := by
        have hmem : (⟨V, hVB⟩ : B) ∈ φ x := hxV
        rw [hxy] at hmem
        exact hmem
      exact hVU hyV
    · obtain ⟨V, hVB, hyV, hVU⟩ := hB.exists_subset_of_mem_open hx hUo
      have hxV : x ∈ V := by
        have hmem : (⟨V, hVB⟩ : B) ∈ φ y := hyV
        rw [← hxy] at hmem
        exact hmem
      exact hVU hxV
  calc
    Cardinal.mk X ≤ Cardinal.mk (Set B) := Cardinal.mk_le_of_injective hinj
    _ = 2 ^ Cardinal.mk B := Cardinal.mk_set
    _ ≤ 2 ^ Cardinal.aleph0 :=
      Cardinal.power_le_power_left two_ne_zero (Cardinal.le_aleph0_iff_set_countable.2 hBc)
    _ = Cardinal.continuum := Cardinal.two_power_aleph0

/-- Every second countable space has weight at most `𝔠`. -/
theorem secondCountable_weightAtMostContinuum [SecondCountableTopology X] :
    WeightAtMostContinuum X :=
  ⟨⟨countableBasis X, isBasis_countableBasis X,
    (Cardinal.le_aleph0_iff_set_countable.2 (countable_countableBasis X)).trans
      Cardinal.aleph0_lt_continuum.le⟩⟩

/-- Every separable regular space has weight at most `𝔠`: regular open sets are determined by
their intersections with a countable dense subset. -/
theorem separable_regular_weightAtMostContinuum [SeparableSpace X] [RegularSpace X] :
    WeightAtMostContinuum X := ⟨by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  let f : Set D → Set X := fun S ↦ interior (closure (Subtype.val '' S))
  refine ⟨range f, ?_, ?_⟩
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨S, rfl⟩
      exact isOpen_interior
    · intro x U hxU hUo
      obtain ⟨K, hKnhds, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU)
      obtain ⟨V, hVK, hVo, hxV⟩ := mem_nhds_iff.1 hKnhds
      have hclV : closure V ⊆ U := (closure_minimal hVK hKc).trans hKU
      let S : Set D := {d : D | d.val ∈ V}
      have himg : Subtype.val '' S = V ∩ D := by
        ext y
        constructor
        · rintro ⟨d, hd, rfl⟩
          exact ⟨hd, d.property⟩
        · rintro ⟨hyV, hyD⟩
          exact ⟨⟨y, hyD⟩, hyV, rfl⟩
      have hclEq : closure (Subtype.val '' S) = closure V := by
        rw [himg]
        apply Subset.antisymm (closure_mono inter_subset_left)
        refine closure_minimal (fun y hyV ↦ mem_closure_iff.2 fun O hOo hyO ↦ ?_) isClosed_closure
        obtain ⟨d, ⟨hdO, hdV⟩, hdD⟩ :=
          hDd.inter_open_nonempty (O ∩ V) (hOo.inter hVo) ⟨y, hyO, hyV⟩
        exact ⟨d, hdO, hdV, hdD⟩
      refine ⟨f S, ⟨S, rfl⟩, ?_, ?_⟩
      · change x ∈ interior (closure (Subtype.val '' S))
        rw [hclEq]
        exact interior_maximal subset_closure hVo hxV
      · change interior (closure (Subtype.val '' S)) ⊆ U
        rw [hclEq]
        exact interior_subset.trans hclV
  · calc
      Cardinal.mk (range f) ≤ Cardinal.mk (Set D) := Cardinal.mk_range_le
      _ = 2 ^ Cardinal.mk D := Cardinal.mk_set
      _ ≤ 2 ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left two_ne_zero (Cardinal.le_aleph0_iff_set_countable.2 hDc)
      _ = Cardinal.continuum := Cardinal.two_power_aleph0⟩

/-- Every compact Hausdorff space of cardinality at most `𝔠` has weight at most `𝔠`. -/
theorem compact_t2_cardinalityAtMostContinuum_weight [CompactSpace X] [T2Space X]
    (hcard : Cardinal.mk X ≤ Cardinal.continuum) : WeightAtMostContinuum X := ⟨by
  classical
  have hsep : ∀ p : X × X, p.fst ≠ p.snd →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p.fst ∈ U ∧ p.snd ∈ V ∧ Disjoint U V :=
    fun p hne ↦ t2_separation hne
  let Uf : X × X → Set X := fun p ↦
    if h : p.fst ≠ p.snd then Classical.choose (hsep p h) else Set.univ
  let Vf : X × X → Set X := fun p ↦
    if h : p.fst ≠ p.snd then Classical.choose (Classical.choose_spec (hsep p h)) else Set.univ
  have hUf_open : ∀ p, IsOpen (Uf p) := by
    intro p
    dsimp only [Uf]
    split_ifs with h
    · exact (Classical.choose_spec (Classical.choose_spec (hsep p h))).1
    · exact isOpen_univ
  have hVf_open : ∀ p, IsOpen (Vf p) := by
    intro p
    dsimp only [Vf]
    split_ifs with h
    · exact (Classical.choose_spec (Classical.choose_spec (hsep p h))).2.1
    · exact isOpen_univ
  have hUf_mem : ∀ p, p.fst ≠ p.snd → p.fst ∈ Uf p := by
    intro p h
    dsimp only [Uf]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (Classical.choose_spec (Classical.choose_spec (hsep p h))).2.2.1
  have hVf_mem : ∀ p, p.fst ≠ p.snd → p.snd ∈ Vf p := by
    intro p h
    dsimp only [Vf]
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (Classical.choose_spec (Classical.choose_spec (hsep p h))).2.2.2.1
  have hUV_disj : ∀ p, p.fst ≠ p.snd → Disjoint (Uf p) (Vf p) := by
    intro p h
    dsimp only [Uf, Vf]
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
    exact (Classical.choose_spec (Classical.choose_spec (hsep p h))).2.2.2.2
  let basisMap : Finset (X × X) → Set X := fun F ↦ ⋂ p ∈ F, Uf p
  refine ⟨range basisMap, ?_, ?_⟩
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨F, rfl⟩
      exact isOpen_biInter_finset fun p _ ↦ hUf_open p
    · intro x W hxW hWo
      have hK : IsCompact Wᶜ := hWo.isClosed_compl.isCompact
      have hcov : Wᶜ ⊆ ⋃ y : ↥(Wᶜ : Set X), Vf (x, y.val) := by
        intro y hy
        have hxy : x ≠ y := fun h ↦ hy (h ▸ hxW)
        exact mem_iUnion.2 ⟨⟨y, hy⟩, hVf_mem (x, y) hxy⟩
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : ↥(Wᶜ : Set X) ↦ Vf (x, y.val))
        (fun y ↦ hVf_open (x, y.val)) hcov
      let F : Finset (X × X) := t.image fun y ↦ (x, y.val)
      refine ⟨basisMap F, ⟨F, rfl⟩, ?_, ?_⟩
      · simp only [basisMap, mem_iInter]
        intro p hp
        rcases Finset.mem_image.1 hp with ⟨y, _, rfl⟩
        exact hUf_mem (x, y.val) (fun h ↦ y.property (by change x = y.val at h; exact h ▸ hxW))
      · intro z hz
        by_contra hzW
        have hzV : z ∈ ⋃ y ∈ t, Vf (x, y.val) := ht hzW
        simp only [mem_iUnion] at hzV
        rcases hzV with ⟨y, hyt, hzy⟩
        have hzu : z ∈ Uf (x, y.val) := by
          simp only [basisMap, mem_iInter] at hz
          exact hz (x, y.val) (Finset.mem_image.2 ⟨y, hyt, rfl⟩)
        exact (disjoint_left.1 (hUV_disj (x, y.val)
          (fun h ↦ y.property (by change x = y.val at h; exact h ▸ hxW)))) hzu hzy
  · have hXX : Cardinal.mk (X × X) ≤ Cardinal.continuum := by
      rw [Cardinal.mk_prod, Cardinal.lift_id]
      calc
        Cardinal.mk X * Cardinal.mk X ≤ Cardinal.continuum * Cardinal.continuum :=
          mul_le_mul' hcard hcard
        _ = Cardinal.continuum := Cardinal.mul_eq_self Cardinal.aleph0_lt_continuum.le
    have hfinset : Cardinal.mk (Finset (X × X)) ≤ Cardinal.continuum := by
      by_cases hinf : Infinite (X × X)
      · rw [Cardinal.mk_finset_of_infinite]
        exact hXX
      · have : Finite (X × X) := not_infinite_iff_finite.1 hinf
        have : Countable (Finset (X × X)) := inferInstance
        exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_continuum.le
    exact Cardinal.mk_range_le.trans hfinset⟩

/-- Every `T₀` space of weight at most `𝔠` has cardinality at most `2 ^ 𝔠`. -/
theorem weightAtMostContinuum_t0_cardinalityAtMostTwoToContinuum [T0Space X]
    [hw : WeightAtMostContinuum X] : Cardinal.mk X ≤ 2 ^ Cardinal.continuum := by
  obtain ⟨B, hB, hcard⟩ := hw.out
  let φ : X → Set B := fun x ↦ {U : B | x ∈ U.val}
  have hinj : Injective φ := by
    intro x y hxy
    refine Inseparable.eq (inseparable_iff_forall_isOpen.2 fun U hUo ↦ ?_)
    constructor <;> intro hx
    · obtain ⟨V, hVB, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx hUo
      have hyV : y ∈ V := by
        have hmem : (⟨V, hVB⟩ : B) ∈ φ x := hxV
        rw [hxy] at hmem
        exact hmem
      exact hVU hyV
    · obtain ⟨V, hVB, hyV, hVU⟩ := hB.exists_subset_of_mem_open hx hUo
      have hxV : x ∈ V := by
        have hmem : (⟨V, hVB⟩ : B) ∈ φ y := hyV
        rw [← hxy] at hmem
        exact hmem
      exact hVU hxV
  calc
    Cardinal.mk X ≤ Cardinal.mk (Set B) := Cardinal.mk_le_of_injective hinj
    _ = 2 ^ Cardinal.mk B := Cardinal.mk_set
    _ ≤ 2 ^ Cardinal.continuum := Cardinal.power_le_power_left two_ne_zero hcard

/-! ### Hereditary separability and hereditary paracompactness -/

/-- Every hereditarily separable space is separable. -/
theorem hereditarilySeparable_separable [h : HereditarilySeparableSpace X] : SeparableSpace X :=
  have := h.out Set.univ
  (Homeomorph.separableSpace_iff (Homeomorph.Set.univ X)).1 inferInstance

/-- Every second countable space is hereditarily separable. -/
theorem secondCountable_hereditarilySeparable [SecondCountableTopology X] :
    HereditarilySeparableSpace X := ⟨fun _ ↦ inferInstance⟩

/-- Every countable space is hereditarily separable. -/
theorem countable_hereditarilySeparable [Countable X] : HereditarilySeparableSpace X :=
  ⟨fun _ ↦ inferInstance⟩

/-- Every hereditarily separable space has countable tightness. -/
theorem hereditarilySeparable_countablyTight [h : HereditarilySeparableSpace X] :
    CountablyTightSpace X := ⟨fun A x hx ↦ by
  have := h.out A
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense A
  refine ⟨Subtype.val '' D, Subtype.coe_image_subset A D, hDc.image _, ?_⟩
  have hsub : A ⊆ closure (Subtype.val '' D) := by
    intro a ha
    have hmem : (⟨a, ha⟩ : A) ∈ closure D := by rw [hDd.closure_eq]; exact mem_univ _
    exact image_closure_subset_closure_image continuous_subtype_val (mem_image_of_mem _ hmem)
  exact closure_minimal hsub isClosed_closure hx⟩

/-- Helper for `linearlyOrderable_separable_hereditarilySeparable`: if `S ∩ U` is infinite inside
an order-convex set `U`, then `U` meets `S ∩ Ioo d₁ d₂` for some `d₁, d₂ ∈ D`. -/
private theorem exists_dense_interval_in_infinite_convex {α : Type u} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {D S U : Set α} (hDd : Dense D)
    (hconv : ∀ x ∈ U, ∀ y ∈ U, Ioo x y ⊆ U) (hinf : (S ∩ U).Infinite) :
    ∃ d₁ ∈ D, ∃ d₂ ∈ D, (S ∩ Ioo d₁ d₂).Nonempty ∧ Ioo d₁ d₂ ⊆ U := by
  classical
  have hfin : ∀ F : Finset α, ((S ∩ U) \ (F : Set α)).Nonempty :=
    fun F ↦ (hinf.sdiff F.finite_toSet).nonempty
  obtain ⟨u₁, hu₁⟩ := hfin ∅
  obtain ⟨u₂, hu₂⟩ := hfin {u₁}
  obtain ⟨u₃, hu₃⟩ := hfin {u₁, u₂}
  obtain ⟨u₄, hu₄⟩ := hfin {u₁, u₂, u₃}
  obtain ⟨u₅, hu₅⟩ := hfin {u₁, u₂, u₃, u₄}
  let F : Finset α := {u₁, u₂, u₃, u₄, u₅}
  have h12 : u₁ ≠ u₂ := fun h ↦ hu₂.2 (by simp [h])
  have h13 : u₁ ≠ u₃ := fun h ↦ hu₃.2 (by simp [h])
  have h14 : u₁ ≠ u₄ := fun h ↦ hu₄.2 (by simp [h])
  have h15 : u₁ ≠ u₅ := fun h ↦ hu₅.2 (by simp [h])
  have h23 : u₂ ≠ u₃ := fun h ↦ hu₃.2 (by simp [h])
  have h24 : u₂ ≠ u₄ := fun h ↦ hu₄.2 (by simp [h])
  have h25 : u₂ ≠ u₅ := fun h ↦ hu₅.2 (by simp [h])
  have h34 : u₃ ≠ u₄ := fun h ↦ hu₄.2 (by simp [h])
  have h35 : u₃ ≠ u₅ := fun h ↦ hu₅.2 (by simp [h])
  have h45 : u₄ ≠ u₅ := fun h ↦ hu₅.2 (by simp [h])
  have hcard : F.card = 5 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15]),
      Finset.card_insert_of_notMem (by simp [h23, h24, h25]),
      Finset.card_insert_of_notMem (by simp [h34, h35]),
      Finset.card_insert_of_notMem (by simp [h45]),
      Finset.card_singleton]
  have hFsub : (F : Set α) ⊆ S ∩ U := by
    intro x hx
    simp only [F, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hu₁.1
    · exact hu₂.1
    · exact hu₃.1
    · exact hu₄.1
    · exact hu₅.1
  let emb := F.orderEmbOfFin hcard
  have h02 : emb 0 < emb 1 ∧ emb 1 < emb 2 ∧ emb 2 < emb 3 ∧ emb 3 < emb 4 :=
    ⟨emb.strictMono (by decide), emb.strictMono (by decide),
      emb.strictMono (by decide), emb.strictMono (by decide)⟩
  obtain ⟨d₁, hd₁I, hd₁D⟩ :=
    hDd.inter_open_nonempty (Ioo (emb 0) (emb 2)) isOpen_Ioo ⟨emb 1, h02.1, h02.2.1⟩
  obtain ⟨d₂, hd₂I, hd₂D⟩ :=
    hDd.inter_open_nonempty (Ioo (emb 2) (emb 4)) isOpen_Ioo ⟨emb 3, h02.2.2.1, h02.2.2.2⟩
  have h0U := (hFsub (F.orderEmbOfFin_mem hcard 0)).2
  have h4U := (hFsub (F.orderEmbOfFin_mem hcard 4)).2
  exact ⟨d₁, hd₁D, d₂, hd₂D, ⟨emb 2, (hFsub (F.orderEmbOfFin_mem hcard 2)).1, hd₁I.2, hd₂I.1⟩,
    fun z hz ↦ hconv _ h0U _ h4U ⟨lt_trans hd₁I.1 hz.1, lt_trans hz.2 hd₂I.2⟩⟩

/-- Every separable linearly orderable space is hereditarily separable. -/
theorem linearlyOrderable_separable_hereditarilySeparable
    (ho : ∃ o : LinearOrder X, letI := o; OrderTopology X) [SeparableSpace X] :
    HereditarilySeparableSpace X := ⟨by
  classical
  rcases ho with ⟨o, ho⟩
  let := o
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  intro S
  let hpick : D × D → Set X := fun p ↦
    if h : (S ∩ Ioo p.fst.val p.snd.val).Nonempty then {Classical.choose h} else ∅
  let hmax : D → Set X := fun d ↦
    if h : ∃ m ∈ S ∩ Iio d.val, ∀ y ∈ S ∩ Iio d.val, y ≤ m then {Classical.choose h} else ∅
  let hmin : D → Set X := fun d ↦
    if h : ∃ m ∈ S ∩ Ioi d.val, ∀ y ∈ S ∩ Ioi d.val, m ≤ y then {Classical.choose h} else ∅
  let E_top : Set X := if h : ∃ m ∈ S, ∀ y ∈ S, y ≤ m then {Classical.choose h} else ∅
  let E_bot : Set X := if h : ∃ m ∈ S, ∀ y ∈ S, m ≤ y then {Classical.choose h} else ∅
  let E : Set X :=
    (S ∩ D) ∪ (⋃ p : D × D, hpick p) ∪ (⋃ d : D, hmax d) ∪ (⋃ d : D, hmin d) ∪ E_top ∪ E_bot
  have hES : E ⊆ S := by
    intro x hx
    rcases hx with (((((⟨hxS, _⟩ | hx) | hx) | hx) | hx) | hx)
    · exact hxS
    · rcases mem_iUnion.1 hx with ⟨p, hp⟩
      dsimp only [hpick] at hp; split_ifs at hp with h
      · rw [mem_singleton_iff.1 hp]; exact (Classical.choose_spec h).1
      · exact False.elim hp
    · rcases mem_iUnion.1 hx with ⟨d, hd⟩
      dsimp only [hmax] at hd; split_ifs at hd with h
      · rw [mem_singleton_iff.1 hd]; exact (Classical.choose_spec h).1.1
      · exact False.elim hd
    · rcases mem_iUnion.1 hx with ⟨d, hd⟩
      dsimp only [hmin] at hd; split_ifs at hd with h
      · rw [mem_singleton_iff.1 hd]; exact (Classical.choose_spec h).1.1
      · exact False.elim hd
    · dsimp only [E_top] at hx; split_ifs at hx with h
      · rw [mem_singleton_iff.1 hx]; exact (Classical.choose_spec h).1
      · exact False.elim hx
    · dsimp only [E_bot] at hx; split_ifs at hx with h
      · rw [mem_singleton_iff.1 hx]; exact (Classical.choose_spec h).1
      · exact False.elim hx
  have hEc : E.Countable := by
    have : Countable D := hDc.to_subtype
    exact (((((hDc.mono inter_subset_right).union
      (Set.countable_iUnion fun p ↦ by dsimp only [hpick]; split_ifs <;> simp)).union
      (Set.countable_iUnion fun d ↦ by dsimp only [hmax]; split_ifs <;> simp)).union
      (Set.countable_iUnion fun d ↦ by dsimp only [hmin]; split_ifs <;> simp)).union
      (by dsimp only [E_top]; split_ifs <;> simp)).union
      (by dsimp only [E_bot]; split_ifs <;> simp)
  have hhit_inf : ∀ {U : Set X}, (∀ x ∈ U, ∀ y ∈ U, Ioo x y ⊆ U) → (S ∩ U).Infinite →
      (E ∩ U).Nonempty := by
    intro U hconv hinf
    obtain ⟨d₁, hd₁D, d₂, hd₂D, hne_mid, hsubU⟩ :=
      exists_dense_interval_in_infinite_convex hDd hconv hinf
    let p : D × D := (⟨d₁, hd₁D⟩, ⟨d₂, hd₂D⟩)
    let c := Classical.choose hne_mid
    have hc : c ∈ S ∩ Ioo d₁ d₂ := Classical.choose_spec hne_mid
    have hcE : c ∈ E := by
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨p, ?_⟩)))))
      dsimp only [hpick, p]
      rw [dite_eq_left_of_eq_true (eq_true hne_mid)]
      rfl
    exact ⟨c, hcE, hsubU hc.2⟩
  let Esub : Set S := Subtype.val ⁻¹' E
  refine ⟨⟨Esub, hEc.preimage Subtype.val_injective, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hUo ⟨⟨s, hsS⟩, hsU⟩
  rw [isOpen_induced_iff] at hUo
  rcases hUo with ⟨V, hVo, rfl⟩
  change s ∈ V at hsU
  suffices h : (E ∩ V).Nonempty by
    rcases h with ⟨e, heE, heV⟩
    exact ⟨⟨e, hES heE⟩, heV, heE⟩
  rcases orderTopology_nhds_cases (hVo.mem_nhds hsU) with
      huniv | ⟨a, has, haV⟩ | ⟨b, hsb, hbV⟩ | ⟨a, b, has, hsb, habV⟩
  · by_cases hinf : (S ∩ Set.univ).Infinite
    · exact hhit_inf (fun _ _ _ _ _ _ ↦ trivial) hinf |>.imp fun e ⟨heE, _⟩ ↦ ⟨heE, huniv e⟩
    · rw [Set.not_infinite] at hinf
      let F := hinf.toFinset
      have hFne : F.Nonempty := (Set.Finite.toFinset_nonempty hinf).2 ⟨s, hsS, trivial⟩
      let m := F.max' hFne
      have hm : m ∈ S := ((Set.Finite.mem_toFinset hinf).1 (Finset.max'_mem F hFne)).1
      have hmax_ex : ∃ m' ∈ S, ∀ y ∈ S, y ≤ m' :=
        ⟨m, hm, fun y hyS ↦ Finset.le_max' F y ((Set.Finite.mem_toFinset hinf).2 ⟨hyS, trivial⟩)⟩
      let m' := Classical.choose hmax_ex
      have hm'E : m' ∈ E := by
        refine Or.inl (Or.inr ?_)
        dsimp only [E_top]
        rw [dite_eq_left_of_eq_true (eq_true hmax_ex)]
        rfl
      exact ⟨m', hm'E, huniv m'⟩
  · by_cases hinf : (S ∩ Ioi a).Infinite
    · obtain ⟨e, heE, heI⟩ := hhit_inf (fun x hx _ _ z ⟨hxz, _⟩ ↦ lt_trans hx hxz) hinf
      exact ⟨e, heE, haV heI⟩
    · rw [Set.not_infinite] at hinf
      let F := hinf.toFinset
      have hFne : F.Nonempty := (Set.Finite.toFinset_nonempty hinf).2 ⟨s, hsS, has⟩
      let m := F.max' hFne
      have hm : m ∈ S ∩ Ioi a := (Set.Finite.mem_toFinset hinf).1 (Finset.max'_mem F hFne)
      have hmax_ex : ∃ m' ∈ S, ∀ y ∈ S, y ≤ m' := by
        refine ⟨m, hm.1, fun y hyS ↦ ?_⟩
        rcases le_or_gt y a with hya | hay
        · exact le_trans hya hm.2.le
        · exact Finset.le_max' F y ((Set.Finite.mem_toFinset hinf).2 ⟨hyS, hay⟩)
      let m' := Classical.choose hmax_ex
      have hm' : m' ∈ S ∧ ∀ y ∈ S, y ≤ m' := Classical.choose_spec hmax_ex
      have hm'E : m' ∈ E := by
        refine Or.inl (Or.inr ?_)
        dsimp only [E_top]
        rw [dite_eq_left_of_eq_true (eq_true hmax_ex)]
        rfl
      exact ⟨m', hm'E, haV (lt_of_lt_of_le has (hm'.2 s hsS))⟩
  · by_cases hinf : (S ∩ Iio b).Infinite
    · obtain ⟨e, heE, heI⟩ := hhit_inf (fun _ _ y hy z ⟨_, hzy⟩ ↦ lt_trans hzy hy) hinf
      exact ⟨e, heE, hbV heI⟩
    · rw [Set.not_infinite] at hinf
      let F := hinf.toFinset
      have hFne : F.Nonempty := (Set.Finite.toFinset_nonempty hinf).2 ⟨s, hsS, hsb⟩
      let m := F.min' hFne
      have hm : m ∈ S ∩ Iio b := (Set.Finite.mem_toFinset hinf).1 (Finset.min'_mem F hFne)
      have hmin_ex : ∃ m' ∈ S, ∀ y ∈ S, m' ≤ y := by
        refine ⟨m, hm.1, fun y hyS ↦ ?_⟩
        rcases le_or_gt b y with hby | hyb
        · exact le_trans hm.2.le hby
        · exact Finset.min'_le F y ((Set.Finite.mem_toFinset hinf).2 ⟨hyS, hyb⟩)
      let m' := Classical.choose hmin_ex
      have hm' : m' ∈ S ∧ ∀ y ∈ S, m' ≤ y := Classical.choose_spec hmin_ex
      have hm'E : m' ∈ E := by
        refine Or.inr ?_
        dsimp only [E_bot]
        rw [dite_eq_left_of_eq_true (eq_true hmin_ex)]
        rfl
      exact ⟨m', hm'E, hbV (lt_of_le_of_lt (hm'.2 s hsS) hsb)⟩
  · by_cases hinf : (S ∩ Ioo a b).Infinite
    · obtain ⟨e, heE, heI⟩ := hhit_inf (U := Ioo a b)
        (fun x hx y hy z ⟨hxz, hzy⟩ ↦ ⟨lt_trans hx.1 hxz, lt_trans hzy hy.2⟩) hinf
      exact ⟨e, heE, habV heI⟩
    · rw [Set.not_infinite] at hinf
      by_cases hR : (Ioo s b).Nonempty
      · obtain ⟨d, hdI, hdD⟩ := hDd.inter_open_nonempty (Ioo s b) isOpen_Ioo hR
        have hfinT : (S ∩ Ico s d).Finite := hinf.subset fun y ⟨hyS, hsy, hyd⟩ ↦
          ⟨hyS, lt_of_lt_of_le has hsy, lt_trans hyd hdI.2⟩
        have hneT : (S ∩ Ico s d).Nonempty := ⟨s, hsS, le_rfl, hdI.1⟩
        let F := hfinT.toFinset
        have hFne : F.Nonempty := (Set.Finite.toFinset_nonempty hfinT).2 hneT
        let m := F.max' hFne
        have hmT : m ∈ S ∩ Ico s d := (Set.Finite.mem_toFinset hfinT).1 (Finset.max'_mem F hFne)
        have hmax_ex : ∃ m' ∈ S ∩ Iio d, ∀ y ∈ S ∩ Iio d, y ≤ m' := by
          refine ⟨m, ⟨hmT.1, hmT.2.2⟩, fun y ⟨hyS, hyd⟩ ↦ ?_⟩
          rcases le_or_gt y s with hys | hsy
          · exact le_trans hys hmT.2.1
          · exact Finset.le_max' F y ((Set.Finite.mem_toFinset hfinT).2 ⟨hyS, hsy.le, hyd⟩)
        let m' := Classical.choose hmax_ex
        have hm' : m' ∈ S ∩ Iio d ∧ ∀ y ∈ S ∩ Iio d, y ≤ m' := Classical.choose_spec hmax_ex
        have hm'E : m' ∈ E := by
          refine Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨⟨d, hdD⟩, ?_⟩))))
          dsimp only [hmax]
          rw [dite_eq_left_of_eq_true (eq_true hmax_ex)]
          rfl
        exact ⟨m', hm'E, habV ⟨lt_of_lt_of_le has (hm'.2 s ⟨hsS, hdI.1⟩), lt_trans hm'.1.2 hdI.2⟩⟩
      · by_cases hL : (Ioo a s).Nonempty
        · obtain ⟨d, hdI, hdD⟩ := hDd.inter_open_nonempty (Ioo a s) isOpen_Ioo hL
          have hfinT : (S ∩ Ioc d s).Finite := hinf.subset fun y ⟨hyS, hdy, hys⟩ ↦
            ⟨hyS, lt_trans hdI.1 hdy, lt_of_le_of_lt hys hsb⟩
          have hneT : (S ∩ Ioc d s).Nonempty := ⟨s, hsS, hdI.2, le_rfl⟩
          let F := hfinT.toFinset
          have hFne : F.Nonempty := (Set.Finite.toFinset_nonempty hfinT).2 hneT
          let m := F.min' hFne
          have hmT : m ∈ S ∩ Ioc d s := (Set.Finite.mem_toFinset hfinT).1 (Finset.min'_mem F hFne)
          have hmin_ex : ∃ m' ∈ S ∩ Ioi d, ∀ y ∈ S ∩ Ioi d, m' ≤ y := by
            refine ⟨m, ⟨hmT.1, hmT.2.1⟩, fun y ⟨hyS, hdy⟩ ↦ ?_⟩
            rcases le_or_gt s y with hsy | hys
            · exact le_trans hmT.2.2 hsy
            · exact Finset.min'_le F y ((Set.Finite.mem_toFinset hfinT).2 ⟨hyS, hdy, hys.le⟩)
          let m' := Classical.choose hmin_ex
          have hm' : m' ∈ S ∩ Ioi d ∧ ∀ y ∈ S ∩ Ioi d, m' ≤ y := Classical.choose_spec hmin_ex
          have hm'E : m' ∈ E := by
            refine Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨⟨d, hdD⟩, ?_⟩)))
            dsimp only [hmin]
            rw [dite_eq_left_of_eq_true (eq_true hmin_ex)]
            rfl
          exact ⟨m', hm'E, habV ⟨lt_trans hdI.1 hm'.1.2, lt_of_le_of_lt (hm'.2 s ⟨hsS, hdI.2⟩) hsb⟩⟩
        · have hsing : Ioo a b = {s} := by
            ext y
            constructor
            · rintro ⟨hay, hyb⟩
              rcases lt_trichotomy y s with hlt | rfl | hgt
              · exact False.elim (hL ⟨y, hay, hlt⟩)
              · rfl
              · exact False.elim (hR ⟨y, hgt, hyb⟩)
            · rintro rfl; exact ⟨has, hsb⟩
          have hsD : s ∈ D := by
            obtain ⟨d, hdI, hdD⟩ := hDd.inter_open_nonempty (Ioo a b) isOpen_Ioo ⟨s, has, hsb⟩
            rw [hsing, mem_singleton_iff] at hdI
            exact hdI ▸ hdD
          exact ⟨s, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hsS, hsD⟩)))), habV ⟨has, hsb⟩⟩⟩

private structure WOChain {α : Type u} [LinearOrder α] (B : Set α) where
  carrier : Set α
  subset : carrier ⊆ B
  wf : WellFoundedLT carrier

/-- Every nonempty subset of a linear order contains a cofinal well-ordered subset. -/
private theorem exists_cofinal_wellFounded {α : Type u} [LinearOrder α] (B : Set α)
    (hBne : B.Nonempty) :
    ∃ (S : Set α), S ⊆ B ∧ S.Nonempty ∧ WellFoundedLT S ∧ ∀ b ∈ B, ∃ s ∈ S, b ≤ s := by
  classical
  let R : WOChain B → WOChain B → Prop := fun S T ↦
    S.carrier ⊆ T.carrier ∧ ∀ s ∈ S.carrier, ∀ t ∈ T.carrier, t ∉ S.carrier → s < t
  let : Preorder (WOChain B) :=
    { le := R
      lt := fun S T ↦ R S T ∧ ¬ R T S
      le_refl := fun _ ↦ ⟨Subset.rfl, fun _ _ _ ht hnot ↦ False.elim (hnot ht)⟩
      le_trans := fun S T U hST hTU ↦
        ⟨hST.1.trans hTU.1, fun s hs u hu hunot ↦ by
          by_cases huT : u ∈ T.carrier
          · exact hST.2 s hs u huT hunot
          · exact hTU.2 s (hST.1 hs) u hu huT⟩
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
  have hchain : ∀ c : Set (WOChain B), IsChain (· ≤ ·) c → BddAbove c := by
    intro c hc
    let U : Set α := ⋃ S ∈ c, S.carrier
    have hUB : U ⊆ B := iUnion₂_subset fun S _ ↦ S.subset
    have hUwf : WellFoundedLT U := by
      refine ⟨fun u ↦ ?_⟩
      rcases mem_iUnion₂.1 u.property with ⟨S, hSc, huS⟩
      have hSwf : WellFounded ((· < ·) : S.carrier → S.carrier → Prop) := S.wf
      have hacc : Acc (· < ·) (⟨u.val, huS⟩ : S.carrier) := hSwf.apply ⟨u.val, huS⟩
      have hlift : ∀ s : S.carrier, Acc (· < ·) s →
          Acc (· < ·) (⟨s.val, mem_iUnion₂.2 ⟨S, hSc, s.property⟩⟩ : U) := by
        intro s hs
        induction hs with
        | intro s _ ih =>
          refine Acc.intro _ fun v hv ↦ ?_
          have hvS : v.val ∈ S.carrier := by
            rcases mem_iUnion₂.1 v.property with ⟨T, hTc, hvT⟩
            by_contra hvnot
            rcases hc.total hSc hTc with hST | hTS
            · exact not_lt_of_gt hv (hST.2 s.val s.property v.val hvT hvnot)
            · exact hvnot (hTS.1 hvT)
          exact ih ⟨v.val, hvS⟩ hv
      exact hlift ⟨u.val, huS⟩ hacc
    refine ⟨⟨U, hUB, hUwf⟩, fun S hSc ↦ ⟨subset_biUnion_of_mem hSc, fun s hs t ht htnot ↦ ?_⟩⟩
    rcases mem_iUnion₂.1 ht with ⟨T, hTc, htT⟩
    rcases hc.total hSc hTc with hST | hTS
    · exact hST.2 s hs t htT htnot
    · exact False.elim (htnot (hTS.1 htT))
  obtain ⟨M, hMmax⟩ := zorn_le hchain
  have hMcof : ∀ b ∈ B, ∃ s ∈ M.carrier, b ≤ s := by
    intro b hbB
    by_contra hno
    push Not at hno
    let M' : Set α := insert b M.carrier
    have hM'B : M' ⊆ B := insert_subset hbB M.subset
    have hMwf : WellFounded ((· < ·) : M.carrier → M.carrier → Prop) := M.wf
    have hM'wf : WellFoundedLT M' := by
      refine ⟨fun u ↦ ?_⟩
      have hlift : ∀ s : M.carrier, Acc (· < ·) s →
          Acc (· < ·) (⟨s.val, Or.inr s.property⟩ : M') := by
        intro s hs
        induction hs with
        | intro s _ ih =>
          refine Acc.intro _ fun v hv ↦ ?_
          rcases v.property with hvb | hvM
          · exact False.elim (not_lt_of_gt (show v.val < s.val from hv)
              (hvb ▸ hno s.val s.property))
          · exact ih ⟨v.val, hvM⟩ hv
      rcases u.property with hub | huM
      · refine Acc.intro _ fun v hv ↦ ?_
        rcases v.property with hvb | hvM
        · exact False.elim (lt_irrefl b (by
            have hlt : v.val < u.val := hv
            rw [hvb, hub] at hlt
            exact hlt))
        · exact hlift ⟨v.val, hvM⟩ (hMwf.apply ⟨v.val, hvM⟩)
      · exact hlift ⟨u.val, huM⟩ (hMwf.apply ⟨u.val, huM⟩)
    have hle : M ≤ ⟨M', hM'B, hM'wf⟩ := by
      refine ⟨subset_insert b M.carrier, fun s hs t ht htnot ↦ ?_⟩
      rcases ht with rfl | htM
      · exact hno s hs
      · exact False.elim (htnot htM)
    have hback : ⟨M', hM'B, hM'wf⟩ ≤ M := hMmax hle
    have hbM : b ∈ M.carrier := hback.1 (mem_insert b M.carrier)
    exact lt_irrefl b (hno b hbM)
  obtain ⟨b₀, hb₀⟩ := hBne
  obtain ⟨s₀, hs₀, _⟩ := hMcof b₀ hb₀
  exact ⟨M.carrier, M.subset, ⟨s₀, hs₀⟩, M.wf, hMcof⟩

/-- Every linearly orderable space is radial: a closure point outside `A` is approached either
from below by a cofinal well-ordered subset of `A ∩ Iio x` or from above by a coinitial
reverse-well-ordered subset of `A ∩ Ioi x`. -/
theorem linearlyOrderable_radial (ho : ∃ o : LinearOrder X, letI := o; OrderTopology X) :
    RadialSpace X := ⟨by
  classical
  rcases ho with ⟨o, ho⟩
  let := o
  intro A x hx
  by_cases hxA : x ∈ A
  · exact exists_wellOrdered_subset_of_net (I := Unit) (f := fun _ ↦ x)
      (fun _ ↦ hxA) tendsto_const_nhds
  · have hsplit : x ∈ closure (A ∩ Iio x) ∨ x ∈ closure (A ∩ Ioi x) := by
      have hsub : A ⊆ (A ∩ Iio x) ∪ (A ∩ Ioi x) := by
        intro a ha
        rcases lt_trichotomy a x with hlt | rfl | hgt
        · exact Or.inl ⟨ha, hlt⟩
        · exact False.elim (hxA ha)
        · exact Or.inr ⟨ha, hgt⟩
      change x ∈ closure (A ∩ Iio x) ∪ closure (A ∩ Ioi x)
      rw [← closure_union]
      exact closure_mono hsub hx
    rcases hsplit with hL | hR
    · have hne : (A ∩ Iio x).Nonempty := by
        by_contra h
        have hempty : A ∩ Iio x = ∅ := not_nonempty_iff_eq_empty.1 h
        rw [hempty, closure_empty] at hL
        exact hL
      obtain ⟨S, hSA, hSne, hSwf, hScof⟩ := exists_cofinal_wellFounded (A ∩ Iio x) hne
      have : Nonempty S := hSne.to_subtype
      refine ⟨S, inferInstance, inferInstance, hSwf, hSA.trans inter_subset_left, ?_⟩
      rw [tendsto_nhds]
      intro V hVo hxV
      rcases orderTopology_nhds_cases (hVo.mem_nhds hxV) with
          huniv | ⟨a, hax, haV⟩ | ⟨b, hxb, hbV⟩ | ⟨a, b, hax, hxb, habV⟩
      · exact mem_atTop_sets.2 ⟨Classical.arbitrary S, fun s _ ↦ huniv s.val⟩
      · obtain ⟨y, hyI, hyA⟩ := mem_closure_iff.1 hL (Ioi a) isOpen_Ioi hax
        obtain ⟨s₀, hs₀S, hys₀⟩ := hScof y hyA
        exact mem_atTop_sets.2 ⟨⟨s₀, hs₀S⟩, fun s hs ↦ haV (lt_of_lt_of_le hyI (le_trans hys₀ hs))⟩
      · exact mem_atTop_sets.2 ⟨Classical.arbitrary S, fun s _ ↦
          hbV (lt_trans (hSA s.property).2 hxb)⟩
      · obtain ⟨y, hyI, hyA⟩ := mem_closure_iff.1 hL (Ioi a) isOpen_Ioi hax
        obtain ⟨s₀, hs₀S, hys₀⟩ := hScof y hyA
        exact mem_atTop_sets.2 ⟨⟨s₀, hs₀S⟩, fun s hs ↦
          habV ⟨lt_of_lt_of_le hyI (le_trans hys₀ hs), lt_trans (hSA s.property).2 hxb⟩⟩
    · have hne : (A ∩ Ioi x).Nonempty := by
        by_contra h
        have hempty : A ∩ Ioi x = ∅ := not_nonempty_iff_eq_empty.1 h
        rw [hempty, closure_empty] at hR
        exact hR
      let Bd : Set Xᵒᵈ := OrderDual.toDual '' (A ∩ Ioi x)
      have hBne : Bd.Nonempty := hne.image _
      obtain ⟨Sd, hSdB, hSdne, hSdwf, hSdcof⟩ := exists_cofinal_wellFounded Bd hBne
      have : Nonempty Sd := hSdne.to_subtype
      refine exists_wellOrdered_subset_of_net (I := Sd) (f := fun s ↦ OrderDual.ofDual s.val)
        (fun s ↦ by
          rcases hSdB s.property with ⟨a, ha, hEq⟩
          rw [← hEq]; exact ha.1) ?_
      rw [tendsto_nhds]
      intro V hVo hxV
      rcases orderTopology_nhds_cases (hVo.mem_nhds hxV) with
          huniv | ⟨a, hax, haV⟩ | ⟨b, hxb, hbV⟩ | ⟨a, b, hax, hxb, habV⟩
      · exact mem_atTop_sets.2 ⟨Classical.arbitrary Sd, fun s _ ↦ huniv _⟩
      · exact mem_atTop_sets.2 ⟨Classical.arbitrary Sd, fun s _ ↦ by
          rcases hSdB s.property with ⟨y, hy, hEq⟩
          change OrderDual.ofDual s.val ∈ V
          rw [← hEq]
          exact haV (lt_trans hax hy.2)⟩
      · obtain ⟨y, hyI, hyA⟩ := mem_closure_iff.1 hR (Iio b) isOpen_Iio hxb
        obtain ⟨s₀, hs₀S, hys₀⟩ := hSdcof (OrderDual.toDual y) (mem_image_of_mem _ hyA)
        exact mem_atTop_sets.2 ⟨⟨s₀, hs₀S⟩, fun s hs ↦
          hbV (lt_of_le_of_lt (le_trans hs hys₀) hyI)⟩
      · obtain ⟨y, hyI, hyA⟩ := mem_closure_iff.1 hR (Iio b) isOpen_Iio hxb
        obtain ⟨s₀, hs₀S, hys₀⟩ := hSdcof (OrderDual.toDual y) (mem_image_of_mem _ hyA)
        exact mem_atTop_sets.2 ⟨⟨s₀, hs₀S⟩, fun s hs ↦ by
          rcases hSdB s.property with ⟨z, hz, hEq⟩
          change OrderDual.ofDual s.val ∈ V
          refine habV ⟨?_, lt_of_le_of_lt (le_trans hs hys₀) hyI⟩
          rw [← hEq]
          exact lt_trans hax hz.2⟩⟩

/-- Every hereditarily paracompact space is paracompact. -/
theorem hereditarilyParacompact_paracompact [h : HereditarilyParacompactSpace X] :
    ParacompactSpace X :=
  have := h.out Set.univ
  (Homeomorph.paracompactSpace_iff (Homeomorph.Set.univ X)).1 inferInstance

/-- Every hereditarily paracompact Hausdorff space is completely normal. -/
theorem hereditarilyParacompact_t2_completelyNormal [h : HereditarilyParacompactSpace X]
    [T2Space X] : CompletelyNormalSpace X := by
  refine ⟨fun s t hst hts ↦ ?_⟩
  let W : Set X := (closure s ∩ closure t)ᶜ
  have hWo : IsOpen W := (isClosed_closure.inter isClosed_closure).isOpen_compl
  have hsW : s ⊆ W := by
    intro x hxs ⟨_, hxt⟩
    exact (disjoint_left.1 hts) hxs hxt
  have htW : t ⊆ W := by
    intro x hxt ⟨hxs, _⟩
    exact (disjoint_left.1 hst) hxs hxt
  have : ParacompactSpace W := h.out W
  have : NormalSpace W := inferInstance
  let s' : Set W := Subtype.val ⁻¹' closure s
  let t' : Set W := Subtype.val ⁻¹' closure t
  have hs'c : IsClosed s' := isClosed_closure.preimage continuous_subtype_val
  have ht'c : IsClosed t' := isClosed_closure.preimage continuous_subtype_val
  have hdisj : Disjoint s' t' := by
    rw [disjoint_left]
    intro x hxs hxt
    exact x.property ⟨hxs, hxt⟩
  obtain ⟨U, V, hUo, hVo, hsU, htV, hUV⟩ := normal_separation hs'c ht'c hdisj
  have hopen : IsOpenMap (Subtype.val : W → X) := hWo.isOpenMap_subtype_val
  have hsU' : 𝓝ˢ s ≤ 𝓟 (Subtype.val '' U) := le_principal_iff.2 <|
    (hopen U hUo).mem_nhdsSet.2 fun x hxs ↦ ⟨⟨x, hsW hxs⟩, hsU (subset_closure hxs), rfl⟩
  have htV' : 𝓝ˢ t ≤ 𝓟 (Subtype.val '' V) := le_principal_iff.2 <|
    (hopen V hVo).mem_nhdsSet.2 fun x hxt ↦ ⟨⟨x, htW hxt⟩, htV (subset_closure hxt), rfl⟩
  exact Disjoint.mono hsU' htV' (disjoint_principal_principal.2
    (hUV.image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)))

/-- Every regular hereditarily Lindelöf space is hereditarily paracompact. -/
theorem hereditarilyLindelof_regular_hereditarilyParacompact [HereditarilyLindelofSpace X]
    [RegularSpace X] : HereditarilyParacompactSpace X := ⟨fun S ↦ by
  have : LindelofSpace S := isLindelof_iff_lindelofSpace.1 (HereditarilyLindelofSpace.isLindelof S)
  exact TopologyByExample.paracompactSpace_of_regularSpace_of_lindelofSpace⟩

/-- Every metrizable space is hereditarily paracompact. -/
theorem metrizable_hereditarilyParacompact [MetrizableSpace X] :
    HereditarilyParacompactSpace X := ⟨fun S ↦ by
  let := metrizableSpaceMetric X
  infer_instance⟩

/-! ### Tightness, radiality, convergent sequences, and scattered compacta -/

/-- Every sequential space has countable tightness. -/
theorem sequential_countablyTight [SequentialSpace X] : CountablyTightSpace X := ⟨fun A x hx ↦ by
  let B : Set X := ⋃ C ∈ {C : Set X | C ⊆ A ∧ C.Countable}, closure C
  have hAB : A ⊆ B := by
    intro a ha
    exact mem_iUnion₂.2 ⟨{a}, ⟨singleton_subset_iff.2 ha, countable_singleton a⟩,
      subset_closure (mem_singleton a)⟩
  have hBseq : IsSeqClosed B := by
    intro f y hf hfy
    have hch : ∀ n : ℕ, ∃ C : Set X, C ⊆ A ∧ C.Countable ∧ f n ∈ closure C := fun n ↦ by
      rcases mem_iUnion₂.1 (hf n) with ⟨C, hC, hmem⟩
      exact ⟨C, hC.1, hC.2, hmem⟩
    choose C hCA hCc hCmem using hch
    let U : Set X := ⋃ n : ℕ, C n
    have hUA : U ⊆ A := iUnion_subset hCA
    have hUc : U.Countable := Set.countable_iUnion hCc
    have hfcl : ∀ n : ℕ, f n ∈ closure U := fun n ↦
      closure_mono (subset_iUnion C n) (hCmem n)
    have hyU : y ∈ closure U := isClosed_closure.mem_of_tendsto hfy (Eventually.of_forall hfcl)
    exact mem_iUnion₂.2 ⟨U, ⟨hUA, hUc⟩, hyU⟩
  have hBclosed : IsClosed B := hBseq.isClosed
  have hxB : x ∈ B := closure_minimal hAB hBclosed hx
  rcases mem_iUnion₂.1 hxB with ⟨C, ⟨hCA, hCc⟩, hxC⟩
  exact ⟨C, hCA, hCc, hxC⟩⟩

/-- Every Fréchet–Urysohn space is radial. -/
theorem frechetUrysohn_radial [FrechetUrysohnSpace X] : RadialSpace X :=
  RadialSpace.of_net fun A x hx ↦ by
    obtain ⟨f, hfA, hfx⟩ := FrechetUrysohnSpace.closure_subset_seqClosure A hx
    exact ⟨ℕ, inferInstance, inferInstance, inferInstance, f, hfA, hfx⟩

/-- A countable nonempty linearly ordered type admits a monotone cofinal sequence `ℕ → I`. -/
private theorem exists_cofinal_seq_of_countable {I : Type u} [Nonempty I] [LinearOrder I]
    [Countable I] : ∃ φ : ℕ → I, Monotone φ ∧ ∀ i : I, ∃ n : ℕ, i ≤ φ n := by
  obtain ⟨e, he⟩ := exists_surjective_nat I
  let φ : ℕ → I := Nat.rec (e 0) (fun n prev ↦ max prev (e (n + 1)))
  refine ⟨φ, monotone_nat_of_le_succ fun n ↦ le_max_left _ _, fun i ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he i
  refine ⟨n, ?_⟩
  cases n with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

/-- Every countably tight radial space is Fréchet–Urysohn. -/
theorem radial_countablyTight_frechetUrysohn [hr : RadialSpace X] [ht : CountablyTightSpace X] :
    FrechetUrysohnSpace X := by
  refine ⟨fun A x hx ↦ ?_⟩
  obtain ⟨C, hCA, hCc, hxC⟩ := ht.out A x hx
  obtain ⟨S, hSne, hSlin, _, hSC, htend⟩ := hr.out C x hxC
  have : Countable S := (hCc.mono hSC).to_subtype
  obtain ⟨φ, hφ_mono, hφ_cof⟩ := exists_cofinal_seq_of_countable (I := S)
  refine ⟨fun n ↦ (φ n).val, fun n ↦ hCA (hSC (φ n).property), ?_⟩
  rw [tendsto_nhds]
  intro U hUo hxU
  obtain ⟨s₀, hs₀⟩ := mem_atTop_sets.1 ((tendsto_nhds.1 htend) U hUo hxU)
  obtain ⟨N, hN⟩ := hφ_cof s₀
  exact eventually_atTop.2 ⟨N, fun n hn ↦ hs₀ (φ n) (le_trans hN (hφ_mono hn))⟩

/-- Every radial compact Hausdorff space is sequentially compact. -/
theorem radial_compact_t2_seqCompact [hr : RadialSpace X] [CompactSpace X] [T2Space X] :
    SeqCompactSpace X := by
  classical
  rw [seqCompactSpace_iff]
  intro f _
  by_cases hrep : ∃ x : X, {n : ℕ | f n = x}.Infinite
  · rcases hrep with ⟨x, hx⟩
    let φ : ℕ → ℕ := Nat.nth (fun n ↦ f n = x)
    have hφ : StrictMono φ := Nat.nth_strictMono hx
    refine ⟨x, mem_univ x, φ, hφ, ?_⟩
    have hconst : f ∘ φ = fun _ ↦ x := funext fun k ↦ Nat.nth_mem_of_infinite hx k
    rw [hconst]
    exact tendsto_const_nhds
  · push Not at hrep
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_clusterPt (f := Filter.map f atTop)
      (le_principal_iff.2 univ_mem)
    have hA : x ∈ closure (range f \ {x}) := by
      rw [mem_closure_iff_nhds]
      intro U hU
      have hfreq : ∃ᶠ n in atTop, f n ∈ U :=
        mapClusterPt_iff_frequently.1 hx U hU
      have hfinx : {n : ℕ | f n = x}.Finite := hrep x
      obtain ⟨M, hM⟩ := hfinx.bddAbove
      obtain ⟨n, hn, hfn⟩ := Filter.frequently_atTop.1 hfreq (M + 1)
      have hne : f n ≠ x := fun heq ↦ by have := hM heq; omega
      exact ⟨f n, hfn, ⟨n, rfl⟩, hne⟩
    obtain ⟨S, hSne, hSlin, _, hSA, htend⟩ := hr.out (range f \ {x}) x hA
    have : Countable S := ((countable_range f).mono (hSA.trans sdiff_subset)).to_subtype
    obtain ⟨ψ, hψ_mono, hψ_cof⟩ := exists_cofinal_seq_of_countable (I := S)
    have hψ_tend : Tendsto (fun k ↦ (ψ k).val) atTop (𝓝 x) := by
      rw [tendsto_nhds]
      intro U hUo hxU
      obtain ⟨s₀, hs₀⟩ := mem_atTop_sets.1 ((tendsto_nhds.1 htend) U hUo hxU)
      obtain ⟨N, hN⟩ := hψ_cof s₀
      exact eventually_atTop.2 ⟨N, fun k hk ↦ hs₀ (ψ k) (le_trans hN (hψ_mono hk))⟩
    have hne_x : ∀ k : ℕ, (ψ k).val ≠ x := fun k ↦ (hSA (ψ k).property).2
    have hidx : ∀ k : ℕ, ∃ n : ℕ, f n = (ψ k).val := fun k ↦ (hSA (ψ k).property).1
    have hstep : ∀ (K N : ℕ), ∃ k > K, ∀ n ≤ N, f n ≠ (ψ k).val := by
      intro K N
      let F : Finset X := (Finset.range (N + 1)).image f
      let F' : Set X := (F : Set X) \ {x}
      have hF'c : IsClosed F' := (F.finite_toSet.subset sdiff_subset).isClosed
      have hxF' : x ∈ F'ᶜ := fun h ↦ h.2 rfl
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hψ_tend.eventually (hF'c.isOpen_compl.mem_nhds hxF'))
      refine ⟨max (K + 1) M, lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_left _ _),
        fun n hn heq ↦ ?_⟩
      apply hM (max (K + 1) M) (le_max_right _ _)
      refine ⟨Finset.mem_coe.2 (Finset.mem_image.2
        ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hn), heq⟩), hne_x (max (K + 1) M)⟩
    let pick : ℕ → ℕ × ℕ := Nat.rec (0, Classical.choose (hidx 0)) fun _ prev ↦
      let k := Classical.choose (hstep prev.fst prev.snd)
      (k, Classical.choose (hidx k))
    have hpick_f : ∀ m : ℕ, f (pick m).snd = (ψ (pick m).fst).val := by
      intro m
      cases m with
      | zero => exact Classical.choose_spec (hidx 0)
      | succ m => exact Classical.choose_spec (hidx _)
    have hpick_k : StrictMono (fun m ↦ (pick m).fst) :=
      strictMono_nat_of_lt_succ fun m ↦ (Classical.choose_spec (hstep (pick m).fst (pick m).snd)).1
    have hpick_n : StrictMono (fun m ↦ (pick m).snd) := by
      refine strictMono_nat_of_lt_succ fun m ↦ ?_
      by_contra hle
      have hspec := (Classical.choose_spec (hstep (pick m).fst (pick m).snd)).2
      exact hspec (pick (m + 1)).snd (le_of_not_gt hle) (hpick_f (m + 1))
    refine ⟨x, mem_univ x, fun m ↦ (pick m).snd, hpick_n, ?_⟩
    have hcomp : f ∘ (fun m ↦ (pick m).snd) = fun m ↦ (ψ (pick m).fst).val := funext hpick_f
    rw [hcomp]
    exact hψ_tend.comp hpick_k.tendsto_atTop

/-- Every infinite sequentially compact space has a nontrivial convergent sequence. -/
theorem seqCompact_infinite_hasNontrivialConvergentSequence [SeqCompactSpace X]
    (hinf : ¬ Finite X) : HasNontrivialConvergentSequence X := ⟨by
  have : Infinite X := not_finite_iff_infinite.1 hinf
  let g := Infinite.natEmbedding X
  obtain ⟨x, -, φ, hφ, hx⟩ := SeqCompactSpace.isSeqCompact_univ (x := g) (fun _ ↦ mem_univ _)
  exact ⟨g ∘ φ, x, g.injective.comp hφ.injective, hx⟩⟩

/-- No finite space has a nontrivial convergent sequence. -/
theorem finite_not_hasNontrivialConvergentSequence [Finite X] :
    ¬ HasNontrivialConvergentSequence X := by
  rintro ⟨⟨f, _, hinj, _⟩⟩
  have : Infinite X := Infinite.of_injective f hinj
  exact _root_.not_finite X

/-- Every sequentially discrete space has no nontrivial convergent sequence. -/
theorem sequentiallyDiscrete_not_hasNontrivialConvergentSequence [SequentiallyDiscreteSpace X] :
    ¬ HasNontrivialConvergentSequence X := by
  rintro ⟨⟨f, x, hinj, hfx⟩⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (SequentiallyDiscreteSpace.eventually_eq_of_tendsto f x hfx)
  have heq : f N = f (N + 1) := (hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm
  have := hinj heq
  omega

/-- A `T₁` space with no nontrivial convergent sequence is sequentially discrete. -/
theorem not_hasNontrivialConvergentSequence_t1_sequentiallyDiscrete [T1Space X]
    (h : ¬ HasNontrivialConvergentSequence X) : SequentiallyDiscreteSpace X := by
  classical
  rw [sequentiallyDiscreteSpace_iff]
  intro f x hfx
  by_contra hne
  rw [Filter.not_eventually] at hne
  have hstep : ∀ (N : ℕ) (S : Finset X), (∀ y ∈ S, y ≠ x) →
      ∃ m > N, f m ≠ x ∧ f m ∉ S := by
    intro N S hS
    have hU : (S : Set X)ᶜ ∈ 𝓝 x := S.finite_toSet.isClosed.isOpen_compl.mem_nhds
      (fun hxS ↦ hS x hxS rfl)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hfx.eventually hU)
    obtain ⟨m, hm, hfm⟩ := Filter.frequently_atTop.1 hne (max (N + 1) M)
    exact ⟨m, lt_of_lt_of_le (Nat.lt_succ_self N) (le_trans (le_max_left _ _) hm),
      hfm, hM m (le_trans (le_max_right _ _) hm)⟩
  let State := {p : ℕ × Finset X // (∀ y ∈ p.snd, y ≠ x) ∧ f p.fst ∈ p.snd}
  let init : State :=
    let h0 := hstep 0 ∅ (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
    let m := Classical.choose h0
    let hm := Classical.choose_spec h0
    ⟨(m, {f m}), ⟨fun y hy ↦ (Finset.mem_singleton.1 hy) ▸ hm.2.1, Finset.mem_singleton_self _⟩⟩
  let next : State → State := fun prev ↦
    let hs := hstep prev.val.fst prev.val.snd prev.property.1
    let m := Classical.choose hs
    let hm := Classical.choose_spec hs
    ⟨(m, insert (f m) prev.val.snd), ⟨fun y hy ↦ by
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact hm.2.1
      · exact prev.property.1 y hy', Finset.mem_insert_self _ _⟩⟩
  let build : ℕ → State := Nat.rec init fun _ prev ↦ next prev
  let φ : ℕ → ℕ := fun n ↦ (build n).val.fst
  have hφ_succ : ∀ n : ℕ, φ n < φ (n + 1) ∧ f (φ (n + 1)) ∉ (build n).val.snd := by
    intro n
    have hspec :=
      Classical.choose_spec (hstep (build n).val.fst (build n).val.snd (build n).property.1)
    exact ⟨hspec.1, hspec.2.2⟩
  have hsub : ∀ {a b : ℕ}, a ≤ b → (build a).val.snd ⊆ (build b).val.snd := by
    intro a b hab
    induction hab with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (Finset.subset_insert _ _)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ (hφ_succ n).1
  have hinj : Injective (f ∘ φ) := by
    intro a b hab
    change f (φ a) = f (φ b) at hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso
      have hmem : f (φ a) ∈ (build (b - 1)).val.snd :=
        hsub (Nat.le_sub_one_of_lt hlt) (build a).property.2
      have hnot : f (φ b) ∉ (build (b - 1)).val.snd := by
        have hb : b - 1 + 1 = b := Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))
        simpa only [hb] using (hφ_succ (b - 1)).2
      exact hnot (by rw [← hab]; exact hmem)
    · rfl
    · exfalso
      have hmem : f (φ b) ∈ (build (a - 1)).val.snd :=
        hsub (Nat.le_sub_one_of_lt hgt) (build b).property.2
      have hnot : f (φ a) ∉ (build (a - 1)).val.snd := by
        have ha : a - 1 + 1 = a := Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))
        simpa only [ha] using (hφ_succ (a - 1)).2
      exact hnot (by rw [hab]; exact hmem)
  exact h ⟨⟨f ∘ φ, x, hinj, hfx.comp hφ_mono.tendsto_atTop⟩⟩

/-- Every countable compact Hausdorff space is scattered: any nonempty dense-in-itself subset
would have compact Hausdorff Baire closure with no isolated points, impossible for a countable
space. -/
theorem compact_t2_countable_scattered [CompactSpace X] [T2Space X] [Countable X] :
    ScatteredSpace X := by
  rw [scatteredSpace_iff]
  intro A hA
  by_contra hne
  have hneA : A.Nonempty := Set.nonempty_iff_ne_empty.2 hne
  let K : Set X := closure A
  have hKc : IsClosed K := isClosed_closure
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have : Nonempty K := ⟨⟨hneA.some, subset_closure hneA.some_mem⟩⟩
  have : BaireSpace K := inferInstance
  have hnowhere : ∀ y : K, Dense ({y}ᶜ : Set K) := by
    intro y
    rw [dense_iff_inter_open]
    intro U hUo ⟨z, hzU⟩
    by_cases hzy : z = y
    · subst hzy
      rw [isOpen_induced_iff] at hUo
      rcases hUo with ⟨V, hVo, rfl⟩
      have hyV : z.val ∈ V := hzU
      have hVA : (V ∩ A).Nonempty := mem_closure_iff.1 z.property V hVo hyV
      rcases hVA with ⟨a, haV, haA⟩
      by_cases hay : a = z.val
      · subst hay
        obtain ⟨b, ⟨hbV, hbA⟩, hba⟩ := preperfect_iff_nhds.1 hA z.val haA V (hVo.mem_nhds haV)
        exact ⟨⟨b, subset_closure hbA⟩, hbV, fun h ↦ hba (congrArg Subtype.val h)⟩
      · exact ⟨⟨a, subset_closure haA⟩, haV, fun h ↦ hay (congrArg Subtype.val h)⟩
    · exact ⟨z, hzU, hzy⟩
  have hd : Dense (⋂ y : K, ({y}ᶜ : Set K)) :=
    dense_iInter_of_isOpen (fun y ↦ isClosed_singleton.isOpen_compl) hnowhere
  have hempty : (⋂ y : K, ({y}ᶜ : Set K)) = ∅ := by
    ext y
    simp
  rw [hempty, dense_iff_closure_eq, closure_empty] at hd
  exact (univ_nonempty (α := K)).ne_empty hd.symm

/-- Every compact Hausdorff scattered space is sequentially compact. -/
theorem compact_t2_scattered_seqCompact [CompactSpace X] [T2Space X] [ScatteredSpace X] :
    SeqCompactSpace X := by
  rw [seqCompactSpace_iff]
  intro f _
  by_cases hrep : ∃ x : X, {n : ℕ | f n = x}.Infinite
  · rcases hrep with ⟨x, hx⟩
    let φ : ℕ → ℕ := Nat.nth (fun n ↦ f n = x)
    have hφ : StrictMono φ := Nat.nth_strictMono hx
    refine ⟨x, mem_univ x, φ, hφ, ?_⟩
    have hconst : f ∘ φ = fun _ ↦ x := funext fun k ↦ Nat.nth_mem_of_infinite hx k
    rw [hconst]
    exact tendsto_const_nhds
  · push Not at hrep
    let L : Set X := {x : X | MapClusterPt x atTop f}
    have hLne : L.Nonempty := by
      obtain ⟨x, -, hx⟩ := isCompact_univ.exists_clusterPt (f := Filter.map f atTop)
        (le_principal_iff.2 univ_mem)
      exact ⟨x, hx⟩
    obtain ⟨x, hxL, U, hU_nhds, hUL⟩ :=
      (scatteredSpace_iff_exists_isolated.1 inferInstance) L hLne
    obtain ⟨K₀, hK₀nhds, hK₀c, hK₀U⟩ := exists_mem_nhds_isClosed_subset hU_nhds
    obtain ⟨V, hVK₀, hVo, hxV⟩ := mem_nhds_iff.1 hK₀nhds
    have hclV : closure V ⊆ U := (closure_minimal hVK₀ hK₀c).trans hK₀U
    have hfreqV : {n : ℕ | f n ∈ V}.Infinite := by
      have hfreq : ∃ᶠ n in atTop, f n ∈ V :=
        mapClusterPt_iff_frequently.1 hxL V (hVo.mem_nhds hxV)
      exact Set.infinite_of_forall_exists_gt fun m ↦ by
        obtain ⟨n, hn, hfn⟩ := Filter.frequently_atTop.1 hfreq (m + 1)
        exact ⟨n, hfn, by omega⟩
    let φ : ℕ → ℕ := Nat.nth (fun n ↦ f n ∈ V)
    have hφ : StrictMono φ := Nat.nth_strictMono hfreqV
    refine ⟨x, mem_univ x, φ, hφ, ?_⟩
    rw [tendsto_nhds]
    intro W hWo hxW
    have hK : IsCompact (closure V \ W) := (isClosed_closure.sdiff hWo).isCompact
    have hnoL : ∀ y ∈ closure V \ W, ∃ O : Set X, IsOpen O ∧ y ∈ O ∧ {n : ℕ | f n ∈ O}.Finite := by
      intro y ⟨hyV, hyW⟩
      have hyne : y ≠ x := fun h ↦ hyW (h ▸ hxW)
      have hynL : y ∉ L := fun hyL ↦ hyne (mem_singleton_iff.1 (hUL ⟨hclV hyV, hyL⟩))
      have hynC : ¬ MapClusterPt y atTop f := hynL
      rw [mapClusterPt_iff_frequently] at hynC
      push Not at hynC
      rcases hynC with ⟨O, hOnhd, hOev⟩
      obtain ⟨O', hO'sub, hO'o, hyO'⟩ := mem_nhds_iff.1 hOnhd
      obtain ⟨N, hN⟩ := eventually_atTop.1 hOev
      exact ⟨O', hO'o, hyO', (finite_lt_nat N).subset fun n hn ↦ by
        by_contra hge
        exact hN n (le_of_not_gt hge) (hO'sub hn)⟩
    choose O hOo hyO hOfin using hnoL
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : ↥(closure V \ W) ↦ O y.val y.property)
      (fun y ↦ hOo y.val y.property) (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hyO y hy⟩)
    have hfinDiff : {n : ℕ | f n ∈ closure V \ W}.Finite := by
      have hsub : {n : ℕ | f n ∈ closure V \ W} ⊆
          ⋃ y ∈ t, {n : ℕ | f n ∈ O y.val y.property} := by
        intro n hn
        have hmem := ht hn
        simp only [mem_iUnion] at hmem ⊢
        exact hmem
      exact (t.finite_toSet.biUnion fun y _ ↦ hOfin y.val y.property).subset hsub
    obtain ⟨N, hN⟩ := hfinDiff.bddAbove
    refine eventually_atTop.2 ⟨N + 1, fun k hk ↦ ?_⟩
    have hfkV : f (φ k) ∈ V := Nat.nth_mem_of_infinite hfreqV k
    by_contra hfkW
    have hle : φ k ≤ N := hN ⟨subset_closure hfkV, hfkW⟩
    have hkle : k ≤ φ k := hφ.id_le k
    omega

/-- Every first countable scattered compact Hausdorff space is countable: its set of condensation
points is closed, and an isolated condensation point would have a compact neighbourhood whose
complement of the point is a countable union of compact subsets avoiding condensation points. -/
theorem compact_t2_scattered_firstCountable_countable [CompactSpace X] [T2Space X]
    [ScatteredSpace X] [FirstCountableTopology X] : Countable X := by
  let E : Set X := {x : X | ∀ U : Set X, IsOpen U → x ∈ U → ¬ U.Countable}
  have hcompact_countable : ∀ K : Set X, IsCompact K → Disjoint K E → K.Countable := by
    intro K hK hKE
    have hcov : ∀ y ∈ K, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ U.Countable := by
      intro y hyK
      have hyE : y ∉ E := disjoint_left.1 hKE hyK
      simp only [E, mem_ofPred_eq] at hyE
      push Not at hyE
      exact hyE
    choose U hUo hyU hUc using hcov
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K ↦ U y.val y.property)
      (fun y ↦ hUo y.val y.property) (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hyU y hy⟩)
    exact (t.countable_toSet.biUnion fun y _ ↦ hUc y.val y.property).mono ht
  have hEempty : E = ∅ := by
    by_contra hne
    obtain ⟨x, hxE, U, hU_nhds, hUE⟩ :=
      (scatteredSpace_iff_exists_isolated.1 inferInstance) E (Set.nonempty_iff_ne_empty.2 hne)
    obtain ⟨K₀, hK₀nhds, hK₀c, hK₀U⟩ := exists_mem_nhds_isClosed_subset hU_nhds
    obtain ⟨V, hVK₀, hVo, hxV⟩ := mem_nhds_iff.1 hK₀nhds
    have hclV : closure V ⊆ U := (closure_minimal hVK₀ hK₀c).trans hK₀U
    have hgdelta : IsGδ ({x} : Set X) := IsGδ.singleton x
    obtain ⟨S, hSo, hSc, hSeq⟩ := hgdelta
    have hVcnt : (closure V).Countable := by
      have hdecomp : closure V ⊆ {x} ∪ ⋃ G ∈ S, (closure V \ G) := by
        intro y hy
        by_cases hyx : y = x
        · exact Or.inl hyx
        · have hyinter : y ∉ ⋂₀ S := by rw [← hSeq]; exact hyx
          simp only [mem_sInter] at hyinter
          push Not at hyinter
          rcases hyinter with ⟨G, hGS, hyG⟩
          exact Or.inr (mem_iUnion₂.2 ⟨G, hGS, hy, hyG⟩)
      refine ((countable_singleton x).union (hSc.biUnion fun G hGS ↦ ?_)).mono hdecomp
      refine hcompact_countable (closure V \ G) (isClosed_closure.sdiff (hSo G hGS)).isCompact ?_
      rw [disjoint_left]
      intro y ⟨hyV, hyG⟩ hyE
      have hyx : y = x := mem_singleton_iff.1 (hUE ⟨hclV hyV, hyE⟩)
      have hxG : x ∈ G := by
        have : x ∈ ⋂₀ S := by rw [← hSeq]; rfl
        exact this G hGS
      exact hyG (hyx ▸ hxG)
    exact hxE V hVo hxV (hVcnt.mono subset_closure)
  have huniv : (Set.univ : Set X).Countable :=
    hcompact_countable Set.univ isCompact_univ (by rw [hEempty]; exact disjoint_empty _)
  exact countable_univ_iff.1 huniv

end TopologyByExample.CompactHausdorff
