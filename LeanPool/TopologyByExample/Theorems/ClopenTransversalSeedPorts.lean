/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.ClopenTransversalSeed
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart04

/-!
# Marked ports in the compact-transversal seed

The boundary ports and a chosen root are supplemented by upper ports escaping
to infinity. Deleting these upper ports retains the compact section and the
exact binary reflection.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Metric

namespace TopologyByExample.ClopenTransversalSeed

open Conj5ThinSeed Conj5CantorCenters

/-- The child ports are the original boundary ports. -/
def childPort (n : ℕ) : Space := thinInclusion (data.boundaryPort n)

/-- The root lies on the compact section above a different row coordinate. -/
def root : Space := sectionMap (data.coordinate (1, 0))

/-- The child-port coordinates are dense in the Cantor base. -/
theorem denseRange_projection_childPort : DenseRange (projection ∘ childPort) :=
  data.dense_coordinate 0

/-- The root coordinate differs from every child-port coordinate. -/
theorem projection_root_ne_childPort (n : ℕ) : projection root ≠ projection (childPort n) := by
  intro h
  have he := congrArg Prod.fst (data.coordinate_injective h)
  norm_num at he

/-- Child ports are distinct. -/
theorem childPort_injective : Function.Injective childPort := by
  intro n m h
  exact congrArg Prod.snd (data.coordinate_injective (congrArg projection h))

/-- The root is distinct from every child port. -/
theorem root_ne_childPort (n : ℕ) : root ≠ childPort n :=
  fun h ↦ projection_root_ne_childPort n (congrArg projection h)

/-- The boundary ports form the closed trace of the boundary row. -/
theorem range_childPort : range childPort =
    (Subtype.val : Space → Ambient) ⁻¹' data.row 0 := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact data.port_mem_row (0, n)
  · intro hx
    rcases x.property with ⟨n, hn⟩ | hu
    · exact ⟨n, Subtype.ext hn⟩
    · exact False.elim ((not_lt_of_ge hx.2) hu.2)

/-- The child ports are closed. -/
theorem isClosed_childPorts : IsClosed (range childPort) := by
  rw [range_childPort]
  exact (data.compact_band 0).isClosed.preimage continuous_subtype_val

/-- The child ports form a discrete subset. -/
theorem isDiscrete_childPorts : IsDiscrete (range childPort) := by
  have he : range childPort = (Subtype.val : Space → Ambient) ⁻¹' data.ports 0 := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, Subtype.ext hn⟩
  rw [he]
  exact (data.isDiscrete_ports 0).preimage continuous_subtype_val.continuousOn Subtype.val_injective

/-- Every nonempty clopen subset contains a child port. -/
theorem clopen_meets_childPorts {U : Set Space} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ n, childPort n ∈ U := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hf := (continuous_boolIndicator_iff_isClopen U).mpr hU
  have hs : sectionMap (projection x) ∈ U := by
    apply (U.mem_iff_boolIndicator _).mpr
    rw [← binary_factor U.boolIndicator hf x]
    exact (U.mem_iff_boolIndicator _).mp hx
  obtain ⟨n, hn⟩ := denseRange_projection_childPort.exists_mem_open
    (hU.2.preimage continuous_sectionMap) ⟨projection x, hs⟩
  refine ⟨n, (U.mem_iff_boolIndicator _).mpr ?_⟩
  rw [binary_factor U.boolIndicator hf]
  exact (U.mem_iff_boolIndicator _).mp hn

/-- A uniform height bound for the compact section and boundary row. -/
theorem exists_roof : ∃ b : ℝ, (∀ c, sectionHeight c ≤ b) ∧ ∀ c, data.upper 0 c ≤ b := by
  have : CompactSpace Horizontal := isCompact_iff_compactSpace.mp isCompact_cantorSet
  obtain ⟨a, ha⟩ := (isCompact_range continuous_sectionHeight).bddAbove
  obtain ⟨b, hb⟩ := ((data.compact_band 0).image continuous_snd).bddAbove
  refine ⟨max a b, fun c ↦ (ha (mem_range_self c)).trans (le_max_left _ _), fun c ↦ ?_⟩
  exact (hb ⟨(c, data.upper 0 c), ⟨data.lower_le_upper 0 c, le_rfl⟩, rfl⟩).trans
    (le_max_right _ _)

/-- A height above both compact sets. -/
def roof : ℝ := exists_roof.choose

/-- The section lies below the roof. -/
theorem sectionHeight_le_roof (c : Horizontal) : sectionHeight c ≤ roof :=
  exists_roof.choose_spec.1 c

/-- The boundary row lies below the roof. -/
theorem upper_le_roof (c : Horizontal) : data.upper 0 c ≤ roof :=
  exists_roof.choose_spec.2 c

/-- Each designated high interval has a point outside all completed rows. -/
theorem exists_upper_port_height (n : ℕ) :
    ∃ t : ℝ, t ∈ Icc (3 * n + roof + 1) (3 * n + roof + 3) ∧
      ∀ k, (data.coordinate (0, n), t) ∉ data.row k := by
  have h := data.not_countable_vertical_residual (data.coordinate (0, n))
    (a := 3 * n + roof + 1) (b := 3 * n + roof + 3) (by linarith)
  have hne : (Icc (3 * (n : ℝ) + roof + 1) (3 * n + roof + 3) \
      ⋃ k, {t : ℝ | (data.coordinate (0, n), t) ∈ data.row k}).Nonempty := by
    by_contra hn
    apply h
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact countable_empty
  obtain ⟨t, ht, hn⟩ := hne
  exact ⟨t, ht, fun k hk ↦ hn (mem_iUnion.mpr ⟨k, hk⟩)⟩

/-- A selected upper-port height. -/
def upperPortHeight (n : ℕ) : ℝ := (exists_upper_port_height n).choose

/-- Bounds on the chosen upper-port height. -/
theorem upperPortHeight_bounds (n : ℕ) :
    upperPortHeight n ∈ Icc (3 * n + roof + 1) (3 * n + roof + 3) :=
  (exists_upper_port_height n).choose_spec.1

/-- Every upper port misses every completed row. -/
theorem upperPort_notMem_row (n k : ℕ) :
    (data.coordinate (0, n), upperPortHeight n) ∉ data.row k :=
  (exists_upper_port_height n).choose_spec.2 k

/-- The upper port belongs to the unthinned upper seed. -/
theorem upperPort_mem_carrier (n : ℕ) :
    (data.coordinate (0, n), upperPortHeight n) ∈ carrier := by
  right
  constructor
  · rintro h
    obtain ⟨k, hk, _⟩ := mem_iUnion.mp h
    exact upperPort_notMem_row n k hk
  · change data.upper 0 (data.coordinate (0, n)) < upperPortHeight n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [(upperPortHeight_bounds n).1, upper_le_roof (data.coordinate (0, n))]

/-- The upper ports will be collapsed to the dispersion point. -/
def upperPort (n : ℕ) : Space := ⟨_, upperPort_mem_carrier n⟩

/-- The upper ports are separated by at least one in the ambient metric. -/
theorem upperPort_separated : Pairwise (fun n m ↦ 1 ≤ dist (upperPort n) (upperPort m)) := by
  intro n m hnm
  have hbound : 1 ≤ |upperPortHeight n - upperPortHeight m| := by
    rcases lt_or_gt_of_ne hnm with hlt | hlt
    · have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [(upperPortHeight_bounds n).2, (upperPortHeight_bounds m).1,
        neg_le_abs (upperPortHeight n - upperPortHeight m)]
    · have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [(upperPortHeight_bounds n).1, (upperPortHeight_bounds m).2,
        le_abs_self (upperPortHeight n - upperPortHeight m)]
  exact hbound.trans (le_max_right _ _)

/-- The upper-port map is a closed embedding. -/
theorem isClosedEmbedding_upperPort : IsClosedEmbedding upperPort :=
  Metric.isClosedEmbedding_of_pairwise_le_dist zero_lt_one upperPort_separated

/-- The upper ports are closed. -/
theorem isClosed_upperPorts : IsClosed (range upperPort) :=
  isClosedEmbedding_upperPort.isClosed_range

/-- The upper ports form a discrete subset. -/
theorem isDiscrete_upperPorts : IsDiscrete (range upperPort) := by
  exact isClosedEmbedding_upperPort.isEmbedding.isDiscrete_range

/-- The upper ports miss the entire thinned seed. -/
theorem upperPort_notMem_thin (n : ℕ) : (upperPort n).val ∉ data.thin := by
  rintro (hp | hp)
  · obtain ⟨m, hm⟩ := hp
    apply upperPort_notMem_row n 0
    change (upperPort n).val ∈ data.row 0
    rw [← hm]
    exact data.port_mem_row (0, m)
  · exact hp.2 ⟨n, rfl⟩

/-- The upper ports miss the compact section. -/
theorem sectionMap_notMem_upperPorts (c : Horizontal) : sectionMap c ∉ range upperPort := by
  rintro ⟨n, hn⟩
  have he : upperPortHeight n = sectionHeight c := congrArg (fun x : Space ↦ x.val.2) hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith [(upperPortHeight_bounds n).1, sectionHeight_le_roof c]

/-- The seed after removing the upper ports. -/
abbrev Punctured := ↥((range upperPort)ᶜ)

instance : PolishSpace Punctured := isClosed_upperPorts.isOpen_compl.isGδ.polishSpace

/-- Inclusion of the thin seed in the seed with upper ports removed. -/
def puncturedThinInclusion (x : data.Space) : Punctured :=
  ⟨thinInclusion x, by
    rintro ⟨n, hn⟩
    exact upperPort_notMem_thin n (congrArg Subtype.val hn ▸ x.property)⟩

/-- The compact section survives deletion of the upper ports. -/
def puncturedSectionMap (c : Horizontal) : Punctured :=
  ⟨sectionMap c, sectionMap_notMem_upperPorts c⟩

/-- The surviving section is continuous. -/
theorem continuous_puncturedSectionMap : Continuous puncturedSectionMap :=
  continuous_sectionMap.subtype_mk _

/-- The generic points remain dense after the upper ports are deleted. -/
theorem dense_generic_punctured : Dense {x : Punctured | x.val.val ∈ data.genericPoints ∅} := by
  exact dense_generic.preimage isClosed_upperPorts.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap

/-- Every binary function on the punctured seed still factors through the Cantor section. -/
theorem punctured_binary_factor (f : Punctured → Bool) (hf : Continuous f) (x : Punctured) :
    f x = f (puncturedSectionMap (projection x.val)) := by
  have he : EqOn f (fun z ↦ f (puncturedSectionMap (projection z.val)))
      {z : Punctured | z.val.val ∈ data.genericPoints ∅} := by
    intro z hz
    let a : data.Space := ⟨z.val.val, (data.genericPoints_subset hz).1⟩
    let b : data.Space := ⟨(z.val.val.1, sectionHeight z.val.val.1), Or.inr
      ⟨section_mem_upper _, fun h ↦ hz.2.2 (Or.inl (by
        obtain ⟨k, hk⟩ := h
        exact ⟨(0, k), hk⟩))⟩⟩
    exact data.generic_ray_constant_empty (f ∘ puncturedThinInclusion)
      (hf.comp (continuous_thinInclusion.subtype_mk _)) a b hz.2.2 rfl
  exact he.closure hf
    (hf.comp (continuous_puncturedSectionMap.comp
      (continuous_projection.comp continuous_subtype_val))) (dense_generic_punctured x)

/-- Every nonempty clopen of the punctured seed still contains a child port. -/
theorem punctured_clopen_meets_childPorts {U : Set Punctured} (hU : IsClopen U)
    (hne : U.Nonempty) : ∃ n, puncturedThinInclusion (data.boundaryPort n) ∈ U := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hf := (continuous_boolIndicator_iff_isClopen U).mpr hU
  have hs : puncturedSectionMap (projection x.val) ∈ U := by
    apply (U.mem_iff_boolIndicator _).mpr
    rw [← punctured_binary_factor U.boolIndicator hf x]
    exact (U.mem_iff_boolIndicator _).mp hx
  obtain ⟨n, hn⟩ := denseRange_projection_childPort.exists_mem_open
    (hU.2.preimage continuous_puncturedSectionMap) ⟨projection x.val, hs⟩
  refine ⟨n, (U.mem_iff_boolIndicator _).mpr ?_⟩
  rw [punctured_binary_factor U.boolIndicator hf]
  exact (U.mem_iff_boolIndicator _).mp hn

/-- Every nonempty clopen subset contains an upper collapse port. -/
theorem clopen_meets_upperPorts {U : Set Space} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ n, upperPort n ∈ U := by
  classical
  obtain ⟨n, hn⟩ := clopen_meets_childPorts hU hne
  have hf := (continuous_boolIndicator_iff_isClopen U).mpr hU
  apply Exists.intro n
  apply (U.mem_iff_boolIndicator _).mpr
  rw [binary_factor U.boolIndicator hf]
  change U.boolIndicator (sectionMap (projection (childPort n))) = true
  rw [← binary_factor U.boolIndicator hf (childPort n)]
  exact (U.mem_iff_boolIndicator _).mp hn

/-- All ports to be kept uniformly separated. -/
def markedPorts : Set Space := ({root} ∪ range childPort) ∪ range upperPort

/-- The marked ports are closed. -/
theorem isClosed_markedPorts : IsClosed markedPorts :=
  (isClosed_singleton.union isClosed_childPorts).union isClosed_upperPorts

/-- The marked ports form a discrete subset. -/
theorem isDiscrete_markedPorts : IsDiscrete markedPorts :=
  ((subsingleton_singleton.isDiscrete).union isDiscrete_childPorts
    isClosed_singleton isClosed_childPorts).union isDiscrete_upperPorts
      (isClosed_singleton.union isClosed_childPorts) isClosed_upperPorts

/-- The marked set is countable. -/
theorem countable_markedPorts : markedPorts.Countable :=
  ((countable_singleton root).union (countable_range childPort)).union
    (countable_range upperPort)

/-- The seed equipped with a chosen complete compatible metric. -/
def CompleteSeed := Space

instance : TopologicalSpace CompleteSeed := inferInstanceAs (TopologicalSpace Space)
instance : PolishSpace CompleteSeed := inferInstanceAs (PolishSpace Space)
instance : MetricSpace CompleteSeed := completelyMetrizableMetric CompleteSeed
instance : CompleteSpace CompleteSeed := complete_completelyMetrizableMetric CompleteSeed
instance : TotallyDisconnectedSpace CompleteSeed :=
  inferInstanceAs (TotallyDisconnectedSpace Space)

/-- The complete-metric copy has exactly the original topology. -/
def completeSeedHomeomorph : CompleteSeed ≃ₜ Space := Homeomorph.refl _

/-- The marked set in the complete-metric copy. -/
def completeMarkedPorts : Set CompleteSeed := completeSeedHomeomorph ⁻¹' markedPorts

instance : Countable completeMarkedPorts :=
  (countable_markedPorts.preimage completeSeedHomeomorph.injective).to_subtype

instance : DiscreteTopology completeMarkedPorts :=
  isDiscrete_iff_discreteTopology.mp
    (isDiscrete_markedPorts.preimage completeSeedHomeomorph.continuous.continuousOn
      completeSeedHomeomorph.injective)

/-- A continuous real separator on the marked ports. -/
def portSeparator : C(CompleteSeed, ℝ) := MetricAmalgam.separatingFunction completeMarkedPorts
  (isClosed_markedPorts.preimage completeSeedHomeomorph.continuous)

/-- The bounded complete seed metric makes all distinct marked ports unit-separated. -/
abbrev NormalizedSeed :=
  MetricAmalgam.NormalizedMetric portSeparator (ContinuousMap.const _ (0 : ℝ))

/-- The normalization preserves the seed topology. -/
def normalizedHomeomorph : NormalizedSeed ≃ₜ Space :=
  (MetricAmalgam.normalizedHomeomorph portSeparator (ContinuousMap.const _ (0 : ℝ))).trans
    completeSeedHomeomorph

/-- Distinct marked points have exact distance one after normalization. -/
theorem normalized_dist_eq_one {x y : Space} (hx : x ∈ markedPorts) (hy : y ∈ markedPorts)
    (hne : x ≠ y) :
    dist (normalizedHomeomorph.symm x) (normalizedHomeomorph.symm y) = 1 := by
  apply MetricAmalgam.normalized_dist_eq_one
  exact MetricAmalgam.separatingFunction_dist completeMarkedPorts
    (isClosed_markedPorts.preimage completeSeedHomeomorph.continuous)
      ⟨completeSeedHomeomorph.symm x, hx⟩ ⟨completeSeedHomeomorph.symm y, hy⟩
        (fun h ↦ hne (congrArg (fun z : completeMarkedPorts ↦ completeSeedHomeomorph z) h))

end TopologyByExample.ClopenTransversalSeed
