/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Metrizable.Basic
public import LeanPool.TopologyByExample.Operators.SmythPowerdomain.Basic

/-!
# The Smyth hyperspace of a metric space carries the Scott topology

For a metric space `Y`, the upper Vietoris topology on the Smyth hyperspace `SmythPowerdomain Y`
(nonempty compact subsets of `Y`, ordered by reverse inclusion) coincides with the Scott topology
of its specialisation order.

* Open sets are Scott open (this holds for any Hausdorff `Y`): if a filtered family `D` of
  nonempty compact sets has least upper bound `s` in an open set, then `s` lies in a box `□U`, the
  intersection of `D` is contained in `s ⊆ U`, and by compactness some member of `D` lies in `U`.
* Scott-open sets are open: if a Scott-open `G ∋ K` contained no box neighbourhood of `K`, pick
  `Lₙ ∉ G` inside the `1/(n+1)`-thickening of `K`. The sets `Mₙ = K ∪ ⋃_{j ≥ n} Lⱼ` are compact
  (`isCompact_union_iUnion_of_thickening`), decrease, and have intersection `K`
  (`iInter_union_iUnion_of_thickening_subset`), so `K` is their least upper bound; Scott openness
  puts some `Mₙ` in `G`, and then `Lₙ ⊆ Mₙ` is in `G` as well, a contradiction.

The main result is `SmythRat.scottTopologySpace`.

The argument was proposed by an AI model (OpenAI's Codex, GPT-6.2 Astra) asked for help on this
problem, and checked by the agents and by Lean. Not claimed as new; not checked by a human.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Topology Metric

namespace TopologyByExample.SmythPowerdomain

section T2

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- Open sets of the Smyth hyperspace of a Hausdorff space are Scott open for its specialisation
order. -/
theorem isScottOpenSpec_of_isOpen {G : Set (SmythPowerdomain Y)} (hG : IsOpen G) :
    IsScottOpenSpec G := by
  refine ⟨IsOpen.isSaturated hG, fun D hD hdir s hs hsG ↦ ?_⟩
  obtain ⟨U, hU, hsU, hUG⟩ := exists_box_subset hG hsG
  obtain ⟨d₀, hd₀⟩ := hD
  have : Nonempty D := ⟨⟨d₀, hd₀⟩⟩
  have hdir' : Directed (· ⊇ ·) fun d : D ↦ d.val.val := fun a b ↦ by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a a.property b b.property
    exact ⟨⟨c, hc⟩, specLE_iff.1 hac, specLE_iff.1 hbc⟩
  have hI : (⋂ d : D, d.val.val).Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ hdir'
      (fun d ↦ d.val.nonempty) (fun d ↦ d.val.isCompact)
      (fun d ↦ d.val.isCompact.isClosed)
  have hIc : IsCompact (⋂ d : D, d.val.val) :=
    d₀.isCompact.of_isClosed_subset
      (isClosed_iInter fun d ↦ d.val.isCompact.isClosed)
      (iInter_subset (fun d : D ↦ d.val.val) ⟨d₀, hd₀⟩)
  let I : SmythPowerdomain Y := ⟨_, hI, hIc, isSaturated_of_t1Space _⟩
  have hIs : I.val ⊆ s.val := specLE_iff.1 <| hs.2 I fun d hd ↦
    specLE_iff.2 (iInter_subset (fun d : D ↦ d.val.val) ⟨d, hd⟩)
  obtain ⟨d, hd⟩ :=
    exists_subset_nhds_of_isCompact hdir' (fun d ↦ d.val.isCompact)
      (hU.mem_nhdsSet.2 (hIs.trans hsU))
  exact ⟨d.val, d.property, hUG hd⟩

end T2

variable {Y : Type*} [MetricSpace Y]

/-- If compact sets `Lⱼ` lie in the `1/(j+1)`-thickenings of a compact set `K`, then
`K ∪ ⋃_{j ≥ n} Lⱼ` is compact. -/
theorem isCompact_union_iUnion_of_thickening {K : Set Y} (hK : IsCompact K) {L : ℕ → Set Y}
    (hL : ∀ j, IsCompact (L j)) (hLK : ∀ j, L j ⊆ thickening (1 / ((j : ℝ) + 1)) K) (n : ℕ) :
    IsCompact (K ∪ ⋃ j ≥ n, L j) := by
  classical
  refine isCompact_of_finite_subcover fun U hU hcov ↦ ?_
  obtain ⟨t₀, ht₀⟩ := hK.elim_finite_subcover U hU (subset_union_left.trans hcov)
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open (isOpen_biUnion fun i _ ↦ hU i) ht₀
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hfin : IsCompact (⋃ j ∈ Finset.Ico n N, L j) :=
    (Finset.Ico n N).isCompact_biUnion fun j _ ↦ hL j
  obtain ⟨t₁, ht₁⟩ := hfin.elim_finite_subcover U hU fun x hx ↦ by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
    exact hcov (Or.inr (mem_iUnion₂.2 ⟨j, (Finset.mem_Ico.1 hj).1, hxj⟩))
  refine ⟨t₀ ∪ t₁, ?_⟩
  rintro x (hx | hx)
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht₀ hx)
    exact mem_iUnion₂.2 ⟨i, Finset.mem_union_left _ hi, hxi⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
  rcases lt_or_ge j N with hjN | hjN
  · obtain ⟨i, hi, hxi⟩ :=
      mem_iUnion₂.1 (ht₁ (mem_iUnion₂.2 ⟨j, Finset.mem_Ico.2 ⟨hj, hjN⟩, hxj⟩))
    exact mem_iUnion₂.2 ⟨i, Finset.mem_union_right _ hi, hxi⟩
  · have hle : 1 / ((j : ℝ) + 1) ≤ δ :=
      le_trans (by gcongr) hN.le
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hδV (thickening_mono hle K (hLK j hxj)))
    exact mem_iUnion₂.2 ⟨i, Finset.mem_union_left _ hi, hxi⟩

/-- If sets `Lⱼ` lie in the `1/(j+1)`-thickenings of a nonempty closed set `K`, then the
intersection over `n` of `K ∪ ⋃_{j ≥ n} Lⱼ` is contained in `K`. -/
theorem iInter_union_iUnion_of_thickening_subset {K : Set Y} (hK : IsClosed K)
    (hne : K.Nonempty) {L : ℕ → Set Y}
    (hLK : ∀ j, L j ⊆ thickening (1 / ((j : ℝ) + 1)) K) :
    ⋂ n, (K ∪ ⋃ j ≥ n, L j) ⊆ K := by
  intro x hx
  by_contra hxK
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ((hK.notMem_iff_infDist_pos hne).1 hxK)
  rcases mem_iInter.1 hx N with h | h
  · exact hxK h
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
  have h₁ := (mem_thickening_iff_infDist_lt hne).1 (hLK j hxj)
  have h₂ : 1 / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  linarith

/-- Scott-open sets of the Smyth hyperspace of a metric space are open. -/
theorem isOpen_of_isScottOpenSpec {G : Set (SmythPowerdomain Y)} (hG : IsScottOpenSpec G) :
    IsOpen G := by
  refine isOpen_iff_forall_mem_open.2 fun K hK ↦ ?_
  by_contra hno
  push Not at hno
  have hL : ∀ n : ℕ, ∃ L : SmythPowerdomain Y,
      L.val ⊆ thickening (1 / ((n : ℝ) + 1)) K.val ∧ L ∉ G := by
    intro n
    by_contra h
    push Not at h
    exact hno (box (thickening (1 / ((n : ℝ) + 1)) K.val)) (fun L hL ↦ h L hL)
      (isOpen_box isOpen_thickening) (self_subset_thickening (by positivity) _)
  choose L hLK hLG using hL
  let M : ℕ → SmythPowerdomain Y := fun n ↦
    ⟨K.val ∪ ⋃ j ≥ n, (L j).val, K.nonempty.mono subset_union_left,
      isCompact_union_iUnion_of_thickening K.isCompact (fun j ↦ (L j).isCompact) hLK n,
      isSaturated_of_t1Space _⟩
  have hanti : ∀ {m n : ℕ}, m ≤ n → (M n).val ⊆ (M m).val := fun hmn ↦
    union_subset_union_right _ (iUnion₂_mono' fun j hj ↦ ⟨j, hmn.trans hj, subset_rfl⟩)
  have hdir : DirectedOn SpecLE (range M) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨M (max i j), mem_range_self _, specLE_iff.2 (hanti (le_max_left i j)),
      specLE_iff.2 (hanti (le_max_right i j))⟩
  have hlub : IsSpecLUB (range M) K := by
    refine ⟨?_, fun u hu ↦ specLE_iff.2 ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact specLE_iff.2 subset_union_left
    · exact (subset_iInter fun n ↦ specLE_iff.1 (hu (M n) (mem_range_self n))).trans
        (iInter_union_iUnion_of_thickening_subset K.isCompact.isClosed K.nonempty hLK)
  obtain ⟨_, ⟨n, rfl⟩, hnG⟩ := hG.2 (range M) (range_nonempty M) hdir K hlub hK
  refine hLG n (isSaturated_iff_forall_specLE.1 hG.1 _ hnG _ (specLE_iff.2 ?_))
  exact subset_union_of_subset_right
    (subset_iUnion₂ (s := fun j (_ : j ≥ n) ↦ (L j).val) n le_rfl) _

/-- The Smyth hyperspace of a metric space carries the Scott topology of its specialisation
order. -/
theorem scottTopologySpace_metric : ScottTopologySpace (SmythPowerdomain Y) :=
  ⟨fun _ ↦ ⟨isScottOpenSpec_of_isOpen, isOpen_of_isScottOpenSpec⟩⟩


/-- The Smyth powerdomain of a metrizable space carries the Scott topology. -/
theorem scottTopologySpace {Y : Type*} [TopologicalSpace Y]
    (_ : TopologicalSpace.MetrizableSpace Y) :
    ScottTopologySpace (SmythPowerdomain Y) :=
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  scottTopologySpace_metric

end TopologyByExample.SmythPowerdomain
