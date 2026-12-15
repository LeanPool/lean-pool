/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Compactness.Paracompact

/-!
# σ-locally compact sets and the locally compact region of a metric space

A topological space is *σ-locally compact* if it is covered by countably many closed subsets each
of which is locally compact in the subspace topology
(`TopologyByExample.Morita.IsSigmaLocallyCompact`).
We work mostly with a set-level version: `IsLCSet F` says that `F` is closed and every point of
`F` has a neighbourhood `U` with `F ∩ U` contained in a compact set, and `SigmaLC S` says that
`S` is a countable union of such sets. In a Hausdorff space `IsLCSet F` is the same as `F` being
closed and locally compact as a subspace (`isLCSet_iff`), so `IsSigmaLocallyCompact X` is
`SigmaLC univ` (`isSigmaLocallyCompact_iff`).

## Main statements

* `SigmaLC.iUnion`, `SigmaLC.inter_isClosed`, `SigmaLC.inter_isOpen`: countable unions,
  intersections with closed sets, and (in metric spaces) intersections with open sets of
  σ-locally compact sets are σ-locally compact.
* `LocallyFinite.isLCSet_iUnion`: a locally finite union of closed locally compact sets is closed
  and locally compact.
* `sigmaLC_lcRegion`: in a metric space `X`, the open set `lcRegion X` of points having a
  σ-locally compact closed ball around them is itself σ-locally compact.
* `not_isCompact_inter_closedBall`: hence the complement `K` of `lcRegion X` is nowhere locally
  compact: `K ∩ closedBall x r` is not compact for `x ∈ K` and `r > 0`.

The proof of `sigmaLC_lcRegion` is our own reconstruction of the standard argument. The open
subspace `lcRegion X` is metrizable, hence paracompact; a locally finite open refinement `v` of
the cover by half-balls gives closures `closure (v y)`, each a closed subset of a σ-locally
compact ball, hence a countable union of sets `G y n`. For fixed `n` and `m` the family
`G y n ∩ innerPart W m`, where `innerPart W m` is the closed set of points at distance at least
`1 / (m + 1)` from the complement of `W`, is locally finite in the whole space, so its union is
closed and locally compact.

No source for this argument was read; the theorem is in the spirit of Hurewicz's classical
theorem that a Polish space which is not `σ`-compact contains a closed copy of the irrationals.
This file is part of the infrastructure for Morita's implication M(b) ⇒ M(c)
(`TopologyByExample.OpenProblems.Solutions.Morita.BImpliesC`), which yields M(c) (catalogue
problem TBE-OP-0066) from the proof of M(b) in
`TopologyByExample.OpenProblems.Solutions.Morita.ConjecturesBC`. Not claimed as new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology Metric

namespace TopologyByExample.Morita

/-- A topological space is σ-locally compact if it is covered by countably many closed subsets,
each locally compact in the subspace topology. -/
def IsSigmaLocallyCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n) ∧ LocallyCompactSpace (F n)) ∧ ⋃ n, F n = Set.univ

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- `F` is closed and each point of `F` has a neighbourhood `U` such that `F ∩ U` lies in a
compact set. -/
def IsLCSet (F : Set X) : Prop :=
  IsClosed F ∧ ∀ x ∈ F, ∃ U ∈ 𝓝 x, ∃ K, IsCompact K ∧ F ∩ U ⊆ K

/-- `S` is a countable union of closed locally compact sets. -/
def SigmaLC (S : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsLCSet (F n)) ∧ ⋃ n, F n = S

/-- Every point (not only points of `F`) has a neighbourhood `U` such that `F ∩ U` lies in a
compact set. -/
theorem IsLCSet.exists_nhds {F : Set X} (hF : IsLCSet F) (x : X) :
    ∃ U ∈ 𝓝 x, ∃ K, IsCompact K ∧ F ∩ U ⊆ K := by
  by_cases hx : x ∈ F
  · exact hF.2 x hx
  · exact ⟨Fᶜ, hF.1.isOpen_compl.mem_nhds hx, ∅, isCompact_empty, by simp⟩

/-- The empty set is closed and locally compact. -/
theorem isLCSet_empty : IsLCSet (∅ : Set X) := ⟨isClosed_empty, by simp⟩

/-- The intersection of a closed locally compact set with a closed set is closed and locally
compact. -/
theorem IsLCSet.inter_isClosed {F C : Set X} (hF : IsLCSet F) (hC : IsClosed C) :
    IsLCSet (F ∩ C) := by
  refine ⟨hF.1.inter hC, fun x hx => ?_⟩
  obtain ⟨U, hU, K, hK, hFK⟩ := hF.2 x hx.1
  exact ⟨U, hU, K, hK, fun y hy => hFK ⟨hy.1.1, hy.2⟩⟩

/-- In a Hausdorff space a compact set is closed and locally compact. -/
theorem IsCompact.isLCSet [T2Space X] {K : Set X} (hK : IsCompact K) : IsLCSet K :=
  ⟨hK.isClosed, fun _ _ => ⟨univ, univ_mem, K, hK, inter_subset_left⟩⟩

/-- In a Hausdorff space, `IsLCSet F` means that `F` is closed and locally compact. -/
theorem isLCSet_iff [T2Space X] {F : Set X} :
    IsLCSet F ↔ IsClosed F ∧ LocallyCompactSpace F := by
  constructor
  · rintro ⟨hc, hl⟩
    refine ⟨hc, ?_⟩
    have : WeaklyLocallyCompactSpace F := ⟨fun y => by
      obtain ⟨U, hU, K, hK, hFK⟩ := hl y y.property
      refine ⟨(↑) ⁻¹' K, ?_, mem_of_superset
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hU) fun z hz => hFK ⟨z.property, hz⟩⟩
      rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe]
      exact hK.inter_right hc⟩
    infer_instance
  · rintro ⟨hc, hl⟩
    refine ⟨hc, fun x hx => ?_⟩
    obtain ⟨C, hCc, hC⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : F)
    obtain ⟨U, hU, hUC⟩ := (mem_nhds_subtype F ⟨x, hx⟩ C).1 hC
    exact ⟨U, hU, (↑) '' C, hCc.image continuous_subtype_val,
      fun y hy => ⟨⟨y, hy.1⟩, hUC hy.2, rfl⟩⟩

/-- In a Hausdorff space, σ-local compactness of the space is `SigmaLC univ`. -/
theorem isSigmaLocallyCompact_iff [T2Space X] :
    IsSigmaLocallyCompact X ↔ SigmaLC (univ : Set X) := by
  simp only [IsSigmaLocallyCompact, SigmaLC, isLCSet_iff]

/-- A locally finite union of closed locally compact sets is closed and locally compact. -/
theorem LocallyFinite.isLCSet_iUnion {ι : Type*} {F : ι → Set X} (hf : LocallyFinite F)
    (hF : ∀ i, IsLCSet (F i)) : IsLCSet (⋃ i, F i) := by
  refine ⟨hf.isClosed_iUnion fun i => (hF i).1, fun x _ => ?_⟩
  obtain ⟨N, hN, hS⟩ := hf x
  choose U hU K hK hFK using fun i => (hF i).exists_nhds x
  refine ⟨N ∩ ⋂ i ∈ {i | (F i ∩ N).Nonempty}, U i,
    inter_mem hN ((biInter_mem hS).2 fun i _ => hU i),
    ⋃ i ∈ {i | (F i ∩ N).Nonempty}, K i, hS.isCompact_biUnion fun i _ => hK i, ?_⟩
  rintro y ⟨hy, hyN, hyU⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  have hi' : i ∈ {i | (F i ∩ N).Nonempty} := ⟨y, hi, hyN⟩
  exact mem_biUnion hi' (hFK i ⟨hi, mem_iInter₂.1 hyU i hi'⟩)

/-- The empty set is σ-locally compact. -/
theorem sigmaLC_empty : SigmaLC (∅ : Set X) :=
  ⟨fun _ => ∅, fun _ => isLCSet_empty, by simp⟩

/-- A closed locally compact set is σ-locally compact. -/
theorem IsLCSet.sigmaLC {F : Set X} (hF : IsLCSet F) : SigmaLC F :=
  ⟨fun _ => F, fun _ => hF, iUnion_const F⟩

/-- A countable union of σ-locally compact sets is σ-locally compact. -/
theorem SigmaLC.iUnion {ι : Type*} [Countable ι] {S : ι → Set X} (h : ∀ i, SigmaLC (S i)) :
    SigmaLC (⋃ i, S i) := by
  choose F hF hFS using h
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa using (sigmaLC_empty : SigmaLC (∅ : Set X))
  · obtain ⟨g, hg⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun n => F (g n).1 (g n).2, fun n => hF _ _, ?_⟩
    ext x
    simp only [mem_iUnion, ← hFS]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨_, _, hn⟩
    · rintro ⟨i, m, hm⟩
      obtain ⟨n, hn⟩ := hg (i, m)
      exact ⟨n, by rw [hn]; exact hm⟩

/-- A union of two σ-locally compact sets is σ-locally compact. -/
theorem SigmaLC.union {S T : Set X} (hS : SigmaLC S) (hT : SigmaLC T) : SigmaLC (S ∪ T) := by
  rw [union_eq_iUnion]
  exact SigmaLC.iUnion fun b => by cases b <;> assumption

/-- The intersection of a σ-locally compact set with a closed set is σ-locally compact. -/
theorem SigmaLC.inter_isClosed {S C : Set X} (h : SigmaLC S) (hC : IsClosed C) :
    SigmaLC (S ∩ C) := by
  obtain ⟨F, hF, rfl⟩ := h
  exact ⟨fun n => F n ∩ C, fun n => (hF n).inter_isClosed hC, by rw [iUnion_inter]⟩

/-- A closed subset of a σ-locally compact set is σ-locally compact. -/
theorem SigmaLC.mono_isClosed {S C : Set X} (h : SigmaLC S) (hC : IsClosed C) (hCS : C ⊆ S) :
    SigmaLC C := by
  simpa [inter_eq_right.2 hCS] using h.inter_isClosed hC

end Topological

section Metric

variable {X : Type*} [MetricSpace X]

/-- The closed set of points at distance at least `1 / (m + 1)` from the complement of `U`. -/
noncomputable def innerPart (U : Set X) (m : ℕ) : Set X :=
  (thickening (1 / ((m : ℝ) + 1)) Uᶜ)ᶜ

/-- `innerPart U m` is closed. -/
theorem isClosed_innerPart (U : Set X) (m : ℕ) : IsClosed (innerPart U m) :=
  isOpen_thickening.isClosed_compl

/-- `innerPart U m` is contained in `U`. -/
theorem innerPart_subset (U : Set X) (m : ℕ) : innerPart U m ⊆ U := fun x hx => by
  by_contra h
  exact hx (self_subset_thickening Nat.one_div_pos_of_nat _ h)

/-- An open set is the union of its inner parts. -/
theorem iUnion_innerPart {U : Set X} (hU : IsOpen U) : ⋃ m, innerPart U m = U := by
  refine Subset.antisymm (iUnion_subset fun m => innerPart_subset U m) fun x hx => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine mem_iUnion.2 ⟨m, fun h => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 h
  exact hz (hball (by rw [mem_ball, dist_comm]; exact hxz.trans hm))

/-- In a metric space, the intersection of a σ-locally compact set with an open set is
σ-locally compact. -/
theorem SigmaLC.inter_isOpen {S U : Set X} (h : SigmaLC S) (hU : IsOpen U) :
    SigmaLC (S ∩ U) := by
  rw [← iUnion_innerPart hU, inter_iUnion]
  exact SigmaLC.iUnion fun m => h.inter_isClosed (isClosed_innerPart U m)

variable (X) in
/-- The points of `X` around which some closed ball is σ-locally compact. -/
def lcRegion : Set X := {x | ∃ r > 0, SigmaLC (closedBall x r)}

/-- If the closed ball `closedBall x r` is σ-locally compact, the open ball `ball x r` lies in the
locally compact region. -/
theorem ball_subset_lcRegion {x : X} {r : ℝ} (h : SigmaLC (closedBall x r)) :
    ball x r ⊆ lcRegion X := fun y hy =>
  ⟨r - dist y x, sub_pos.2 hy,
    h.mono_isClosed isClosed_closedBall (closedBall_subset_closedBall' (by linarith))⟩

/-- The locally compact region is open. -/
theorem isOpen_lcRegion : IsOpen (lcRegion X) :=
  Metric.isOpen_iff.2 fun _ ⟨r, hr, h⟩ => ⟨r, hr, ball_subset_lcRegion h⟩

/-- The locally compact region of a metric space is σ-locally compact. -/
theorem sigmaLC_lcRegion : SigmaLC (lcRegion X) := by
  set W := lcRegion X with hW
  have hWo : IsOpen W := isOpen_lcRegion
  choose r hr hrW using fun y : W => (y.property : ∃ r > 0, SigmaLC (closedBall (y : X) r))
  choose F hF hFU using fun y : W =>
    (hrW y : ∃ F : ℕ → Set X, (∀ n, IsLCSet (F n)) ∧ ⋃ n, F n = closedBall (y : X) (r y))
  obtain ⟨v, -, hvU, hvlf, hvu⟩ := precise_refinement
    (fun y : W => ((↑) : W → X) ⁻¹' ball (y : X) (r y / 2))
    (fun y => isOpen_ball.preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => mem_iUnion.2 ⟨y, by simp [hr y]⟩)
  set A : W → Set X := fun y => closure (((↑) : W → X) '' v y) with hA
  have hAball : ∀ y, A y ⊆ closedBall (y : X) (r y / 2) := fun y =>
    (closure_mono ((image_mono (hvu y)).trans (image_preimage_subset _ _))).trans
      closure_ball_subset_closedBall
  have hAF : ∀ y, A y ⊆ ⋃ n, F y n := fun y => by
    rw [hFU y]
    exact (hAball y).trans (closedBall_subset_closedBall (half_le_self (hr y).le))
  have hAlf : ∀ x ∈ W, ∃ O ∈ 𝓝 x, {y | (A y ∩ O).Nonempty}.Finite := by
    intro x hx
    obtain ⟨N, hN, hNf⟩ := hvlf ⟨x, hx⟩
    obtain ⟨u, hu, huN⟩ := (mem_nhds_subtype W ⟨x, hx⟩ N).1 hN
    refine ⟨interior u, interior_mem_nhds.2 hu, hNf.subset ?_⟩
    rintro y hy
    obtain ⟨_, ⟨w, hwv, rfl⟩, hwu⟩ := (closure_inter_open_nonempty_iff isOpen_interior).1 hy
    exact ⟨w, hwv, huN (interior_subset hwu : (w : X) ∈ u)⟩
  have hlf : ∀ n m, LocallyFinite fun y => F y n ∩ A y ∩ innerPart W m := by
    intro n m x
    by_cases hx : x ∈ W
    · obtain ⟨O, hO, hOf⟩ := hAlf x hx
      exact ⟨O, hO, hOf.subset fun y ⟨z, hz, hzO⟩ => ⟨z, hz.1.2, hzO⟩⟩
    · refine ⟨(innerPart W m)ᶜ, (isClosed_innerPart W m).isOpen_compl.mem_nhds
        fun h => hx (innerPart_subset W m h), finite_empty.subset ?_⟩
      rintro y ⟨z, hz, hzc⟩
      exact hzc hz.2
  have hG : ∀ n m, IsLCSet (⋃ y, F y n ∩ A y ∩ innerPart W m) := fun n m =>
    LocallyFinite.isLCSet_iUnion (hlf n m) fun y =>
      ((hF y n).inter_isClosed isClosed_closure).inter_isClosed (isClosed_innerPart W m)
  have hEq : (⋃ p : ℕ × ℕ, ⋃ y, F y p.1 ∩ A y ∩ innerPart W p.2) = W := by
    refine Subset.antisymm (iUnion_subset fun p => iUnion_subset fun y =>
      inter_subset_right.trans (innerPart_subset W p.2)) fun x hx => ?_
    have hxv : (⟨x, hx⟩ : W) ∈ ⋃ y, v y := by rw [hvU]; trivial
    obtain ⟨y, hy⟩ := mem_iUnion.1 hxv
    have hxA : x ∈ A y := subset_closure ⟨_, hy, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAF y hxA)
    have hxm : x ∈ ⋃ m, innerPart W m := by rw [iUnion_innerPart hWo]; exact hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 hxm
    exact mem_iUnion.2 ⟨(n, m), mem_iUnion.2 ⟨y, ⟨hn, hxA⟩, hm⟩⟩
  rw [← hEq]
  exact SigmaLC.iUnion fun p => (hG p.1 p.2).sigmaLC

/-- The complement of the locally compact region is nowhere locally compact. -/
theorem not_isCompact_inter_closedBall {x : X} (hx : x ∉ lcRegion X) {r : ℝ} (hr : 0 < r) :
    ¬ IsCompact ((lcRegion X)ᶜ ∩ closedBall x r) := by
  intro hK
  apply hx
  refine ⟨r, hr, ?_⟩
  have : closedBall x r = ((lcRegion X)ᶜ ∩ closedBall x r) ∪ (lcRegion X ∩ closedBall x r) := by
    rw [← union_inter_distrib_right, compl_union_self, univ_inter]
  rw [this]
  exact (IsCompact.isLCSet hK).sigmaLC.union (sigmaLC_lcRegion.inter_isClosed isClosed_closedBall)

end Metric

end TopologyByExample.Morita
