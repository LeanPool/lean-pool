/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.KnasterKuratowskiFan
public import LeanPool.TopologyByExample.Theorems.UltrafilterHalfCorkscrew
public import LeanPool.TopologyByExample.Theorems.Separation
public import LeanPool.TopologyByExample.Spaces.SingleUltrafilter
public import LeanPool.TopologyByExample.Theorems.Disconnectedness

/-!
# A perfectly normal ultrafilter bridge

Countably many copies of the punctured Knaster–Kuratowski fan approach a single point along
a free ultrafilter. A clopen neighbourhood of that point contains the marked point of
ultrafilter-many copies, although the marked points form a closed discrete set.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology
open TopologyByExample.UltrafilterCorkscrew

namespace TopologyByExample.BiconnectedBridge

noncomputable section

/-- The parameter space of the punctured fan. -/
abbrev Z := KnasterKuratowski.params

/-- The foot of a fixed leg. -/
abbrev p : Z := KnasterKuratowski.baseParam

/-- A second point of the same leg. -/
def q : Z :=
  ⟨(KnasterKuratowski.someEndpoint, 1 / 4), KnasterKuratowski.someEndpoint_mem.1,
    ⟨by norm_num, by norm_num⟩, iff_of_true KnasterKuratowski.someEndpoint_mem ⟨1 / 4, by norm_num⟩⟩

/-- The two parameters differ in height. -/
theorem p_ne_q : p ≠ q := by
  intro h
  have := congrArg (fun x : Z ↦ x.val.2) h
  norm_num [p, KnasterKuratowski.baseParam, q] at this

/-- The only point over infinity is the foot of the fixed leg. -/
abbrev Space := {x : Z × UltrafilterNat // x.2 = .infty → x.1 = p}

/-- The point over infinity. -/
def neg : Space := ⟨(p, .infty), fun _ ↦ rfl⟩

/-- Inclusion of one copy of the punctured fan. -/
def slice (n : ℕ) (z : Z) : Space :=
  ⟨(z, .ofNat n), fun h ↦ (UltrafilterNat.ofNat_ne_infty n h).elim⟩

/-- The marked point of a finite row. -/
def topPt (n : ℕ) : Space := slice n q

/-- Marked points in distinct rows are distinct. -/
theorem topPt_injective : Function.Injective topPt := fun _ _ h ↦
  UltrafilterNat.ofNat_injective (congrArg (fun x : Space ↦ x.val.2) h)

/-- Every marked point lies in a finite row. -/
theorem topPt_ne_neg (n : ℕ) : topPt n ≠ neg := fun h ↦
  UltrafilterNat.ofNat_ne_infty n (congrArg (fun x : Space ↦ x.val.2) h)

/-- Including the base points of the rows embeds the single ultrafilter space. -/
def spine (t : UltrafilterNat) : Space := ⟨(p, t), fun _ ↦ rfl⟩

/-- The inclusion of the feet is continuous. -/
theorem continuous_spine : Continuous spine :=
  (continuous_const.prodMk continuous_id).subtype_mk _

/-- Projection onto the row coordinate is a continuous left inverse to the spine. -/
theorem isEmbedding_spine : IsEmbedding spine :=
  IsEmbedding.of_leftInverse (fun _ ↦ rfl) (continuous_snd.comp continuous_subtype_val)
    continuous_spine

/-- The inclusion of each row is continuous. -/
theorem continuous_slice (n : ℕ) : Continuous (slice n) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

/-- The finite row of index n. -/
def row (n : ℕ) : Set Space := (fun x : Space ↦ x.val.2) ⁻¹' {UltrafilterNat.ofNat n}

/-- Each finite row is clopen. -/
theorem isClopen_row (n : ℕ) : IsClopen (row n) :=
  (UltrafilterNat.isClopen_singleton_ofNat n).preimage (continuous_snd.comp continuous_subtype_val)

/-- A marked point lies on its own row alone. -/
@[simp] theorem topPt_mem_row (i n : ℕ) : topPt i ∈ row n ↔ i = n :=
  UltrafilterNat.ofNat_injective.eq_iff

/-- The lower endpoint belongs to no finite row. -/
@[simp] theorem neg_notMem_row (n : ℕ) : neg ∉ row n :=
  fun h ↦ UltrafilterNat.ofNat_ne_infty n h.symm

/-- Every point is the lower endpoint or belongs to a finite row. -/
theorem eq_neg_or_slice (x : Space) : x = neg ∨ ∃ n z, x = slice n z := by
  obtain ⟨⟨z,t⟩, h⟩ := x
  cases t with
  | infty => exact Or.inl (Subtype.ext (Prod.ext (h rfl) rfl))
  | ofNat n => exact Or.inr ⟨n, z, rfl⟩

/-- The whole set of marked points is the fibre above the parameter q. -/
theorem range_topPt : range topPt = (fun x : Space ↦ x.val.1) ⁻¹' {q} := by
  ext x
  rcases eq_neg_or_slice x with rfl | ⟨n,z,rfl⟩
  · exact iff_of_false (fun ⟨i,hi⟩ ↦ topPt_ne_neg i hi) p_ne_q
  · constructor
    · rintro ⟨i,hi⟩
      exact (congrArg (fun x : Space ↦ x.val.1) hi).symm
    · intro hz
      exact ⟨n, congrArg (slice n) (show z = q from hz).symm⟩

/-- Every set of marked points is closed. -/
theorem isClosed_topPts (D : Set ℕ) : IsClosed (topPt '' D) := by
  have hclosed : IsClosed (range topPt) := by
    rw [range_topPt]
    exact isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  have he : topPt '' D = range topPt \ ⋃ n ∈ Dᶜ, row n := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      refine ⟨mem_range_self i, ?_⟩
      simpa using hi
    · rintro ⟨⟨i,rfl⟩, h⟩
      exact ⟨i, by simpa using h, rfl⟩
  rw [he]
  exact hclosed.sdiff (isOpen_biUnion fun n _ ↦ (isClopen_row n).isOpen)

/-- Every subset of the lower endpoint and the upper endpoints is closed. -/
theorem isClosed_of_subset_ports {s : Set Space} (hs : s ⊆ insert neg (range topPt)) :
    IsClosed s := by
  classical
  have he : s = (s ∩ {neg}) ∪ topPt '' (topPt ⁻¹' s) := by
    rw [image_preimage_eq_inter_range]
    ext x
    specialize @hs x
    simp only [mem_insert_iff, mem_union, mem_inter_iff, mem_singleton_iff] at *
    tauto
  rw [he]
  exact ((finite_singleton neg).subset inter_subset_right).isClosed.union (isClosed_topPts _)

/-- Keep the lower point and all rows in the index set. -/
def keep (D : Set ℕ) : Set Space := (fun x : Space ↦ x.val.2) ⁻¹' UltrafilterNat.opt D

/-- The lower endpoint belongs to each retained subspace. -/
@[simp] theorem neg_mem_keep (D : Set ℕ) : neg ∈ keep D := trivial

/-- A finite row is retained exactly when its index is retained. -/
@[simp] theorem slice_mem_keep (D : Set ℕ) (n : ℕ) (z : Z) : slice n z ∈ keep D ↔ n ∈ D := Iff.rfl

/-- Keeping the rows indexed by an ultrafilter member gives a clopen subspace. -/
theorem isClopen_keep {D : Set ℕ} (hD : D ∈ freeU) : IsClopen (keep D) :=
  (UltrafilterNat.isClopen_opt hD).preimage (continuous_snd.comp continuous_subtype_val)

/-- On any ultrafilter-large collection of rows, a clopen neighbourhood of the lower point
contains ultrafilter-many marked points. -/
theorem mem_freeU_of_isClopen {D : Set ℕ} (hD : D ∈ freeU) {V : Set (keep D)}
    (hV : IsClopen V) (hneg : ⟨neg, neg_mem_keep D⟩ ∈ V) :
    {n | ∃ h : n ∈ D, (⟨topPt n, h⟩ : keep D) ∈ V} ∈ freeU := by
  have hopen : IsOpen ((↑) '' V : Set Space) :=
    (isClopen_keep hD).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hV.isOpen
  have hbase : neg ∈ ((↑) '' V : Set Space) := ⟨_, hneg, rfl⟩
  have htrace := UltrafilterNat.isOpen_iff.mp (hopen.preimage continuous_spine) hbase
  refine mem_of_superset htrace ?_
  rintro n ⟨x,hx,he⟩
  have hn : n ∈ D := show spine (.ofNat n) ∈ keep D from he ▸ x.property
  let f (z : Z) : keep D := ⟨slice n z, hn⟩
  have hf : Continuous f := (continuous_slice n).subtype_mk _
  have hp : f p ∈ V := by
    have h : f p = x := Subtype.ext he.symm
    rwa [h]
  exact ⟨hn, KnasterKuratowski.mem_of_isClopen (hV.preimage hf) (a := p) (b := q) rfl hp⟩

/-- The lower piece after removing the marked points on the retained rows. -/
def lower (D : Set ℕ) : Set Space := keep D \ topPt '' D

/-- The lower piece is open for ultrafilter-large index sets. -/
theorem isOpen_lower {D : Set ℕ} (hD : D ∈ freeU) : IsOpen (lower D) :=
  (isClopen_keep hD).isOpen.sdiff (isClosed_topPts D)

/-- The lower piece contains the lower endpoint. -/
@[simp] theorem neg_mem_lower (D : Set ℕ) : neg ∈ lower D :=
  ⟨trivial, fun ⟨i,_,hi⟩ ↦ topPt_ne_neg i hi⟩

/-- The lower piece contains no upper endpoint. -/
@[simp] theorem topPt_notMem_lower (D : Set ℕ) (n : ℕ) : topPt n ∉ lower D :=
  fun hn ↦ hn.2 ⟨n, hn.1, rfl⟩

/-- The union of the other finite rows is open. -/
theorem isOpen_outside_rows (D : Set ℕ) : IsOpen (⋃ n ∈ Dᶜ, row n) :=
  isOpen_biUnion fun n _ ↦ (isClopen_row n).isOpen

/-- The lower piece and remaining full rows cover the complement of the removed marks. -/
theorem lower_union_rows (D : Set ℕ) : lower D ∪ (⋃ n ∈ Dᶜ, row n) = (topPt '' D)ᶜ := by
  have h : (⋃ n ∈ Dᶜ, row n) = (keep D)ᶜ := by
    ext x
    rcases eq_neg_or_slice x with rfl | ⟨n,z,rfl⟩
    · simp
    · simp [row, slice, keep, UltrafilterNat.ofNat_injective.eq_iff]
  rw [h]
  ext x
  have hx : x ∈ topPt '' D → x ∈ keep D := by
    rintro ⟨n, hn, rfl⟩
    exact hn
  change (x ∈ keep D ∧ x ∉ topPt '' D ∨ x ∉ keep D) ↔ x ∉ topPt '' D
  tauto

instance : TotallyDisconnectedSpace Space := by
  let : TotallySeparatedSpace UltrafilterNat :=
    totallySeparatedSpace_iff_exists_isClopen.mpr fun x y h ↦ by
      obtain ⟨s,hs,hx,hsub⟩ := UltrafilterNat.exists_isClopen_subset isOpen_compl_singleton
        (mem_compl_singleton_iff.mpr h)
      exact ⟨s, hs, hx, fun hy ↦ hsub hy rfl⟩
  infer_instance

instance : HereditarilyLindelofSpace Space := by
  refine ⟨fun s _ ↦ ?_⟩
  have he : s = (s ∩ {neg}) ∪ (⋃ n, slice n '' (slice n ⁻¹' s)) := by
    ext x
    constructor
    · intro hx
      rcases eq_neg_or_slice x with rfl | ⟨n,z,rfl⟩
      · exact Or.inl ⟨hx,rfl⟩
      · exact Or.inr (mem_iUnion.mpr ⟨n, z, hx, rfl⟩)
    · rintro (h | h)
      · exact h.1
      · obtain ⟨n,z,hz,rfl⟩ := mem_iUnion.mp h
        exact hz
  rw [he]
  exact ((finite_singleton neg).subset inter_subset_right).isLindelof.union
    (isLindelof_iUnion fun n ↦ (HereditarilyLindelofSpace.isLindelof _).image (continuous_slice n))

instance : PerfectlyNormalSpace Space :=
  perfectlyNormalSpace_of_regularSpace_of_hereditarilyLindelofSpace

/-- The image of a slice is a finite row. -/
theorem range_slice (n : ℕ) : range (slice n) = row n := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact rfl
  · intro hx
    exact ⟨x.val.1, Subtype.ext (Prod.ext rfl (show x.val.2 = .ofNat n from hx).symm)⟩

/-- Each copy of the punctured fan is openly embedded. -/
theorem isOpenEmbedding_slice (n : ℕ) : IsOpenEmbedding (slice n) :=
  ⟨IsEmbedding.of_leftInverse (fun _ ↦ rfl) (continuous_fst.comp continuous_subtype_val)
      (continuous_slice n),
    range_slice n ▸ (isClopen_row n).isOpen⟩

/-- The embedded ultrafilter space obstructs first countability of the bridge. -/
theorem not_firstCountableTopology : ¬ FirstCountableTopology Space := by
  intro _
  let : FirstCountableTopology UltrafilterNat := isEmbedding_spine.firstCountableTopology
  let f : SingleUltrafilter freeU → UltrafilterNat :=
    fun x ↦ (SingleUltrafilter.equivOption freeU x).elim .infty .ofNat
  let g : UltrafilterNat → SingleUltrafilter freeU
    | .infty => SingleUltrafilter.point freeU
    | .ofNat n => SingleUltrafilter.nat freeU n
  have hf : Continuous f := continuous_def.mpr fun s hs ↦
    SingleUltrafilter.isOpen_iff.mpr (UltrafilterNat.isOpen_iff.mp hs)
  have hg : Continuous g := continuous_def.mpr fun s hs ↦
    UltrafilterNat.isOpen_iff.mpr (SingleUltrafilter.isOpen_iff.mp hs)
  have hi : IsEmbedding f := IsEmbedding.of_leftInverse (fun x ↦ by cases x <;> rfl) hg hf
  let : FirstCountableTopology (SingleUltrafilter freeU) := hi.firstCountableTopology
  let : T1Space (SingleUltrafilter freeU) := hi.t1Space
  let : AnticompactSpace (SingleUltrafilter freeU) := SingleUltrafilter.anticompactSpace
  let : SequentiallyDiscreteSpace (SingleUltrafilter freeU) :=
    AnticompactSpace.sequentiallyDiscreteSpace
  let : DiscreteTopology (SingleUltrafilter freeU) := SequentiallyDiscreteSpace.discreteTopology
  exact SingleUltrafilter.not_isOpen_singleton_point
    (isOpen_discrete ({SingleUltrafilter.point freeU} : Set (SingleUltrafilter freeU)))

end

end TopologyByExample.BiconnectedBridge
