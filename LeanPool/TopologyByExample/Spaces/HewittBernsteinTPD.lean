/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BernsteinTPDCorkscrew
public import LeanPool.TopologyByExample.Spaces.HewittBands

/-!
# Hewitt's condensed Bernstein totally path-disconnected corkscrew

We apply Hewitt's condensation construction to the Bernstein totally path-disconnected corkscrew
`TopologyByExample.BernsteinTPDCorkscrew.Space`. Each copy in a continuum-indexed family of
corkscrews has its two ideal ends attached to an ordered pair of ordinary points via an attachment
map `attach : ℝ → Point × Point`, and the space of ordinary points carries the final topology for
the resulting corkscrew maps.

When `attach` is a bijection `pairs : ℝ ≃ Point × Point`, the resulting space
`TopologyByExample.HewittBernsteinTPD.Space` is regular, Hausdorff, strongly connected, locally
connected, totally path disconnected, and countably metacompact.

We factor the topology, regularity, local connectedness, closed band embeddings, countable
metacompactness (both of the full space and of the complement of a chosen interior point `basePt`),
and total path disconnectedness over an arbitrary attachment map `attach` so that the K-modified
and split-origin variants can reuse the construction directly.

This file was written by Gemini (Google's AI model), adapting the condensation framework of
`HewittCondensedCorkscrew`, `HewittCondensedBernsteinNiemytzki`, and `HewittCondensedLongPlank`,
working under the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal unitInterval

namespace TopologyByExample.HewittBernsteinTPD

open DoubleJones
open BernsteinTPDCorkscrew (Level toPlane axis ofCarrier gluing slot_of_pos_snd)

/-- Ordinary points in the continuum-indexed family of Bernstein TPD corkscrews. -/
@[ext]
structure Point where
  /-- Index of the corkscrew containing the point before attachment. -/
  index : ℝ
  /-- Normalized level in the corkscrew. -/
  level : ℤ
  /-- Level-space coordinate. -/
  coord : Level

/-- The underlying set of ordinary points has the cardinality of the continuum. -/
theorem cardinal_point : #Point = 𝔠 := by
  let e : Point ≃ ℝ × ℤ × Level :=
    ⟨fun x ↦ (x.index, x.level, x.coord), fun x ↦ ⟨x.1, x.2.1, x.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.mk_real, Cardinal.mk_int,
    BernsteinTPDCorkscrew.cardinal_level]
  simp only [Cardinal.lift_uzero]
  rw [Cardinal.mul_eq_right Cardinal.aleph0_le_continuum Cardinal.aleph0_le_continuum
      Cardinal.aleph0_ne_zero,
    Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]

/-- The ordinary representative of a point in its own Bernstein TPD corkscrew. -/
def ordinary (x : Point) : BernsteinTPDCorkscrew.Space :=
  .point x.level x.coord

/-- Ordinary points equipped with the Hewitt condensation topology for an attachment map. -/
@[ext]
structure Condensed (attach : ℝ → Point × Point) where
  /-- The underlying ordinary point. -/
  toPoint : Point

/-! ### Chosen interior basepoint in `BernsteinPlane.carrier ∩ {y > 1}` -/

/-- There exists a plane point in `BernsteinPlane.carrier` with second coordinate strictly above
`1`. -/
theorem exists_basePlane :
    ∃ q : ℝ × ℝ, 1 < q.2 ∧ q ∈ BernsteinPlane.carrier :=
  BernsteinPlane.dense_carrier.inter_open_nonempty {q : ℝ × ℝ | 1 < q.2}
    (isOpen_lt continuous_const continuous_snd) ⟨(0, 2), by norm_num⟩

/-- A fixed plane point in `BernsteinPlane.carrier` with second coordinate strictly above `1`. -/
def basePlane : ℝ × ℝ := exists_basePlane.choose

/-- `basePlane` has second coordinate strictly greater than `1`. -/
theorem one_lt_basePlane_snd : 1 < basePlane.2 := exists_basePlane.choose_spec.1

/-- `basePlane` lies in `BernsteinPlane.carrier`. -/
theorem basePlane_mem_carrier : basePlane ∈ BernsteinPlane.carrier :=
  exists_basePlane.choose_spec.2

/-- The chosen interior point of `Level` over `basePlane`. -/
def baseLevel : Level :=
  ofCarrier (by linarith [one_lt_basePlane_snd]) basePlane_mem_carrier

@[simp]
theorem toPlane_baseLevel : toPlane baseLevel = basePlane :=
  BernsteinTPDCorkscrew.toPlane_ofCarrier _ _

/-- The chosen interior ordinary point `(0, 0, baseLevel)` in level `0` of copy `0`. -/
def basePt : Point := ⟨0, 0, baseLevel⟩

section Generic

variable {attach : ℝ → Point × Point}

/-- The map from the `i`-th Bernstein TPD corkscrew into `Condensed attach`, attaching its two
ends to `attach i`. -/
def copy (attach : ℝ → Point × Point) (i : ℝ) :
    BernsteinTPDCorkscrew.Space → Condensed attach
  | .neg => ⟨(attach i).2⟩
  | .pos => ⟨(attach i).1⟩
  | .point k y => ⟨⟨i, k, y⟩⟩

@[simp]
theorem copy_ordinary (x : Condensed attach) :
    copy attach x.toPoint.index (ordinary x.toPoint) = x := rfl

instance : TopologicalSpace (Condensed attach) where
  IsOpen s := ∀ i, IsOpen (copy attach i ⁻¹' s)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ h k i := (h i).inter (k i)
  isOpen_sUnion S h i := by rw [preimage_sUnion]; exact isOpen_biUnion fun s hs ↦ h s hs i

instance : Nonempty (Condensed attach) := ⟨⟨⟨0, 0, axis 0⟩⟩⟩

instance : Nontrivial (Condensed attach) :=
  ⟨⟨⟨⟨0, 0, axis 0⟩⟩, ⟨⟨0, 1, axis 0⟩⟩,
    fun h ↦ (by norm_num : (0 : ℤ) ≠ 1) (congrArg (fun x ↦ x.toPoint.level) h)⟩⟩

/-- Open sets are determined by their preimages on the individual corkscrews. -/
theorem isOpen_iff {s : Set (Condensed attach)} :
    IsOpen s ↔ ∀ i, IsOpen (copy attach i ⁻¹' s) := Iff.rfl

/-- Closed sets are determined by their preimages on the individual corkscrews. -/
theorem isClosed_iff {s : Set (Condensed attach)} :
    IsClosed s ↔ ∀ i, IsClosed (copy attach i ⁻¹' s) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

/-- Each corkscrew maps continuously into the condensed space. -/
theorem continuous_copy (i : ℝ) : Continuous (copy attach i) :=
  continuous_def.mpr fun _ hs ↦ isOpen_iff.mp hs i

/-- Every singleton has finite preimage in each corkscrew, so the condensed space is T₁. -/
instance : T1Space (Condensed attach) := by
  constructor
  intro x
  apply isClosed_iff.mpr
  intro i
  apply Set.Finite.isClosed
  apply (show ({ordinary x.toPoint, DoubleJones.Space.neg, .pos} :
      Set BernsteinTPDCorkscrew.Space).Finite by simp).subset
  rintro (_ | _ | ⟨k, y⟩) h
  · simp
  · simp
  · change Condensed.mk ⟨i, k, y⟩ = x at h
    exact Or.inl (congrArg (fun z : Condensed attach ↦ ordinary z.toPoint) h)

/-! ### Neighbourhood growth and regularity -/

/-- One of the two ideal ends of the Bernstein TPD corkscrew before attachment. -/
def tip : Bool → BernsteinTPDCorkscrew.Space
  | false => .neg
  | true => .pos

private theorem tip_injective : Function.Injective tip := by
  rintro (_ | _) (_ | _) h <;> first | rfl | cases h

/-- The ordinary point to which the indicated end of the `i`-th corkscrew is attached. -/
def anchor (attach : ℝ → Point × Point) (i : ℝ) (b : Bool) : Condensed attach :=
  copy attach i (tip b)

/-- Ordinary points reached by starting with a seed in each corkscrew and successively adding
specified end neighbourhoods of every attached corkscrew. -/
inductive Reached (attach : ℝ → Point × Point)
    (S : ℝ → Set BernsteinTPDCorkscrew.Space)
    (T : ℝ → Bool → Set BernsteinTPDCorkscrew.Space) : Condensed attach → Prop
  | seed (x : Condensed attach) (hx : ordinary x.toPoint ∈ S x.toPoint.index) :
      Reached attach S T x
  | child (x : Condensed attach) (b : Bool)
      (hp : Reached attach S T (anchor attach x.toPoint.index b))
      (ht : ordinary x.toPoint ∈ T x.toPoint.index b) :
      Reached attach S T x

/-- The set of points reached after finitely many attachment steps. -/
def grow (attach : ℝ → Point × Point)
    (S : ℝ → Set BernsteinTPDCorkscrew.Space)
    (T : ℝ → Bool → Set BernsteinTPDCorkscrew.Space) : Set (Condensed attach) :=
  {x | Reached attach S T x}

variable {S S' : ℝ → Set BernsteinTPDCorkscrew.Space}
variable {T T' : ℝ → Bool → Set BernsteinTPDCorkscrew.Space}

/-- A set containing the seeds and closed under the attachment steps contains all reached
points. -/
theorem grow_subset {U : Set (Condensed attach)}
    (hs : ∀ x : Condensed attach, ordinary x.toPoint ∈ S x.toPoint.index → x ∈ U)
    (ht : ∀ (x : Condensed attach) (b : Bool), anchor attach x.toPoint.index b ∈ U →
      ordinary x.toPoint ∈ T x.toPoint.index b → x ∈ U) :
    grow attach S T ⊆ U := by
  intro x hx
  change Reached attach S T x at hx
  induction hx with
  | seed x h => exact hs x h
  | child x b _ h ih => exact ht x b ih h

/-- Increasing the seeds or attachment neighbourhoods enlarges `grow`. -/
theorem grow_mono (hs : ∀ i, S i ⊆ S' i) (ht : ∀ i b, T i b ⊆ T' i b) :
    grow attach S T ⊆ grow attach S' T' :=
  grow_subset (fun x h ↦ .seed x (hs _ h)) (fun x b h h' ↦ .child x b h (ht _ _ h'))

/-- On a single corkscrew, the preimage of `grow` consists of its seed and the neighbourhoods of
those ends whose attached points are reached. -/
theorem preimage_grow (hs : ∀ i b, tip b ∉ S i)
    (ht : ∀ i b c, tip c ∈ T i b ↔ c = b) (i : ℝ) :
    copy attach i ⁻¹' grow attach S T =
      S i ∪ ⋃ b, ⋃ (_ : anchor attach i b ∈ grow attach S T), T i b := by
  have htip (b : Bool) : tip b ∈ copy attach i ⁻¹' grow attach S T ↔
      tip b ∈ S i ∪ ⋃ c, ⋃ (_ : anchor attach i c ∈ grow attach S T), T i c := by
    constructor
    · intro h
      exact Or.inr (mem_iUnion₂.mpr ⟨b, h, (ht i b b).mpr rfl⟩)
    · rintro (h | h)
      · exact (hs i b h).elim
      · obtain ⟨c, hc, hbc⟩ := mem_iUnion₂.mp h
        exact (ht i c b).mp hbc ▸ hc
  ext t
  cases t with
  | neg => exact htip false
  | pos => exact htip true
  | point k y =>
    constructor
    · intro hx
      cases (show Reached attach S T ⟨⟨i, k, y⟩⟩ from hx) with
      | seed _ h => exact Or.inl h
      | child _ b h ht => exact Or.inr (mem_iUnion₂.mpr ⟨b, h, ht⟩)
    · rintro (h | h)
      · exact Reached.seed _ h
      · obtain ⟨b, hb, ht⟩ := mem_iUnion₂.mp h
        exact Reached.child _ b hb ht

/-- Open seeds and open end neighbourhoods produce an open set in `Condensed attach`. -/
theorem isOpen_grow (hs : ∀ i b, tip b ∉ S i) (ht : ∀ i b c, tip c ∈ T i b ↔ c = b)
    (ho : ∀ i, IsOpen (S i)) (hTo : ∀ i b, IsOpen (T i b)) : IsOpen (grow attach S T) := by
  apply isOpen_iff.mpr
  intro i
  rw [preimage_grow hs ht]
  exact (ho i).union (isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hTo i b)

/-- Closed seeds and closed end neighbourhoods produce a closed set in `Condensed attach`. -/
theorem isClosed_grow (hs : ∀ i b, tip b ∉ S i) (ht : ∀ i b c, tip c ∈ T i b ↔ c = b)
    (hc : ∀ i, IsClosed (S i)) (hTc : ∀ i b, IsClosed (T i b)) : IsClosed (grow attach S T) := by
  apply isClosed_iff.mpr
  intro i
  rw [preimage_grow hs ht]
  exact (hc i).union (isClosed_iUnion_of_finite fun b ↦
    isClosed_iUnion_of_finite fun _ ↦ hTc i b)

/-- Every condensed Bernstein TPD corkscrew is regular. -/
instance : RegularSpace (Condensed attach) := by
  classical
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro x W hW
  obtain ⟨U, hUW, hu, hx⟩ := mem_nhds_iff.mp hW
  let P := copy attach x.toPoint.index ⁻¹' U \ {tip false, tip true}
  have hP : IsOpen P := ((isOpen_iff.mp hu) _).sdiff
    (show ({tip false, tip true} : Set _).Finite by simp).isClosed
  have hxP : ordinary x.toPoint ∈ P := ⟨hx, by simp [ordinary, tip]⟩
  obtain ⟨V, ⟨hxV, hv⟩, hVP⟩ := (hasBasis_opens_closure _).mem_iff.mp (hP.mem_nhds hxP)
  let S (i : ℝ) := if i = x.toPoint.index then V else ∅
  let C (i : ℝ) := closure (S i)
  have hs i : IsOpen (S i) := by dsimp [S]; split <;> simp [hv]
  have hC i : C i ⊆ copy attach i ⁻¹' U \ {tip false, tip true} := by
    by_cases hi : i = x.toPoint.index
    · subst i; simpa [C, S] using hVP
    · simp [C, S, hi]
  let bound (i : ℝ) (b : Bool) := {tip (!b)}ᶜ ∩
    (if anchor attach i b ∈ U then copy attach i ⁻¹' U else univ)
  have hbound i b : bound i b ∈ 𝓝 (tip b) := by
    have hd : tip b ≠ tip (!b) := fun h ↦ by cases b <;> cases tip_injective h
    refine inter_mem (isOpen_compl_singleton.mem_nhds hd) ?_
    by_cases hb : anchor attach i b ∈ U
    · simpa [hb] using ((isOpen_iff.mp hu) i).mem_nhds hb
    · simp [hb]
  choose T hT hTb using fun i b ↦ (hasBasis_opens_closure _).mem_iff.mp (hbound i b)
  have htc (i : ℝ) (b c : Bool) : tip c ∈ closure (T i b) ↔ c = b := by
    constructor
    · intro h
      have hne := (hTb i b h).1
      cases b <;> cases c <;> first | rfl | exact (hne rfl).elim
    · rintro rfl
      exact subset_closure (hT i c).1
  have hto i b c : tip c ∈ T i b ↔ c = b :=
    ⟨fun h ↦ (htc i b c).mp (subset_closure h), fun h ↦ h ▸ (hT i b).1⟩
  have htip i b : tip b ∉ C i := fun h ↦ (hC i h).2 (by cases b <;> simp)
  have hcl : IsClosed (grow attach C (fun i b ↦ closure (T i b))) :=
    isClosed_grow htip htc (fun _ ↦ isClosed_closure) (fun _ _ ↦ isClosed_closure)
  have hop : IsOpen (grow attach S T) :=
    isOpen_grow (fun i b h ↦ htip i b (subset_closure h)) hto hs (fun i b ↦ (hT i b).2)
  have hxin : x ∈ grow attach S T := Reached.seed _ (by simpa [S] using hxV)
  refine ⟨_, mem_of_superset (hop.mem_nhds hxin)
    (grow_mono (fun _ ↦ subset_closure) (fun _ _ ↦ subset_closure)), hcl, ?_⟩
  apply Subset.trans _ hUW
  apply grow_subset (fun y h ↦ (hC y.toPoint.index h).1)
  intro y b hb hy
  simpa only [hb, ↓reduceIte, mem_preimage, copy_ordinary] using (hTb y.toPoint.index b hy).2

/-! ### Local connectedness -/

/-- Every condensed Bernstein TPD corkscrew is locally connected, since each corkscrew copy is
locally connected and the topology is final for the copy maps. -/
instance : LocallyConnectedSpace (Condensed attach) := by
  have : LocallyConnectedSpace BernsteinTPDCorkscrew.Space :=
    BernsteinTPDCorkscrew.locallyConnectedSpace
  apply locallyConnectedSpace_iff_connectedComponentIn_open.mpr
  intro U hU x _
  apply isOpen_iff.mpr
  intro i
  rw [(continuous_copy i).continuousOn.preimage_connectedComponentIn x]
  exact isOpen_biUnion fun _ _ ↦ (hU.preimage (continuous_copy i)).connectedComponentIn

/-! ### Closed embeddings, bands, and countable metacompactness -/

/-- Each corkscrew map is closed. -/
theorem isClosedMap_copy (i : ℝ) : IsClosedMap (copy attach i) := by
  classical
  intro C hC
  apply isClosed_iff.mpr
  intro j
  let E := copy attach j ⁻¹' (copy attach i '' C)
  let B := if j = i then C else ∅
  have hBE : B ⊆ E := by
    by_cases h : j = i
    · subst j
      change (if i = i then C else ∅) ⊆ copy attach i ⁻¹' (copy attach i '' C)
      simp only [↓reduceIte]
      exact fun _ hx ↦ mem_image_of_mem (copy attach i) hx
    · simp [B, h]
  have hb : IsClosed B := by dsimp [B]; split <;> simp [hC]
  have hf : (E \ B).Finite := by
    apply (show ({DoubleJones.Space.neg, .pos,
        ordinary (copy attach i .neg).toPoint,
        ordinary (copy attach i .pos).toPoint} :
        Set BernsteinTPDCorkscrew.Space).Finite by simp).subset
    rintro (_ | _ | ⟨k, y⟩) hx
    · simp
    · simp
    · obtain ⟨u, hu, he⟩ := hx.1
      cases u with
      | neg =>
        exact Or.inr (Or.inr (Or.inl
          (congrArg (fun z : Condensed attach ↦ ordinary z.toPoint) he).symm))
      | pos =>
        exact Or.inr (Or.inr (Or.inr
          (congrArg (fun z : Condensed attach ↦ ordinary z.toPoint) he).symm))
      | point l z =>
        change Condensed.mk ⟨i, l, z⟩ = Condensed.mk ⟨j, k, y⟩ at he
        cases he
        exact (hx.2 (by simpa [B] using hu)).elim
  change IsClosed E
  simpa only [union_sdiff_cancel hBE] using hb.union hf.isClosed

/-- Each level of a corkscrew embeds as a closed copy of `Level`. -/
theorem closedEmbedding_chart (i : ℝ) (n : ℤ) :
    IsClosedEmbedding (copy attach i ∘ gluing.chart n) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((continuous_copy i).comp (gluing.continuous_chart n)) _
    ((isClosedMap_copy i).comp (gluing.closedEmbedding_chart n).isClosedMap)
  exact fun _ _ h ↦ congrArg (fun x : Condensed attach ↦ x.toPoint.coord) h

/-- The disjoint union of level `n` across all corkscrews. -/
def bandMap (attach : ℝ → Point × Point) (n : ℤ)
    (x : Σ _ : ℝ, Level) : Condensed attach :=
  copy attach x.1 (gluing.chart n x.2)

/-- Each band is a closed embedded copy of the topological disjoint sum `Σ _ : ℝ, Level`. -/
theorem closedEmbedding_bandMap (n : ℤ) : IsClosedEmbedding (bandMap attach n) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_sigma fun i ↦ (closedEmbedding_chart i n).continuous)
  · rintro ⟨i, y⟩ ⟨j, z⟩ h
    exact Sigma.ext (congrArg (fun x : Condensed attach ↦ x.toPoint.index) h)
      (heq_of_eq (congrArg (fun x : Condensed attach ↦ x.toPoint.coord) h))
  · intro C hC
    apply isClosed_iff.mpr
    intro i
    let B := gluing.chart n '' ((@Sigma.mk ℝ (fun _ ↦ Level) i) ⁻¹' C)
    let F := copy attach i ⁻¹' (bandMap attach n '' C)
    have hb : IsClosed B := (gluing.closedEmbedding_chart n).isClosedMap _
      (hC.preimage continuous_sigmaMk)
    have hbf : B ⊆ F := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨i, y⟩, hy, rfl⟩
    have hf : (F \ B).Finite := by
      apply (show ({DoubleJones.Space.neg, .pos} :
          Set BernsteinTPDCorkscrew.Space).Finite by simp).subset
      rintro (_ | _ | ⟨k, y⟩) hx
      · simp
      · simp
      · obtain ⟨⟨j, z⟩, hz, he⟩ := hx.1
        change Condensed.mk ⟨j, gluing.slot n z, z⟩ = Condensed.mk ⟨i, k, y⟩ at he
        cases he
        exact (hx.2 ⟨_, hz, rfl⟩).elim
    change IsClosed F
    simpa only [union_sdiff_cancel hbf] using hb.union hf.isClosed

/-- The integer bands cover the condensed space. -/
theorem iUnion_band : ⋃ n, range (bandMap attach n) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨t, ht⟩ := gluing.surjective_quotient (ordinary x.toPoint)
  cases t with
  | neg => contradiction
  | pos => contradiction
  | layer n y =>
    exact mem_iUnion.mpr ⟨n, ⟨x.toPoint.index, y⟩, congrArg (copy attach x.toPoint.index) ht⟩

/-- Every condensed Bernstein TPD corkscrew is countably metacompact. -/
theorem countablyMetacompactSpace_condensed : CountablyMetacompactSpace (Condensed attach) := by
  let e := Equiv.intEquivNat.symm
  refine countablyMetacompactSpace_of_countable_closed_cover
    (fun k ↦ range (bandMap attach (e k)))
    (fun k ↦ (closedEmbedding_bandMap _).isClosed_range) ?_ (fun k ↦ ?_)
  · exact (e.surjective.iUnion_comp (g := fun n ↦ range (bandMap attach n))).trans iUnion_band
  · exact (Homeomorph.countablyMetacompactSpace_iff
      (closedEmbedding_bandMap _).isEmbedding.toHomeomorph).mp
        (countablyMetacompactSpace_sigma fun _ ↦
          BernsteinTPDCorkscrew.countablyMetacompactSpace_level)

/-- Removing the single interior point `basePt` preserves countable metacompactness. -/
theorem countablyMetacompactSpace_compl_basePt :
    CountablyMetacompactSpace {x : Condensed attach // x ≠ ⟨basePt⟩} := by
  let X' := {x : Condensed attach // x ≠ ⟨basePt⟩}
  let ι := {n : ℤ // n ≠ 0} ⊕ Unit ⊕ ℕ
  let _ : Countable ι := inferInstance
  have hslot_base (n : ℤ) : gluing.slot n baseLevel = n :=
    slot_of_pos_snd n (by rw [toPlane_baseLevel]; linarith [one_lt_basePlane_snd])
  let piece : ι → Set X'
    | .inl n => Subtype.val ⁻¹' range (bandMap attach n.val)
    | .inr (.inl ()) =>
        Subtype.val ⁻¹' (bandMap attach 0 '' {z : Σ _ : ℝ, Level | z.1 ≠ 0})
    | .inr (.inr k) =>
        Subtype.val ⁻¹' ((copy attach 0 ∘ gluing.chart 0) ''
          {p : Level | 1 / ((k : ℝ) + 1) ≤ dist (toPlane p) basePlane})
  have hpiece_closed : ∀ j : ι, IsClosed (piece j) := by
    rintro (n | ⟨⟩ | k)
    · exact (closedEmbedding_bandMap n.val).isClosed_range.preimage continuous_subtype_val
    · have hcl : IsClosed ({z : Σ _ : ℝ, Level | z.1 ≠ 0}) := by
        rw [isClosed_sigma_iff]
        intro i
        by_cases hi : i = 0
        · simp [hi]
        · simp [hi]
      exact ((closedEmbedding_bandMap 0).isClosedMap _ hcl).preimage continuous_subtype_val
    · have hcl : IsClosed {p : Level | 1 / ((k : ℝ) + 1) ≤ dist (toPlane p) basePlane} :=
        isClosed_le continuous_const
          (BernsteinTPDCorkscrew.continuous_toPlane.dist continuous_const)
      exact ((closedEmbedding_chart 0 0).isClosedMap _ hcl).preimage continuous_subtype_val
  have hpiece_cover : ⋃ j : ι, piece j = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, ⟨i, p⟩, hxp⟩ := mem_iUnion.mp (iUnion_band (attach := attach) ▸ mem_univ x.val)
    by_cases hn : n = 0
    · subst hn
      by_cases hi : i = 0
      · subst hi
        have hpne : p ≠ baseLevel := by
          intro hpeq
          apply x.property
          rw [← hxp, hpeq]
          change Condensed.mk ⟨0, gluing.slot 0 baseLevel, baseLevel⟩ = ⟨basePt⟩
          rw [hslot_base]
          rfl
        have hpos : 0 < dist (toPlane p) basePlane := by
          rw [dist_pos]
          intro hdeq
          apply hpne
          exact BernsteinTPDCorkscrew.toPlane_injective (hdeq.trans toPlane_baseLevel.symm)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        exact mem_iUnion.mpr ⟨.inr (.inr k), ⟨p, hk.le, hxp⟩⟩
      · exact mem_iUnion.mpr ⟨.inr (.inl ()), ⟨⟨i, p⟩, hi, hxp⟩⟩
    · exact mem_iUnion.mpr ⟨.inl ⟨n, hn⟩, ⟨⟨i, p⟩, hxp⟩⟩
  have hpiece_cm : ∀ j : ι, CountablyMetacompactSpace (piece j) := by
    rintro (n | ⟨⟩ | k)
    · have hne (z : Σ _ : ℝ, Level) : bandMap attach n.val z ≠ ⟨basePt⟩ := by
        intro heq
        have hcoord : z.2 = baseLevel :=
          congrArg (fun x : Condensed attach ↦ x.toPoint.coord) heq
        have hlev : gluing.slot n.val z.2 = 0 :=
          congrArg (fun x : Condensed attach ↦ x.toPoint.level) heq
        rw [hcoord, hslot_base] at hlev
        exact n.property hlev
      let f : (Σ _ : ℝ, Level) → X' := fun z ↦ ⟨bandMap attach n.val z, hne z⟩
      have hf_emb : IsEmbedding f :=
        IsEmbedding.of_comp
          ((closedEmbedding_bandMap n.val).continuous.subtype_mk hne)
          continuous_subtype_val (closedEmbedding_bandMap n.val).isEmbedding
      have hrange : range f = piece (.inl n) := by
        ext ⟨x, hx⟩
        constructor
        · rintro ⟨z, hz⟩
          exact ⟨z, congrArg Subtype.val hz⟩
        · rintro ⟨z, hz⟩
          exact ⟨z, Subtype.ext hz⟩
      rw [← hrange]
      exact (Homeomorph.countablyMetacompactSpace_iff hf_emb.toHomeomorph).mp
        (countablyMetacompactSpace_sigma fun _ ↦
          BernsteinTPDCorkscrew.countablyMetacompactSpace_level)
    · have hne (z : Σ _ : {i : ℝ // i ≠ 0}, Level) :
          bandMap attach 0 ⟨z.1.val, z.2⟩ ≠ ⟨basePt⟩ := fun heq ↦
        z.1.property (congrArg (fun x : Condensed attach ↦ x.toPoint.index) heq)
      let g : (Σ _ : {i : ℝ // i ≠ 0}, Level) → (Σ _ : ℝ, Level) :=
        fun z ↦ ⟨z.1.val, z.2⟩
      have hg_emb : IsEmbedding g := by
        refine IsEmbedding.mk ?_ ?_
        · refine IsInducing.mk ?_
          ext s
          rw [isOpen_sigma_iff, isOpen_induced_iff]
          constructor
          · intro hs
            refine ⟨{z : Σ _ : ℝ, Level | ∃ hi : z.1 ≠ 0,
                (⟨⟨z.1, hi⟩, z.2⟩ : Σ _ : {i : ℝ // i ≠ 0}, Level) ∈ s}, ?_, ?_⟩
            · rw [isOpen_sigma_iff]
              intro i
              by_cases hi : i = 0
              · subst hi
                convert isOpen_empty
                ext p
                simp
              · convert hs ⟨i, hi⟩
                ext p
                exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hi, hp⟩⟩
            · ext ⟨⟨i, hi⟩, p⟩
              exact ⟨fun ⟨_, hp⟩ ↦ hp, fun hp ↦ ⟨hi, hp⟩⟩
          · rintro ⟨u, hu, rfl⟩ i
            exact isOpen_sigma_iff.mp hu i.val
        · rintro ⟨⟨i, _⟩, p⟩ ⟨⟨j, _⟩, q⟩ h
          cases h
          rfl
      let f : (Σ _ : {i : ℝ // i ≠ 0}, Level) → X' :=
        fun z ↦ ⟨bandMap attach 0 (g z), hne z⟩
      have hf_emb : IsEmbedding f :=
        IsEmbedding.of_comp
          (((closedEmbedding_bandMap 0).continuous.comp hg_emb.continuous).subtype_mk hne)
          continuous_subtype_val ((closedEmbedding_bandMap 0).isEmbedding.comp hg_emb)
      have hrange : range f = piece (.inr (.inl ())) := by
        ext ⟨x, hx⟩
        constructor
        · rintro ⟨⟨⟨i, hi⟩, p⟩, h⟩
          exact ⟨⟨i, p⟩, hi, congrArg Subtype.val h⟩
        · rintro ⟨⟨i, p⟩, hi, h⟩
          exact ⟨⟨⟨i, hi⟩, p⟩, Subtype.ext h⟩
      rw [← hrange]
      exact (Homeomorph.countablyMetacompactSpace_iff hf_emb.toHomeomorph).mp
        (countablyMetacompactSpace_sigma fun _ ↦
          BernsteinTPDCorkscrew.countablyMetacompactSpace_level)
    · let K : Set Level := {p : Level | 1 / ((k : ℝ) + 1) ≤ dist (toPlane p) basePlane}
      have hK_cl : IsClosed K :=
        isClosed_le continuous_const
          (BernsteinTPDCorkscrew.continuous_toPlane.dist continuous_const)
      have hne (p : K) : copy attach 0 (gluing.chart 0 p.val) ≠ ⟨basePt⟩ := by
        intro heq
        have hcoord : p.val = baseLevel :=
          congrArg (fun x : Condensed attach ↦ x.toPoint.coord) heq
        have hle : 1 / ((k : ℝ) + 1) ≤ dist (toPlane p.val) basePlane := p.property
        rw [hcoord, toPlane_baseLevel, dist_self] at hle
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      let f : K → X' := fun p ↦ ⟨copy attach 0 (gluing.chart 0 p.val), hne p⟩
      have hf_emb : IsEmbedding f :=
        IsEmbedding.of_comp
          (((closedEmbedding_chart 0 0).continuous.comp continuous_subtype_val).subtype_mk hne)
          continuous_subtype_val
          ((closedEmbedding_chart 0 0).isEmbedding.comp IsEmbedding.subtypeVal)
      have hrange : range f = piece (.inr (.inr k)) := by
        ext ⟨x, hx⟩
        constructor
        · rintro ⟨p, hp⟩
          exact ⟨p.val, p.property, congrArg Subtype.val hp⟩
        · rintro ⟨p, hp, h⟩
          exact ⟨⟨p, hp⟩, Subtype.ext h⟩
      rw [← hrange]
      have : CountablyMetacompactSpace Level :=
        BernsteinTPDCorkscrew.countablyMetacompactSpace_level
      exact (Homeomorph.countablyMetacompactSpace_iff hf_emb.toHomeomorph).mp
        hK_cl.isClosedEmbedding_subtypeVal.countablyMetacompactSpace
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  refine countablyMetacompactSpace_of_countable_closed_cover (fun k ↦ piece (e k))
    (fun k ↦ hpiece_closed (e k)) ?_ (fun k ↦ hpiece_cm (e k))
  exact (he.iUnion_comp (g := piece)).trans hpiece_cover

/-! ### Compact sets and total path disconnectedness -/

/-- A set meeting each original corkscrew in at most one ordinary point is closed. -/
theorem isClosed_of_injOn_index {s : Set (Condensed attach)}
    (h : s.InjOn (fun x ↦ x.toPoint.index)) : IsClosed s := by
  apply isClosed_iff.mpr
  intro i
  let A := s ∩ (fun x : Condensed attach ↦ x.toPoint.index) ⁻¹' {i}
  have hA : A.Subsingleton := fun _ hx _ hy ↦ h hx.1 hy.1 (hx.2.trans hy.2.symm)
  apply Set.Finite.isClosed
  apply (((hA.finite.image (fun x : Condensed attach ↦ ordinary x.toPoint)).insert
    DoubleJones.Space.neg).insert .pos).subset
  rintro (_ | _ | ⟨k, y⟩) ht
  · simp
  · simp
  · exact Or.inr (Or.inr ⟨⟨⟨i, k, y⟩⟩, ⟨ht, rfl⟩, rfl⟩)

/-- A compact subset meets only finitely many corkscrew indices. -/
theorem finite_indices_of_isCompact {K : Set (Condensed attach)} (hK : IsCompact K) :
    ((fun x : Condensed attach ↦ x.toPoint.index) '' K).Finite := by
  classical
  let idx := (fun x : Condensed attach ↦ x.toPoint.index) '' K
  choose f hKf hf using fun i : idx ↦ i.property
  have hi : (range f).InjOn (fun x ↦ x.toPoint.index) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ he
    exact congrArg f (Subtype.ext ((hf i).symm.trans (he.trans (hf j))))
  have hc := isClosed_of_injOn_index hi
  have hd : IsDiscrete (range f) := isDiscrete_iff_forall_mem_exists_isClosed.mpr
    fun s hs ↦ ⟨s, isClosed_of_injOn_index (hi.mono hs), inter_eq_left.mpr hs⟩
  have hfin := (hK.of_isClosed_subset hc (range_subset_iff.mpr hKf)).finite hd
  apply (hfin.image (fun x ↦ x.toPoint.index)).subset
  intro i hi
  exact ⟨f ⟨i, hi⟩, mem_range_self _, hf _⟩

private theorem pathConnectedSpace_Ico {u₁ : unitInterval} (hu₁ : (0 : unitInterval) < u₁) :
    PathConnectedSpace (Ico (0 : unitInterval) u₁) := by
  refine ⟨⟨⟨0, le_rfl, hu₁⟩⟩, fun a b ↦ ?_⟩
  have hlt (t : unitInterval) :
      (1 - (t : ℝ)) * (a.val : ℝ) + (t : ℝ) * (b.val : ℝ) < (u₁ : ℝ) := by
    have ha : (a.val : ℝ) < (u₁ : ℝ) := a.property.2
    have hb : (b.val : ℝ) < (u₁ : ℝ) := b.property.2
    have hm : max (a.val : ℝ) (b.val : ℝ) < (u₁ : ℝ) := max_lt ha hb
    have h1 : (1 - (t : ℝ)) * (a.val : ℝ) ≤ (1 - (t : ℝ)) * max (a.val : ℝ) (b.val : ℝ) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr (unitInterval.le_one t))
    have h2 : (t : ℝ) * (b.val : ℝ) ≤ (t : ℝ) * max (a.val : ℝ) (b.val : ℝ) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (unitInterval.nonneg t)
    linarith
  have hnn (t : unitInterval) :
      0 ≤ (1 - (t : ℝ)) * (a.val : ℝ) + (t : ℝ) * (b.val : ℝ) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg a.val))
      (mul_nonneg (unitInterval.nonneg t) (unitInterval.nonneg b.val))
  let toI (t : unitInterval) : unitInterval :=
    ⟨(1 - (t : ℝ)) * (a.val : ℝ) + (t : ℝ) * (b.val : ℝ),
      hnn t, (hlt t).le.trans (unitInterval.le_one u₁)⟩
  have htoI : Continuous toI :=
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)).subtype_mk _
  refine ⟨{
    toFun := fun t ↦ ⟨toI t, unitInterval.nonneg (toI t), hlt t⟩
    continuous_toFun := htoI.subtype_mk _
    source' := Subtype.ext (Subtype.ext (by simp [toI]))
    target' := Subtype.ext (Subtype.ext (by simp [toI])) }⟩

private theorem index_eq_of_endpoint_avoiding_ends {g : unitInterval → Condensed attach}
    (hg : Continuous g) {F : Set ℝ} (hF : F.Finite)
    (hF_cov : ∀ u : unitInterval, (g u).toPoint.index ∈ F)
    {i : ℝ} (hiF : i ∈ F) (h0 : (g 0).toPoint.index = i) {u₁ : unitInterval}
    (hu₁_pos : (0 : unitInterval) < u₁)
    (havoid : ∀ u : Ico (0 : unitInterval) u₁,
      g u.val ∉ ⋃ j ∈ F, ({copy attach j .neg, copy attach j .pos} : Set (Condensed attach))) :
    (g u₁).toPoint.index = i := by
  classical
  have : PathConnectedSpace (Ico (0 : unitInterval) u₁) := pathConnectedSpace_Ico hu₁_pos
  let V : Set (Ico (0 : unitInterval) u₁) := {u | (g u.val).toPoint.index = i}
  have hV_eq : V = (g ∘ Subtype.val) ⁻¹' range (copy attach i) := by
    ext u
    constructor
    · intro hu
      exact ⟨ordinary (g u.val).toPoint, by
        change copy attach i (ordinary (g u.val).toPoint) = g u.val
        rw [← hu]; exact copy_ordinary (g u.val)⟩
    · rintro ⟨z, hz⟩
      cases z with
      | neg =>
        exact (havoid u (by
          change copy attach i .neg = g u.val at hz
          rw [← hz]; exact mem_iUnion₂.mpr ⟨i, hiF, Or.inl rfl⟩)).elim
      | pos =>
        exact (havoid u (by
          change copy attach i .pos = g u.val at hz
          rw [← hz]; exact mem_iUnion₂.mpr ⟨i, hiF, Or.inr rfl⟩)).elim
      | point k p => exact congrArg (fun w : Condensed attach ↦ w.toPoint.index) hz.symm
  have hVc_eq : Vᶜ = (g ∘ Subtype.val) ⁻¹' (⋃ j ∈ F \ {i}, range (copy attach j)) := by
    ext u
    constructor
    · intro hu
      exact mem_iUnion₂.mpr ⟨(g u.val).toPoint.index, ⟨hF_cov u.val, hu⟩,
        ordinary (g u.val).toPoint, copy_ordinary (g u.val)⟩
    · intro hu hmem
      obtain ⟨j, ⟨hjF, hji⟩, z, hz⟩ := mem_iUnion₂.mp hu
      cases z with
      | neg =>
        exact havoid u (by
          change copy attach j .neg = g u.val at hz
          rw [← hz]; exact mem_iUnion₂.mpr ⟨j, hjF, Or.inl rfl⟩)
      | pos =>
        exact havoid u (by
          change copy attach j .pos = g u.val at hz
          rw [← hz]; exact mem_iUnion₂.mpr ⟨j, hjF, Or.inr rfl⟩)
      | point k p =>
        have hj : (g u.val).toPoint.index = j :=
          congrArg (fun w : Condensed attach ↦ w.toPoint.index) hz.symm
        exact hji (hj.symm.trans hmem)
  have hV_clopen : IsClopen V := by
    refine ⟨?_, ?_⟩
    · rw [hV_eq]
      exact (isClosedMap_copy i).isClosed_range.preimage (hg.comp continuous_subtype_val)
    · rw [← isClosed_compl_iff, hVc_eq]
      exact (hF.sdiff.isClosed_biUnion fun j _ ↦
        (isClosedMap_copy j).isClosed_range).preimage (hg.comp continuous_subtype_val)
  have hV_univ : V = univ := hV_clopen.eq_univ ⟨⟨0, le_rfl, hu₁_pos⟩, h0⟩
  have hall_i (u : Ico (0 : unitInterval) u₁) : (g u.val).toPoint.index = i := by
    change u ∈ V; rw [hV_univ]; trivial
  let δ : Ico (0 : unitInterval) u₁ → BernsteinTPDCorkscrew.Space :=
    fun u ↦ ordinary (g u.val).toPoint
  have hcopy_δ (u : Ico (0 : unitInterval) u₁) : copy attach i (δ u) = g u.val := by
    dsimp [δ]; rw [← hall_i u]; exact copy_ordinary (g u.val)
  have hδ_cont : Continuous δ := by
    refine continuous_iff_isClosed.mpr fun Z hZ ↦ ?_
    have hpre : δ ⁻¹' Z = (g ∘ Subtype.val) ⁻¹' (copy attach i '' Z) := by
      ext u
      constructor
      · intro hu
        exact ⟨δ u, hu, hcopy_δ u⟩
      · rintro ⟨z, hz, hze⟩
        cases z with
        | neg =>
          exact (havoid u (by
            change copy attach i .neg = g u.val at hze
            rw [← hze]; exact mem_iUnion₂.mpr ⟨i, hiF, Or.inl rfl⟩)).elim
        | pos =>
          exact (havoid u (by
            change copy attach i .pos = g u.val at hze
            rw [← hze]; exact mem_iUnion₂.mpr ⟨i, hiF, Or.inr rfl⟩)).elim
        | point k p =>
          have hord : δ u = .point k p :=
            congrArg (fun w : Condensed attach ↦ ordinary w.toPoint) hze.symm
          change δ u ∈ Z; rw [hord]; exact hz
    rw [hpre]
    exact (isClosedMap_copy i Z hZ).preimage (hg.comp continuous_subtype_val)
  have hconst (u : Ico (0 : unitInterval) u₁) : g u.val = g 0 := by
    have hjoin : Joined (⟨0, le_rfl, hu₁_pos⟩ : Ico (0 : unitInterval) u₁) u :=
      PathConnectedSpace.joined _ _
    have heq := BernsteinTPDCorkscrew.totallyPathDisconnectedSpace.eq_of_joined _ _
      (hjoin.map hδ_cont)
    rw [← hcopy_δ u, ← hcopy_δ ⟨0, le_rfl, hu₁_pos⟩, heq]
  have hu₁_cl : u₁ ∈ closure (Ico (0 : unitInterval) u₁) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    have hu₁_pos' : (0 : ℝ) < (u₁ : ℝ) := hu₁_pos
    let d : ℝ := min ((u₁ : ℝ) / 2) (r / 2)
    have hd_pos : 0 < d := lt_min (half_pos hu₁_pos') (half_pos hr)
    have hd_lt_u₁ : d < (u₁ : ℝ) := (min_le_left _ _).trans_lt (half_lt_self hu₁_pos')
    have hd_lt_r : d < r := (min_le_right _ _).trans_lt (half_lt_self hr)
    let u₀ : unitInterval := ⟨(u₁ : ℝ) - d, by linarith, by linarith [unitInterval.le_one u₁]⟩
    refine ⟨u₀, ⟨unitInterval.nonneg u₀, by change (u₁ : ℝ) - d < (u₁ : ℝ); linarith⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have hsub : (u₁ : ℝ) - (u₀ : ℝ) = d := by simp [u₀]
    rw [hsub, abs_of_pos hd_pos]
    exact hd_lt_r
  have hgu₁ : g u₁ = g 0 := by
    have hcl : IsClosed {t : unitInterval | g t = g 0} := isClosed_singleton.preimage hg
    exact closure_minimal (fun t ht ↦ hconst ⟨t, ht⟩) hcl hu₁_cl
  rw [hgu₁]
  exact h0

/-- Every continuous path in a condensed Bernstein TPD corkscrew stays inside a single corkscrew
index. -/
theorem index_eq_of_joined {x y : Condensed attach} (h : Joined x y) :
    x.toPoint.index = y.toPoint.index := by
  classical
  obtain ⟨γ⟩ := h
  let K : Set (Condensed attach) := range γ
  have hK : IsCompact K := isCompact_range γ.continuous
  let F : Set ℝ := (fun z : Condensed attach ↦ z.toPoint.index) '' K
  have hF : F.Finite := finite_indices_of_isCompact hK
  let A (i : ℝ) : Set unitInterval := {t | (γ t).toPoint.index = i}
  have hA_closed (i : ℝ) : IsClosed (A i) := by
    rw [← closure_subset_iff_isClosed]
    intro t ht
    by_contra hidx
    change (γ t).toPoint.index ≠ i at hidx
    let x₀ : Condensed attach := γ t
    let E : Set (Condensed attach) :=
      ⋃ j ∈ F, ({copy attach j .neg, copy attach j .pos} : Set (Condensed attach))
    have hE_fin : E.Finite := hF.biUnion fun _ _ ↦ by simp
    have hEx_closed : IsClosed (E \ {x₀}) := (hE_fin.sdiff).isClosed
    have hU_open : IsOpen (γ ⁻¹' (E \ {x₀})ᶜ) := hEx_closed.isOpen_compl.preimage γ.continuous
    have htU : t ∈ γ ⁻¹' (E \ {x₀})ᶜ := fun hmem ↦ hmem.2 rfl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open t htU
    obtain ⟨s₀, hs₀_ball, hs₀_A⟩ :=
      mem_closure_iff_nhds.mp ht (Metric.ball t ε) (Metric.ball_mem_nhds t hε)
    have hiF : i ∈ F := ⟨γ s₀, mem_range_self s₀, hs₀_A⟩
    let affine (u : unitInterval) : unitInterval :=
      ⟨(1 - (u : ℝ)) * (s₀ : ℝ) + (u : ℝ) * (t : ℝ),
        add_nonneg
          (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one u)) (unitInterval.nonneg s₀))
          (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg t)),
        by nlinarith [unitInterval.nonneg u, unitInterval.le_one u,
          unitInterval.le_one s₀, unitInterval.le_one t]⟩
    have haffine_cont : Continuous affine :=
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).subtype_mk _
    let g : unitInterval → Condensed attach := γ ∘ affine
    have hg : Continuous g := γ.continuous.comp haffine_cont
    have hg_E (u : unitInterval) (hgu : g u ∈ E) : g u = x₀ := by
      have hdist : dist (affine u) t < ε := by
        rw [Metric.mem_ball] at hs₀_ball
        rw [Subtype.dist_eq, Real.dist_eq] at hs₀_ball ⊢
        have hdiff : (affine u : ℝ) - (t : ℝ) = (1 - (u : ℝ)) * ((s₀ : ℝ) - (t : ℝ)) := by
          dsimp [affine]; ring
        rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr (unitInterval.le_one u))]
        have hle1 : 1 - (u : ℝ) ≤ 1 := by linarith [unitInterval.nonneg u]
        have hnn : 0 ≤ |(s₀ : ℝ) - (t : ℝ)| := abs_nonneg _
        nlinarith
      by_contra hne
      exact hball hdist ⟨hgu, hne⟩
    let S : Set unitInterval := {u | g u = x₀}
    have hS_closed : IsClosed S := isClosed_singleton.preimage hg
    have hS_ne : S.Nonempty := ⟨1, by
      change γ (affine 1) = γ t
      congr 1; apply Subtype.ext; simp [affine]⟩
    let u₁ : unitInterval := sInf S
    have hu₁_mem : u₁ ∈ S := hS_closed.csInf_mem hS_ne (OrderBot.bddBelow S)
    have haff0 : affine 0 = s₀ := Subtype.ext (by simp [affine])
    have hg0_idx : (g 0).toPoint.index = i := by
      change (γ (affine 0)).toPoint.index = i; rw [haff0]; exact hs₀_A
    have hu₁_pos : (0 : unitInterval) < u₁ := by
      rcases (unitInterval.nonneg u₁).eq_or_lt with h0 | hpos
      · have hg0 : g 0 = x₀ := (Subtype.ext h0 : (0 : unitInterval) = u₁) ▸ hu₁_mem
        exact (hidx (congrArg (fun z : Condensed attach ↦ z.toPoint.index) hg0.symm
          |>.trans hg0_idx)).elim
      · exact hpos
    have hg_not_E (u : Ico (0 : unitInterval) u₁) : g u.val ∉ E := fun hmem ↦
      u.property.2.not_ge (csInf_le (OrderBot.bddBelow S) (hg_E u.val hmem))
    have hu₁_idx := index_eq_of_endpoint_avoiding_ends hg hF
      (fun u ↦ ⟨g u, ⟨affine u, rfl⟩, rfl⟩) hiF hg0_idx hu₁_pos hg_not_E
    exact hidx (congrArg (fun z : Condensed attach ↦ z.toPoint.index) hu₁_mem.symm
      |>.trans hu₁_idx)
  have hclopen : IsClopen (A x.toPoint.index) := by
    refine ⟨hA_closed _, ?_⟩
    rw [← isClosed_compl_iff]
    have hcompl : (A x.toPoint.index)ᶜ = ⋃ j ∈ F \ {x.toPoint.index}, A j := by
      ext t
      constructor
      · intro ht
        exact mem_iUnion₂.mpr ⟨(γ t).toPoint.index, ⟨⟨γ t, mem_range_self t, rfl⟩, ht⟩, rfl⟩
      · intro ht hmem
        obtain ⟨j, ⟨-, hne⟩, hj⟩ := mem_iUnion₂.mp ht
        exact hne (hj.symm.trans hmem)
    rw [hcompl]
    exact hF.sdiff.isClosed_biUnion fun j _ ↦ hA_closed j
  have h0A : (0 : unitInterval) ∈ A x.toPoint.index := by
    change (γ 0).toPoint.index = x.toPoint.index
    rw [γ.source]
  have huniv : A x.toPoint.index = univ := hclopen.eq_univ ⟨0, h0A⟩
  have h1A : (1 : unitInterval) ∈ A x.toPoint.index := huniv ▸ mem_univ 1
  change (γ 1).toPoint.index = x.toPoint.index at h1A
  rw [γ.target] at h1A
  exact h1A.symm

/-- Every condensed Bernstein TPD corkscrew is totally path disconnected. -/
theorem totallyPathDisconnectedSpace_condensed :
    TotallyPathDisconnectedSpace (Condensed attach) := by
  refine ⟨fun x y ⟨γ⟩ ↦ ?_⟩
  let i₀ : ℝ := x.toPoint.index
  have hall_idx (t : unitInterval) : (γ t).toPoint.index = i₀ := by
    have hjoin : Joined x (γ t) := by
      let δ : Path x (γ t) :=
        { toFun := fun s ↦ γ ⟨(s : ℝ) * (t : ℝ), mul_nonneg s.property.1 t.property.1,
            (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩
          continuous_toFun := γ.continuous.comp
            ((continuous_subtype_val.mul continuous_const).subtype_mk _)
          source' := by simp
          target' := by simp }
      exact ⟨δ⟩
    exact (index_eq_of_joined hjoin).symm
  let E₀ : Set (Condensed attach) := {copy attach i₀ .neg, copy attach i₀ .pos}
  have hE₀_cl : IsClosed E₀ := (show E₀.Finite by simp [E₀]).isClosed
  by_cases hout : ∃ t₀ : unitInterval, γ t₀ ∉ E₀
  · obtain ⟨t₀, ht₀⟩ := hout
    let S : Set unitInterval := {t | γ t = γ t₀}
    have hS_cl : IsClosed S := isClosed_singleton.preimage γ.continuous
    have hS_op : IsOpen S := by
      rw [Metric.isOpen_iff]
      intro t ht
      have htn : γ t ∉ E₀ := ht ▸ ht₀
      obtain ⟨ε, hε, hball⟩ :=
        Metric.isOpen_iff.mp (hE₀_cl.isOpen_compl.preimage γ.continuous) t htn
      refine ⟨ε, hε, fun s hs ↦ ?_⟩
      let seg (u : unitInterval) : unitInterval :=
        ⟨(1 - (u : ℝ)) * (t : ℝ) + (u : ℝ) * (s : ℝ),
          add_nonneg
            (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one u)) (unitInterval.nonneg t))
            (mul_nonneg (unitInterval.nonneg u) (unitInterval.nonneg s)),
          by nlinarith [unitInterval.nonneg u, unitInterval.le_one u,
            unitInterval.le_one t, unitInterval.le_one s]⟩
      have hseg_in (u : unitInterval) : seg u ∈ Metric.ball t ε := by
        change dist (seg u : ℝ) (t : ℝ) < ε
        have hs' : dist (s : ℝ) (t : ℝ) < ε := hs
        rw [Real.dist_eq] at hs' ⊢
        have hdiff : (seg u : ℝ) - (t : ℝ) = (u : ℝ) * ((s : ℝ) - (t : ℝ)) := by
          dsimp [seg]; ring
        rw [hdiff, abs_mul, abs_of_nonneg (unitInterval.nonneg u)]
        nlinarith [unitInterval.le_one u, abs_nonneg ((s : ℝ) - (t : ℝ))]
      have hseg_cont : Continuous seg :=
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)).subtype_mk _
      let δ : unitInterval → BernsteinTPDCorkscrew.Space :=
        fun u ↦ ordinary (γ (seg u)).toPoint
      have hcopy_δ (u : unitInterval) : copy attach i₀ (δ u) = γ (seg u) := by
        dsimp [δ]; rw [← hall_idx (seg u)]; exact copy_ordinary (γ (seg u))
      have hδ_cont : Continuous δ := by
        refine continuous_iff_isClosed.mpr fun Z hZ ↦ ?_
        have hpre : δ ⁻¹' Z = (γ ∘ seg) ⁻¹' (copy attach i₀ '' Z) := by
          ext u
          constructor
          · intro hu; exact ⟨δ u, hu, hcopy_δ u⟩
          · rintro ⟨z, hz, hze⟩
            cases z with
            | neg => exact (hball (hseg_in u) (Or.inl hze.symm)).elim
            | pos => exact (hball (hseg_in u) (Or.inr hze.symm)).elim
            | point k p =>
              have hord : δ u = .point k p :=
                congrArg (fun w : Condensed attach ↦ ordinary w.toPoint) hze.symm
              change δ u ∈ Z; rw [hord]; exact hz
        rw [hpre]
        exact (isClosedMap_copy i₀ Z hZ).preimage (γ.continuous.comp hseg_cont)
      let p_path : Path (δ 0) (δ 1) :=
        { toFun := δ
          continuous_toFun := hδ_cont
          source' := rfl
          target' := rfl }
      have heq := BernsteinTPDCorkscrew.totallyPathDisconnectedSpace.eq_of_joined _ _ ⟨p_path⟩
      have h0 : seg 0 = t := Subtype.ext (by simp [seg])
      have h1 : seg 1 = s := Subtype.ext (by simp [seg])
      have hgs : γ s = γ t := by
        rw [← h0, ← h1, ← hcopy_δ 0, ← hcopy_δ 1, heq]
      exact hgs.trans ht
    have huniv : S = univ := IsClopen.eq_univ ⟨hS_cl, hS_op⟩ ⟨t₀, rfl⟩
    have h0 : γ 0 = γ t₀ := show (0 : unitInterval) ∈ S by rw [huniv]; trivial
    have h1 : γ 1 = γ t₀ := show (1 : unitInterval) ∈ S by rw [huniv]; trivial
    rw [γ.source] at h0
    rw [γ.target] at h1
    exact h0.trans h1.symm
  · push Not at hout
    let S : Set unitInterval := {t | γ t = copy attach i₀ .neg}
    by_cases hneq : copy attach i₀ .neg = copy attach i₀ .pos
    · have hconst (t : unitInterval) : γ t = copy attach i₀ .neg := by
        rcases hout t with h | h
        · exact h
        · exact h.trans hneq.symm
      exact γ.source.symm.trans ((hconst 0).trans ((hconst 1).symm.trans γ.target))
    · have hcompl : Sᶜ = {t : unitInterval | γ t = copy attach i₀ .pos} := by
        ext t
        constructor
        · intro h
          exact (hout t).resolve_left h
        · intro h hneg
          have h1 : γ t = copy attach i₀ .pos := h
          have h2 : γ t = copy attach i₀ .neg := hneg
          exact hneq (h2.symm.trans h1)
      have hclopen : IsClopen S :=
        ⟨isClosed_singleton.preimage γ.continuous, by
          rw [← isClosed_compl_iff, hcompl]
          exact isClosed_singleton.preimage γ.continuous⟩
      rcases isClopen_iff.mp hclopen with hemp | huniv
      · have h0 : γ 0 = copy attach i₀ .pos := (hout 0).resolve_left (fun h ↦ by
          have : (0 : unitInterval) ∈ (∅ : Set unitInterval) := hemp ▸ h
          exact this)
        have h1 : γ 1 = copy attach i₀ .pos := (hout 1).resolve_left (fun h ↦ by
          have : (1 : unitInterval) ∈ (∅ : Set unitInterval) := hemp ▸ h
          exact this)
        rw [γ.source] at h0
        rw [γ.target] at h1
        exact h0.trans h1.symm
      · have h0 : γ 0 = copy attach i₀ .neg := show (0 : unitInterval) ∈ S by rw [huniv]; trivial
        have h1 : γ 1 = copy attach i₀ .neg := show (1 : unitInterval) ∈ S by rw [huniv]; trivial
        rw [γ.source] at h0
        rw [γ.target] at h1
        exact h0.trans h1.symm

end Generic

/-! ### Hewitt's condensed Bernstein TPD corkscrew -/

/-- A fixed bijection enumerating all ordered pairs of ordinary points by `ℝ`. -/
def pairs : ℝ ≃ Point × Point :=
  Classical.choice (Cardinal.eq.mp (by
    rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_uzero, cardinal_point,
      Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]))

/-- Hewitt's condensed Bernstein TPD corkscrew. -/
abbrev Space := Condensed pairs

/-- Hewitt's condensed Bernstein TPD corkscrew is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton Space :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-- Hewitt's condensed Bernstein TPD corkscrew is Hausdorff. -/
theorem t2Space : T2Space Space := inferInstance

/-- Hewitt's condensed Bernstein TPD corkscrew is regular. -/
theorem regularSpace : RegularSpace Space := inferInstance

/-- Hewitt's condensed Bernstein TPD corkscrew is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace Space := by
  refine ⟨fun f x y ↦ ?_⟩
  let i := pairs.symm (x.toPoint, y.toPoint)
  have h := BernsteinTPDCorkscrew.ideal_values_eq (f.comp ⟨copy pairs i, continuous_copy i⟩)
  change f (copy pairs i .neg) = f (copy pairs i .pos) at h
  simpa [i, copy] using h.symm

/-- Hewitt's condensed Bernstein TPD corkscrew is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace Space := inferInstance

/-- Hewitt's condensed Bernstein TPD corkscrew is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Space :=
  countablyMetacompactSpace_condensed

/-- Hewitt's condensed Bernstein TPD corkscrew is totally path disconnected. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace Space :=
  totallyPathDisconnectedSpace_condensed

/-- Deleting the single interior point `basePt` leaves a strongly connected subspace. -/
theorem stronglyConnectedSpace_compl_basePt :
    StronglyConnectedSpace {x : Space // x ≠ ⟨basePt⟩} := by
  refine ⟨fun f x y ↦ ?_⟩
  have hpair (u v : {x : Space // x ≠ ⟨basePt⟩})
      (hi : pairs.symm (u.val.toPoint, v.val.toPoint) ≠ 0) : f u = f v := by
    let i := pairs.symm (u.val.toPoint, v.val.toPoint)
    have havoid : ∀ t : BernsteinTPDCorkscrew.Space, copy pairs i t ≠ ⟨basePt⟩ := by
      intro t
      cases t with
      | neg => intro h; exact v.property (Condensed.ext (by simpa [i, copy] using h))
      | pos => intro h; exact u.property (Condensed.ext (by simpa [i, copy] using h))
      | point k w =>
        intro heq
        exact hi (congrArg (fun z : Space ↦ z.toPoint.index) heq)
    let g : C(BernsteinTPDCorkscrew.Space, {x : Space // x ≠ ⟨basePt⟩}) :=
      ⟨fun t ↦ ⟨copy pairs i t, havoid t⟩, (continuous_copy i).subtype_mk havoid⟩
    have h := BernsteinTPDCorkscrew.ideal_values_eq (f.comp g)
    change f ⟨copy pairs i .neg, _⟩ = f ⟨copy pairs i .pos, _⟩ at h
    have hpos : (⟨copy pairs i .pos, havoid .pos⟩ : {x : Space // x ≠ ⟨basePt⟩}) = u :=
      Subtype.ext (by simp [i, copy])
    have hneg : (⟨copy pairs i .neg, havoid .neg⟩ : {x : Space // x ≠ ⟨basePt⟩}) = v :=
      Subtype.ext (by simp [i, copy])
    rw [hneg, hpos] at h
    exact h.symm
  by_cases h0 : pairs.symm (x.val.toPoint, y.val.toPoint) ≠ 0
  · exact hpair x y h0
  · push Not at h0
    have hex : ∃ z : {w : Space // w ≠ ⟨basePt⟩},
        z.val.toPoint ≠ x.val.toPoint ∧ z.val.toPoint ≠ y.val.toPoint := by
      let S : Set ℝ := {0, x.val.toPoint.index, y.val.toPoint.index}
      have hne : ∃ r : ℝ, r ∉ S := by
        by_contra hall
        push Not at hall
        have huniv : S = univ := eq_univ_of_forall hall
        have hfin : (univ : Set ℝ).Finite := huniv ▸ (by simp [S])
        exact infinite_univ hfin
      obtain ⟨r, hr⟩ := hne
      have hr0 : r ≠ 0 := fun h ↦ hr (by simp [S, h])
      have hrx : r ≠ x.val.toPoint.index := fun h ↦ hr (by simp [S, h])
      have hry : r ≠ y.val.toPoint.index := fun h ↦ hr (by simp [S, h])
      refine ⟨⟨⟨⟨r, 0, axis 0⟩⟩, fun h ↦ hr0 (congrArg (fun w ↦ w.toPoint.index) h)⟩,
        fun h ↦ hrx (congrArg Point.index h), fun h ↦ hry (congrArg Point.index h)⟩
    obtain ⟨z, hzx, hzy⟩ := hex
    have hxz : pairs.symm (x.val.toPoint, z.val.toPoint) ≠ 0 := by
      intro h
      have heq := pairs.symm.injective (h.trans h0.symm)
      exact hzy (congrArg Prod.snd heq)
    have hzy' : pairs.symm (z.val.toPoint, y.val.toPoint) ≠ 0 := by
      intro h
      have heq := pairs.symm.injective (h.trans h0.symm)
      exact hzx (congrArg Prod.fst heq)
    exact (hpair x z hxz).trans (hpair z y hzy')

end TopologyByExample.HewittBernsteinTPD
