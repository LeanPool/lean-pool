/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BernsteinNiemytzkiCorkscrew
public import LeanPool.TopologyByExample.Spaces.HewittBands
public import LeanPool.TopologyByExample.Theorems.CountableClosedMetacompactCover

/-!
# Hewitt's condensed Bernstein–Niemytzki corkscrew

We apply Hewitt's condensation construction to the Bernstein–Niemytzki corkscrew
`TopologyByExample.BernsteinNiemytzkiCorkscrew.Space`. Each copy in a continuum-indexed family of
corkscrews has its two ideal ends attached to an ordered pair of ordinary points via an attachment
map `attach : ℝ → Point × Point`, and the space of ordinary points carries the final topology for
the resulting corkscrew maps.

When `attach` is a bijection `pairs : ℝ ≃ Point × Point`, the resulting space
`TopologyByExample.HewittCondensedBernsteinNiemytzki.Space` is regular, Hausdorff, strongly
connected, locally path connected (hence arc connected and locally arc connected), and countably
metacompact.

We factor the topology, regularity, closed band embeddings, local path connectedness, and countable
metacompactness (both of the full space and of the complement of a chosen interior point `basePt`)
over an arbitrary attachment map `attach` so that modified variants can reuse the construction
directly.

This file was written by Gemini (Google's AI model), adapting the condensation framework of
`HewittCondensedCorkscrew`, `HewittNeighbourhoods`, and `HewittBands` by Codex (OpenAI's AI
model), working under the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open scoped Cardinal

namespace TopologyByExample.HewittCondensedBernsteinNiemytzki

open DoubleJones
open BernsteinNiemytzkiCorkscrew (gluing)

/-- Ordinary points in the continuum-indexed family of Bernstein–Niemytzki corkscrews. -/
@[ext]
structure Point where
  /-- Index of the corkscrew containing the point before attachment. -/
  index : ℝ
  /-- Normalized level in the corkscrew. -/
  level : ℤ
  /-- Niemytzki-plane coordinate at this level. -/
  coord : Niemytzki

/-- The Niemytzki plane has the cardinality of the continuum. -/
theorem cardinal_niemytzki : #Niemytzki = 𝔠 := by
  apply le_antisymm
  · calc #Niemytzki ≤ #(ℝ × ℝ) := Cardinal.mk_le_of_injective Niemytzki.toPlane_injective
      _ = 𝔠 := by
        rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_uzero,
          Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
  · calc 𝔠 = #ℝ := Cardinal.mk_real.symm
      _ ≤ #Niemytzki := Cardinal.mk_le_of_injective BernsteinNiemytzkiCorkscrew.axisPt_injective

/-- The underlying set of ordinary points has the cardinality of the continuum. -/
theorem cardinal_point : #Point = 𝔠 := by
  let e : Point ≃ ℝ × ℤ × Niemytzki :=
    ⟨fun x ↦ (x.index, x.level, x.coord), fun x ↦ ⟨x.1, x.2.1, x.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.mk_real, Cardinal.mk_int,
    cardinal_niemytzki]
  simp only [Cardinal.lift_uzero]
  rw [Cardinal.mul_eq_right Cardinal.aleph0_le_continuum Cardinal.aleph0_le_continuum
      Cardinal.aleph0_ne_zero,
    Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]

/-- The ordinary representative of a point in its own Bernstein–Niemytzki corkscrew. -/
def ordinary (x : Point) : BernsteinNiemytzkiCorkscrew.Space :=
  .point x.level x.coord

/-- Ordinary points equipped with the Hewitt condensation topology for an attachment map. -/
@[ext]
structure Condensed (attach : ℝ → Point × Point) where
  /-- The underlying ordinary point. -/
  toPoint : Point

section Generic

variable {attach : ℝ → Point × Point}

/-- The map from the `i`-th Bernstein–Niemytzki corkscrew into `Condensed attach`, attaching its
two ends to `attach i`. -/
def copy (attach : ℝ → Point × Point) (i : ℝ) :
    BernsteinNiemytzkiCorkscrew.Space → Condensed attach
  | .neg => ⟨(attach i).2⟩
  | .pos => ⟨(attach i).1⟩
  | .point k y => ⟨⟨i, k, y⟩⟩

@[simp]
theorem copy_ordinary (x : Condensed attach) :
    copy attach x.toPoint.index (ordinary x.toPoint) = x := rfl

noncomputable instance : TopologicalSpace (Condensed attach) where
  IsOpen s := ∀ i, IsOpen (copy attach i ⁻¹' s)
  isOpen_univ _ := isOpen_univ
  isOpen_inter _ _ h k i := (h i).inter (k i)
  isOpen_sUnion S h i := by rw [preimage_sUnion]; exact isOpen_biUnion fun s hs ↦ h s hs i

instance : Nonempty (Condensed attach) := ⟨⟨⟨0, 0, Niemytzki.axisPt 0⟩⟩⟩

instance : Nontrivial (Condensed attach) :=
  ⟨⟨⟨⟨0, 0, Niemytzki.axisPt 0⟩⟩, ⟨⟨0, 1, Niemytzki.axisPt 0⟩⟩,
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
      Set BernsteinNiemytzkiCorkscrew.Space).Finite by simp).subset
  rintro (_ | _ | ⟨k, y⟩) h
  · simp
  · simp
  · change Condensed.mk ⟨i, k, y⟩ = x at h
    exact Or.inl (congrArg (fun z : Condensed attach ↦ ordinary z.toPoint) h)

/-! ### Neighbourhood growth and regularity -/

/-- One of the two ideal ends of the Bernstein–Niemytzki corkscrew before attachment. -/
def tip : Bool → BernsteinNiemytzkiCorkscrew.Space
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
    (S : ℝ → Set BernsteinNiemytzkiCorkscrew.Space)
    (T : ℝ → Bool → Set BernsteinNiemytzkiCorkscrew.Space) : Condensed attach → Prop
  | seed (x : Condensed attach) (hx : ordinary x.toPoint ∈ S x.toPoint.index) :
      Reached attach S T x
  | child (x : Condensed attach) (b : Bool)
      (hp : Reached attach S T (anchor attach x.toPoint.index b))
      (ht : ordinary x.toPoint ∈ T x.toPoint.index b) :
      Reached attach S T x

/-- The set of points reached after finitely many attachment steps. -/
def grow (attach : ℝ → Point × Point)
    (S : ℝ → Set BernsteinNiemytzkiCorkscrew.Space)
    (T : ℝ → Bool → Set BernsteinNiemytzkiCorkscrew.Space) : Set (Condensed attach) :=
  {x | Reached attach S T x}

variable {S S' : ℝ → Set BernsteinNiemytzkiCorkscrew.Space}
variable {T T' : ℝ → Bool → Set BernsteinNiemytzkiCorkscrew.Space}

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

/-- On a single corkscrew, the preimage of `grow` consists of its seed and the neighbourhoods
of those ends whose attached points are reached. -/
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

/-- Every condensed Bernstein–Niemytzki corkscrew is regular. -/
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

/-! ### Local path connectedness -/

/-- The path component of a point inside an open set is open, since every corkscrew copy is
locally path connected. -/
instance : LocallyPathConnectedSpace (Condensed attach) := by
  let _ : LocallyPathConnectedSpace BernsteinNiemytzkiCorkscrew.Space :=
    BernsteinNiemytzkiCorkscrew.locallyPathConnectedSpace
  refine ⟨fun x ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.mp hU
  let C : Set (Condensed attach) := {y | JoinedIn O x y}
  have hC_open : IsOpen C := by
    apply isOpen_iff.mpr
    intro i
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have hwO : copy attach i w ∈ O := hw.target_mem
    have hpre : copy attach i ⁻¹' O ∈ 𝓝 w := (hO.preimage (continuous_copy i)).mem_nhds hwO
    obtain ⟨V, ⟨hVnhds, hVpc⟩, hVO⟩ :=
      (LocallyPathConnectedSpace.path_connected_basis w).mem_iff.mp hpre
    refine mem_of_superset hVnhds fun z hz ↦ ?_
    have hjoin : JoinedIn V w z := hVpc.joinedIn w (mem_of_mem_nhds hVnhds) z hz
    have hmap : JoinedIn O (copy attach i w) (copy attach i z) :=
      (hjoin.map (continuous_copy i).continuousOn).mono (image_subset_iff.mpr hVO)
    exact hw.trans hmap
  have hxC : x ∈ C := JoinedIn.refl hxO
  have hCpc : IsPathConnected C := by
    refine ⟨x, hxC, fun y hy ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := hy
    refine ⟨γ, fun t ↦ ?_⟩
    let δ : Path x (γ t) :=
      { toFun := fun s ↦ γ ⟨s.val * t.val, mul_nonneg s.property.1 t.property.1,
          (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩
        continuous_toFun := γ.continuous.comp
          ((continuous_subtype_val.mul continuous_const).subtype_mk _)
        source' := by simp
        target' := by simp }
    exact ⟨δ, fun s ↦ hγ _⟩
  exact ⟨C, hC_open.mem_nhds hxC, hCpc, fun y hy ↦ hOU hy.target_mem⟩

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
        Set BernsteinNiemytzkiCorkscrew.Space).Finite by simp).subset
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

/-- Each level of a corkscrew embeds as a closed copy of the Niemytzki plane. -/
theorem closedEmbedding_chart (i : ℝ) (n : ℤ) :
    IsClosedEmbedding (copy attach i ∘ gluing.chart n) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((continuous_copy i).comp (gluing.continuous_chart n)) _
    ((isClosedMap_copy i).comp (gluing.closedEmbedding_chart n).isClosedMap)
  exact fun _ _ h ↦ congrArg (fun x : Condensed attach ↦ x.toPoint.coord) h

/-- The disjoint union of level `n` across all corkscrews. -/
noncomputable def bandMap (attach : ℝ → Point × Point) (n : ℤ)
    (x : Σ _ : ℝ, Niemytzki) : Condensed attach :=
  copy attach x.1 (gluing.chart n x.2)

/-- Each band is a closed embedded copy of the topological disjoint sum `Σ _ : ℝ, Niemytzki`. -/
theorem closedEmbedding_bandMap (n : ℤ) : IsClosedEmbedding (bandMap attach n) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_sigma fun i ↦ (closedEmbedding_chart i n).continuous)
  · rintro ⟨i, y⟩ ⟨j, z⟩ h
    exact Sigma.ext (congrArg (fun x : Condensed attach ↦ x.toPoint.index) h)
      (heq_of_eq (congrArg (fun x : Condensed attach ↦ x.toPoint.coord) h))
  · intro C hC
    apply isClosed_iff.mpr
    intro i
    let B := gluing.chart n '' ((@Sigma.mk ℝ (fun _ ↦ Niemytzki) i) ⁻¹' C)
    let F := copy attach i ⁻¹' (bandMap attach n '' C)
    have hb : IsClosed B := (gluing.closedEmbedding_chart n).isClosedMap _
      (hC.preimage continuous_sigmaMk)
    have hbf : B ⊆ F := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨i, y⟩, hy, rfl⟩
    have hf : (F \ B).Finite := by
      apply (show ({DoubleJones.Space.neg, .pos} :
          Set BernsteinNiemytzkiCorkscrew.Space).Finite by simp).subset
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

/-- Every condensed Bernstein–Niemytzki corkscrew is countably metacompact. -/
theorem countablyMetacompactSpace_condensed : CountablyMetacompactSpace (Condensed attach) := by
  let e := Equiv.intEquivNat.symm
  refine countablyMetacompactSpace_of_countable_closed_cover
    (fun k ↦ range (bandMap attach (e k)))
    (fun k ↦ (closedEmbedding_bandMap _).isClosed_range) ?_ (fun k ↦ ?_)
  · exact (e.surjective.iUnion_comp (g := fun n ↦ range (bandMap attach n))).trans iUnion_band
  · exact (Homeomorph.countablyMetacompactSpace_iff
      (closedEmbedding_bandMap _).isEmbedding.toHomeomorph).mp
        (countablyMetacompactSpace_sigma fun _ ↦ Niemytzki.countablyMetacompactSpace)

/-! ### Punctured condensed space and its countable metacompactness -/

/-- A chosen interior ordinary point `(0, 0, (0, 2))` off the gluing `x`-axis in level `0` of
copy `0`. -/
noncomputable def basePt : Point := ⟨0, 0, Niemytzki.ofPlane (0, 2)⟩

/-- Points of `Niemytzki` with positive second coordinate do not lie in either gluing locus. -/
theorem slot_of_pos_snd (n : ℤ) {p : Niemytzki} (hp : 0 < p.toPlane.2) :
    gluing.slot n p = n := by
  have hH : p ∉ gluing.H := by
    rintro ⟨x, -, rfl⟩
    simp at hp
  have hK : p ∉ gluing.K := by
    rintro ⟨x, -, rfl⟩
    simp at hp
  simp [DoubleJones.Data.slot, hH, hK]

/-- Removing the single interior point `basePt` preserves countable metacompactness: the punctured
space is covered by countably many closed bands and closed subsets of the Niemytzki plane. -/
theorem countablyMetacompactSpace_compl_basePt :
    CountablyMetacompactSpace {x : Condensed attach // x ≠ ⟨basePt⟩} := by
  let X' := {x : Condensed attach // x ≠ ⟨basePt⟩}
  let ι := {n : ℤ // n ≠ 0} ⊕ Unit ⊕ ℕ
  let _ : Countable ι := inferInstance
  have hslot_base (n : ℤ) : gluing.slot n (Niemytzki.ofPlane (0, 2)) = n :=
    slot_of_pos_snd n (by rw [Niemytzki.toPlane_ofPlane (q := (0, 2)) (by norm_num)]; norm_num)
  let piece : ι → Set X'
    | .inl n => Subtype.val ⁻¹' range (bandMap attach n.val)
    | .inr (.inl ()) =>
        Subtype.val ⁻¹' (bandMap attach 0 '' {z : Σ _ : ℝ, Niemytzki | z.1 ≠ 0})
    | .inr (.inr k) =>
        Subtype.val ⁻¹' ((copy attach 0 ∘ gluing.chart 0) ''
          {p : Niemytzki | 1 / ((k : ℝ) + 1) ≤ dist p.toPlane (0, 2)})
  have hpiece_closed : ∀ j : ι, IsClosed (piece j) := by
    rintro (n | ⟨⟩ | k)
    · exact (closedEmbedding_bandMap n.val).isClosed_range.preimage continuous_subtype_val
    · have hcl : IsClosed ({z : Σ _ : ℝ, Niemytzki | z.1 ≠ 0}) := by
        rw [isClosed_sigma_iff]
        intro i
        by_cases hi : i = 0
        · simp [hi]
        · simp [hi]
      exact ((closedEmbedding_bandMap 0).isClosedMap _ hcl).preimage continuous_subtype_val
    · have hcl : IsClosed {p : Niemytzki | 1 / ((k : ℝ) + 1) ≤ dist p.toPlane (0, 2)} :=
        isClosed_le continuous_const (Niemytzki.continuous_toPlane.dist continuous_const)
      exact ((closedEmbedding_chart 0 0).isClosedMap _ hcl).preimage continuous_subtype_val
  have hpiece_cover : ⋃ j : ι, piece j = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, ⟨i, p⟩, hxp⟩ := mem_iUnion.mp (iUnion_band (attach := attach) ▸ mem_univ x.val)
    by_cases hn : n = 0
    · subst hn
      by_cases hi : i = 0
      · subst hi
        have hpne : p ≠ Niemytzki.ofPlane (0, 2) := by
          intro hpeq
          apply x.property
          rw [← hxp, hpeq]
          change Condensed.mk ⟨0, gluing.slot 0 (Niemytzki.ofPlane (0, 2)),
            Niemytzki.ofPlane (0, 2)⟩ = ⟨basePt⟩
          rw [hslot_base]
          rfl
        have hpos : 0 < dist p.toPlane (0, 2) := by
          rw [dist_pos]
          intro hdeq
          apply hpne
          exact Niemytzki.toPlane_injective
            (hdeq.trans (Niemytzki.toPlane_ofPlane (q := (0, 2)) (by norm_num)).symm)
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
        exact mem_iUnion.mpr ⟨.inr (.inr k), ⟨p, hk.le, hxp⟩⟩
      · exact mem_iUnion.mpr ⟨.inr (.inl ()), ⟨⟨i, p⟩, hi, hxp⟩⟩
    · exact mem_iUnion.mpr ⟨.inl ⟨n, hn⟩, ⟨⟨i, p⟩, hxp⟩⟩
  have hpiece_cm : ∀ j : ι, CountablyMetacompactSpace (piece j) := by
    rintro (n | ⟨⟩ | k)
    · have hne (z : Σ _ : ℝ, Niemytzki) : bandMap attach n.val z ≠ ⟨basePt⟩ := by
        intro heq
        have hcoord : z.2 = Niemytzki.ofPlane (0, 2) :=
          congrArg (fun x : Condensed attach ↦ x.toPoint.coord) heq
        have hlev : gluing.slot n.val z.2 = 0 :=
          congrArg (fun x : Condensed attach ↦ x.toPoint.level) heq
        rw [hcoord, hslot_base] at hlev
        exact n.property hlev
      let f : (Σ _ : ℝ, Niemytzki) → X' := fun z ↦ ⟨bandMap attach n.val z, hne z⟩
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
        (countablyMetacompactSpace_sigma fun _ ↦ Niemytzki.countablyMetacompactSpace)
    · have hne (z : Σ _ : {i : ℝ // i ≠ 0}, Niemytzki) :
          bandMap attach 0 ⟨z.1.val, z.2⟩ ≠ ⟨basePt⟩ := fun heq ↦
        z.1.property (congrArg (fun x : Condensed attach ↦ x.toPoint.index) heq)
      let g : (Σ _ : {i : ℝ // i ≠ 0}, Niemytzki) → (Σ _ : ℝ, Niemytzki) :=
        fun z ↦ ⟨z.1.val, z.2⟩
      have hg_emb : IsEmbedding g := by
        refine IsEmbedding.mk ?_ ?_
        · refine IsInducing.mk ?_
          ext s
          rw [isOpen_sigma_iff, isOpen_induced_iff]
          constructor
          · intro hs
            refine ⟨{z : Σ _ : ℝ, Niemytzki | ∃ hi : z.1 ≠ 0,
                (⟨⟨z.1, hi⟩, z.2⟩ : Σ _ : {i : ℝ // i ≠ 0}, Niemytzki) ∈ s}, ?_, ?_⟩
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
            exact (isOpen_sigma_iff.mp hu i.val)
        · rintro ⟨⟨i, _⟩, p⟩ ⟨⟨j, _⟩, q⟩ h
          cases h
          rfl
      let f : (Σ _ : {i : ℝ // i ≠ 0}, Niemytzki) → X' :=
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
        (countablyMetacompactSpace_sigma fun _ ↦ Niemytzki.countablyMetacompactSpace)
    · let K : Set Niemytzki := {p : Niemytzki | 1 / ((k : ℝ) + 1) ≤ dist p.toPlane (0, 2)}
      have hK_cl : IsClosed K :=
        isClosed_le continuous_const (Niemytzki.continuous_toPlane.dist continuous_const)
      have hne (p : K) : copy attach 0 (gluing.chart 0 p.val) ≠ ⟨basePt⟩ := by
        intro heq
        have hcoord : p.val = Niemytzki.ofPlane (0, 2) :=
          congrArg (fun x : Condensed attach ↦ x.toPoint.coord) heq
        have hle : 1 / ((k : ℝ) + 1) ≤ dist p.val.toPlane (0, 2) := p.property
        rw [hcoord, Niemytzki.toPlane_ofPlane (q := (0, 2)) (by norm_num), dist_self] at hle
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
      let _ := Niemytzki.countablyMetacompactSpace
      exact (Homeomorph.countablyMetacompactSpace_iff hf_emb.toHomeomorph).mp
        hK_cl.isClosedEmbedding_subtypeVal.countablyMetacompactSpace
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  refine countablyMetacompactSpace_of_countable_closed_cover (fun k ↦ piece (e k))
    (fun k ↦ hpiece_closed (e k)) ?_ (fun k ↦ hpiece_cm (e k))
  exact (he.iUnion_comp (g := piece)).trans hpiece_cover

end Generic

/-! ### Hewitt's condensed Bernstein–Niemytzki corkscrew -/

/-- A fixed bijection enumerating all ordered pairs of ordinary points by `ℝ`. -/
noncomputable def pairs : ℝ ≃ Point × Point :=
  Classical.choice (Cardinal.eq.mp (by
    rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_uzero, cardinal_point,
      Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]))

/-- Hewitt's condensed Bernstein–Niemytzki corkscrew. -/
abbrev Space := Condensed pairs

/-- Hewitt's condensed Bernstein–Niemytzki corkscrew is not a subsingleton. -/
theorem not_subsingleton : ¬Subsingleton Space :=
  not_subsingleton_iff_nontrivial.mpr inferInstance

/-- Hewitt's condensed Bernstein–Niemytzki corkscrew is Hausdorff. -/
theorem t2Space : T2Space Space := inferInstance

/-- Hewitt's condensed Bernstein–Niemytzki corkscrew is regular. -/
theorem regularSpace : RegularSpace Space := inferInstance

/-- Hewitt's condensed Bernstein–Niemytzki corkscrew is strongly connected: every ordered pair is
the image of the two ideal ends of some corkscrew copy. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace Space := by
  refine ⟨fun f x y ↦ ?_⟩
  let i := pairs.symm (x.toPoint, y.toPoint)
  have h := BernsteinNiemytzkiCorkscrew.ideal_values_eq (f.comp ⟨copy pairs i, continuous_copy i⟩)
  change f (copy pairs i .neg) = f (copy pairs i .pos) at h
  simpa [i, copy] using h.symm

/-- Hewitt's condensed Bernstein–Niemytzki corkscrew is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace Space := inferInstance

/-- Hewitt's condensed Bernstein–Niemytzki corkscrew is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Space :=
  countablyMetacompactSpace_condensed

/-- Deleting the single interior point `basePt` leaves a strongly connected subspace. -/
theorem stronglyConnectedSpace_compl_basePt :
    StronglyConnectedSpace {x : Space // x ≠ ⟨basePt⟩} := by
  refine ⟨fun f x y ↦ ?_⟩
  have hpair (u v : {x : Space // x ≠ ⟨basePt⟩})
      (hi : pairs.symm (u.val.toPoint, v.val.toPoint) ≠ 0) : f u = f v := by
    let i := pairs.symm (u.val.toPoint, v.val.toPoint)
    have havoid : ∀ t : BernsteinNiemytzkiCorkscrew.Space, copy pairs i t ≠ ⟨basePt⟩ := by
      intro t
      cases t with
      | neg => intro h; exact v.property (Condensed.ext (by simpa [i, copy] using h))
      | pos => intro h; exact u.property (Condensed.ext (by simpa [i, copy] using h))
      | point k w =>
        intro heq
        exact hi (congrArg (fun z : Space ↦ z.toPoint.index) heq)
    let g : C(BernsteinNiemytzkiCorkscrew.Space, {x : Space // x ≠ ⟨basePt⟩}) :=
      ⟨fun t ↦ ⟨copy pairs i t, havoid t⟩, (continuous_copy i).subtype_mk havoid⟩
    have h := BernsteinNiemytzkiCorkscrew.ideal_values_eq (f.comp g)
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
      refine ⟨⟨⟨⟨r, 0, Niemytzki.axisPt 0⟩⟩, fun h ↦ hr0 (congrArg (fun w ↦ w.toPoint.index) h)⟩,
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

end TopologyByExample.HewittCondensedBernsteinNiemytzki
