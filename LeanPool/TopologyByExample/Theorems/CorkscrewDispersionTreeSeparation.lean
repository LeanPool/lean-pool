/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CorkscrewDispersionTree

/-!
# Additional separation and dispersion properties of the corkscrew dispersion tree

This file extends `TopologyByExample.Theorems.CorkscrewDispersionTree` with the general transfer
theorems needed for non-regular separation levels of `CorkscrewDispersionTree B`:

* **Dispersion point from total disconnectedness.** Whenever `B` is totally disconnected (with no
  separation assumption on `B`), `{.apex}ᶜ` is totally disconnected, so `.apex` is a dispersion
  point of `CorkscrewDispersionTree B`.
* **Hausdorff and Urysohn separation.** Every pair of distinct points not both in stage `0` can be
  separated by open neighbourhoods with disjoint closures, unconditionally on `B`. Consequently
  `CorkscrewDispersionTree B` is Hausdorff whenever `B` is Hausdorff, and Urysohn whenever `B` is
  Urysohn.
* **Hereditary failure transfers.** Failure of `T2Space`, `T25Space`, or `RegularSpace` passes from
  `B` to `CorkscrewDispersionTree B` via the closed embedding `base`.
* **Disjoint-sum helpers.** `TotallyDisconnectedSpace` and `T25Space` for `X ⊕ Y`.

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

namespace S1ClusterCTree

open DoubleJones
open TychonoffCorkscrew (gluing)
open CorkscrewDispersionTree

/-! ### Disjoint-sum helpers -/

/-- A disjoint sum of two totally disconnected spaces is totally disconnected. -/
theorem totallyDisconnectedSpace_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y] :
    TotallyDisconnectedSpace (X ⊕ Y) := by
  refine (totallyDisconnectedSpace_iff _).mpr fun s _ hs x hx y hy ↦ ?_
  have hdisj : Disjoint (range (Sum.inl : X → X ⊕ Y)) (range (Sum.inr : Y → X ⊕ Y)) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    cases h
  have hcov : s ⊆ range (Sum.inl : X → X ⊕ Y) ∪ range (Sum.inr : Y → X ⊕ Y) := by
    intro z _
    cases z with
    | inl a => exact Or.inl ⟨a, rfl⟩
    | inr b => exact Or.inr ⟨b, rfl⟩
  cases x with
  | inl a =>
    have hsub : s ⊆ range (Sum.inl : X → X ⊕ Y) := by
      intro z hz
      by_contra hznot
      have hzinr : z ∈ range (Sum.inr : Y → X ⊕ Y) := (hcov hz).resolve_left hznot
      obtain ⟨w, -, hw1, hw2⟩ := hs _ _ IsOpenEmbedding.inl.isOpen_range
        IsOpenEmbedding.inr.isOpen_range hcov ⟨.inl a, hx, ⟨a, rfl⟩⟩ ⟨z, hz, hzinr⟩
      exact disjoint_left.mp hdisj hw1 hw2
    cases y with
    | inl b =>
      have hpre : IsPreconnected ((Sum.inl : X → X ⊕ Y) ⁻¹' s) := by
        rw [← (IsOpenEmbedding.inl (X := X) (Y := Y)).isInducing.isPreconnected_image,
          image_preimage_eq_of_subset hsub]
        exact hs
      have hab : a = b :=
        TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hpre hx hy
      exact congrArg Sum.inl hab
    | inr b =>
      obtain ⟨c, hc⟩ := hsub hy
      cases hc
  | inr a =>
    have hsub : s ⊆ range (Sum.inr : Y → X ⊕ Y) := by
      intro z hz
      by_contra hznot
      have hzinl : z ∈ range (Sum.inl : X → X ⊕ Y) := (hcov hz).resolve_right hznot
      obtain ⟨w, -, hw1, hw2⟩ := hs _ _ IsOpenEmbedding.inl.isOpen_range
        IsOpenEmbedding.inr.isOpen_range hcov ⟨z, hz, hzinl⟩ ⟨.inr a, hx, ⟨a, rfl⟩⟩
      exact disjoint_left.mp hdisj hw1 hw2
    cases y with
    | inl b =>
      obtain ⟨c, hc⟩ := hsub hy
      cases hc
    | inr b =>
      have hpre : IsPreconnected ((Sum.inr : Y → X ⊕ Y) ⁻¹' s) := by
        rw [← (IsOpenEmbedding.inr (X := X) (Y := Y)).isInducing.isPreconnected_image,
          image_preimage_eq_of_subset hsub]
        exact hs
      have hab : a = b :=
        TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hpre hx hy
      exact congrArg Sum.inr hab

/-- A disjoint sum of two Urysohn spaces is Urysohn. -/
theorem t25Space_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T25Space X] [T25Space Y] : T25Space (X ⊕ Y) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have hab : a ≠ b := fun h ↦ hxy (congrArg Sum.inl h)
      obtain ⟨U, hU, V, hV, hUV⟩ := exists_nhds_disjoint_closure hab
      obtain ⟨U₀, hU₀U, hU₀o, haU₀⟩ := mem_nhds_iff.mp hU
      obtain ⟨V₀, hV₀V, hV₀o, hbV₀⟩ := mem_nhds_iff.mp hV
      refine Filter.disjoint_iff.mpr ⟨closure (Sum.inl '' U₀),
        Filter.mem_lift' ((IsOpenEmbedding.inl.isOpenMap _ hU₀o).mem_nhds ⟨a, haU₀, rfl⟩),
        closure (Sum.inl '' V₀),
        Filter.mem_lift' ((IsOpenEmbedding.inl.isOpenMap _ hV₀o).mem_nhds ⟨b, hbV₀, rfl⟩), ?_⟩
      rw [IsClosedEmbedding.inl.closure_image_eq, IsClosedEmbedding.inl.closure_image_eq]
      exact disjoint_image_of_injective Sum.inl_injective
        (hUV.mono (closure_mono hU₀U) (closure_mono hV₀V))
    | inr b =>
      refine Filter.disjoint_iff.mpr ⟨closure (range (Sum.inl : X → X ⊕ Y)),
        Filter.mem_lift' (IsOpenEmbedding.inl.isOpen_range.mem_nhds ⟨a, rfl⟩),
        closure (range (Sum.inr : Y → X ⊕ Y)),
        Filter.mem_lift' (IsOpenEmbedding.inr.isOpen_range.mem_nhds ⟨b, rfl⟩), ?_⟩
      rw [IsClosedEmbedding.inl.isClosed_range.closure_eq,
        IsClosedEmbedding.inr.isClosed_range.closure_eq]
      refine disjoint_left.mpr ?_
      rintro _ ⟨u, rfl⟩ ⟨v, h⟩
      cases h
  | inr a =>
    cases y with
    | inl b =>
      refine Filter.disjoint_iff.mpr ⟨closure (range (Sum.inr : Y → X ⊕ Y)),
        Filter.mem_lift' (IsOpenEmbedding.inr.isOpen_range.mem_nhds ⟨a, rfl⟩),
        closure (range (Sum.inl : X → X ⊕ Y)),
        Filter.mem_lift' (IsOpenEmbedding.inl.isOpen_range.mem_nhds ⟨b, rfl⟩), ?_⟩
      rw [IsClosedEmbedding.inr.isClosed_range.closure_eq,
        IsClosedEmbedding.inl.isClosed_range.closure_eq]
      refine disjoint_left.mpr ?_
      rintro _ ⟨u, rfl⟩ ⟨v, h⟩
      cases h
    | inr b =>
      have hab : a ≠ b := fun h ↦ hxy (congrArg Sum.inr h)
      obtain ⟨U, hU, V, hV, hUV⟩ := exists_nhds_disjoint_closure hab
      obtain ⟨U₀, hU₀U, hU₀o, haU₀⟩ := mem_nhds_iff.mp hU
      obtain ⟨V₀, hV₀V, hV₀o, hbV₀⟩ := mem_nhds_iff.mp hV
      refine Filter.disjoint_iff.mpr ⟨closure (Sum.inr '' U₀),
        Filter.mem_lift' ((IsOpenEmbedding.inr.isOpenMap _ hU₀o).mem_nhds ⟨a, haU₀, rfl⟩),
        closure (Sum.inr '' V₀),
        Filter.mem_lift' ((IsOpenEmbedding.inr.isOpenMap _ hV₀o).mem_nhds ⟨b, hbV₀, rfl⟩), ?_⟩
      rw [IsClosedEmbedding.inr.closure_image_eq, IsClosedEmbedding.inr.closure_image_eq]
      exact disjoint_image_of_injective Sum.inr_injective
        (hUV.mono (closure_mono hU₀U) (closure_mono hV₀V))

/-- A space with a continuous injection into a Urysohn space is Urysohn. -/
theorem t25Space_of_injective_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T25Space Y] {f : X → Y} (hinj : Function.Injective f) (hf : Continuous f) : T25Space X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  exact (tendsto_lift'_closure_nhds hf x).disjoint (disjoint_lift'_closure_nhds.mpr (hinj.ne hxy))
    (tendsto_lift'_closure_nhds hf y)

/-! ### Open base hulls and dispersion point from total disconnectedness -/

section Tree

variable {B : Type} [TopologicalSpace B]

/-- For any open subset `A ⊆ B`, its descendant hull `baseHull A` is open in
`CorkscrewDispersionTree B`. -/
theorem isOpen_baseHull {A : Set B} (hA : IsOpen A) :
    IsOpen (baseHull A) := by
  refine isOpen_iff.mpr ⟨by simpa [base, baseHull, Node.root] using hA, fun w ↦ ?_⟩
  by_cases hw : w.root ∈ A
  · have hpre : copy w ⁻¹' baseHull A = {DoubleJones.Space.pos}ᶜ := by
      ext t
      cases t <;> simp [copy, baseHull, Node.root, hw]
    rw [hpre]
    exact isOpen_compl_singleton
  · have hpre : copy w ⁻¹' baseHull A = ∅ := by
      ext t
      cases t <;> simp [copy, baseHull, Node.root, hw]
    rw [hpre]
    exact isOpen_empty

/-- In the Tychonoff corkscrew, any ordinary point `.point k y` has a clopen neighbourhood avoiding
both ideal ends `.neg`, `.pos` and any specified other point `q`. -/
theorem exists_isClopen_point_avoiding (k : ℤ) (y : DeletedTychonoffPlank)
    (q : Cork) (hne : DoubleJones.Space.point k y ≠ q) :
    ∃ W : Set Cork, IsClopen W ∧ DoubleJones.Space.point k y ∈ W ∧
      DoubleJones.Space.neg ∉ W ∧ DoubleJones.Space.pos ∉ W ∧ q ∉ W := by
  obtain ⟨r, hr⟩ := gluing.surjective_quotient (.point k y)
  cases r with
  | neg => contradiction
  | pos => contradiction
  | layer n z =>
    have hpt : gluing.chart n z = DoubleJones.Space.point k y := hr
    obtain ⟨K, hK, hxK⟩ := DeletedTychonoffCorkscrew.exists_compact_mem_nhds_chart n z
    let _ : ScatteredSpace Cork := TychonoffCorkscrew.scatteredSpace
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let F : Set Cork := {DoubleJones.Space.neg, DoubleJones.Space.pos, q}
    have hFcl : IsClosed F := (show F.Finite by simp [F]).isClosed
    let O : Set Cork := interior K \ F
    have hO : IsOpen O := isOpen_interior.sdiff hFcl
    have hxO : DoubleJones.Space.point k y ∈ O := by
      refine ⟨mem_interior_iff_mem_nhds.mpr (hpt ▸ hxK), ?_⟩
      simp only [F, mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨?_, ?_, hne⟩ <;> intro h <;> cases h
    let xK : K := ⟨DoubleJones.Space.point k y, interior_subset hxO.1⟩
    obtain ⟨V, hV, hxV, hVO⟩ := exists_isClopen_mem_of_isOpen
      (hO.preimage (continuous_subtype_val (p := (· ∈ K)))) (show xK ∈ _ from hxO)
    let A : Set Cork := ((↑) : K → Cork) '' V
    have hAc : IsClosed A := hK.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hV.1
    obtain ⟨U, hU, heU⟩ := isOpen_induced_iff.mp hV.2
    have heA : A = U ∩ O := by
      ext p
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨show u ∈ Subtype.val ⁻¹' U from heU.symm ▸ hu, hVO hu⟩
      · rintro ⟨hpU, hpO⟩
        exact ⟨⟨p, interior_subset hpO.1⟩,
          heU ▸ (show (⟨p, interior_subset hpO.1⟩ : K) ∈ Subtype.val ⁻¹' U from hpU), rfl⟩
    refine ⟨A, ⟨hAc, heA ▸ hU.inter hO⟩, ⟨xK, hxV, rfl⟩, ?_, ?_, ?_⟩
    · rw [heA]
      exact fun h ↦ h.2.2 (Or.inl rfl)
    · rw [heA]
      exact fun h ↦ h.2.2 (Or.inr (Or.inl rfl))
    · rw [heA]
      exact fun h ↦ h.2.2 (Or.inr (Or.inr rfl))

/-- Projection from `{.apex}ᶜ` to `B` taking each node to its stage-`0` ancestor. -/
def toRoot : ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) → B
  | ⟨.apex, h⟩ => (h rfl).elim
  | ⟨.node w, _⟩ => w.root

/-- The stage-`0` ancestor projection `toRoot : {.apex}ᶜ → B` is continuous. -/
theorem continuous_toRoot : Continuous (toRoot (B := B)) := by
  refine continuous_def.mpr fun A hA ↦ ?_
  have heq : toRoot ⁻¹' A = ((↑) : ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) →
      CorkscrewDispersionTree B) ⁻¹' baseHull A := by
    ext ⟨x, hx⟩
    cases x with
    | apex => exact (hx rfl).elim
    | node w => rfl
  rw [heq]
  exact (isOpen_baseHull hA).preimage continuous_subtype_val

/-- Removing `.apex` leaves a totally disconnected subspace whenever `B` is totally disconnected. -/
theorem isTotallyDisconnected_compl_apex_of_totallyDisconnected [TotallyDisconnectedSpace B] :
    IsTotallyDisconnected ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) := by
  intro s hs hpre x hx y hy
  have hxa : x ≠ .apex := hs hx
  have hya : y ≠ .apex := hs hy
  let s' : Set ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) := Subtype.val ⁻¹' s
  have hpre' : IsPreconnected s' := by
    have hs_range : s ⊆ range (Subtype.val : ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) → _) :=
      fun z hz ↦ ⟨⟨z, hs hz⟩, rfl⟩
    rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset hs_range]
    exact hpre
  have hroot_sub : (toRoot '' s').Subsingleton :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _)
      (hpre'.image toRoot continuous_toRoot.continuousOn)
  cases x with
  | apex => exact (hxa rfl).elim
  | node u =>
    cases y with
    | apex => exact (hya rfl).elim
    | node v =>
      have hroot_eq : u.root = v.root :=
        hroot_sub ⟨⟨.node u, hxa⟩, hx, rfl⟩ ⟨⟨.node v, hya⟩, hy, rfl⟩
      by_contra huv_ne
      have huv : u ≠ v := fun h ↦ huv_ne (congrArg CorkscrewDispersionTree.node h)
      have hsep : ∀ u₁ u₂ : Node B, u₂.depth ≤ u₁.depth → u₁ ≠ u₂ → u₁.root = u₂.root →
          ∀ (hu₁ : (CorkscrewDispersionTree.node u₁) ∈ s)
            (hu₂ : (CorkscrewDispersionTree.node u₂) ∈ s), False := by
        intro u₁ u₂ hdep hne hr hu₁ hu₂
        cases u₁ with
        | base b₁ =>
          cases u₂ with
          | base b₂ => exact hne (congrArg Node.base hr)
          | child w k y => simp [Node.depth] at hdep
        | child w₀ k₀ y₀ =>
          cases hst : childStep w₀ u₂ with
          | none =>
            obtain ⟨W, hW, hpt, hneg, hpos, _⟩ :=
              exists_isClopen_point_avoiding k₀ y₀ DoubleJones.Space.neg (by intro h; cases h)
            let V : Set ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) :=
              Subtype.val ⁻¹' nodeHull w₀ W
            have hV : IsClopen V := isClopen_nodeHull w₀ hW hneg hpos
            have hu₁V : (⟨.node (.child w₀ k₀ y₀), hs hu₁⟩ : ({.apex}ᶜ : Set _)) ∈ V := by
              classical
              exact ⟨k₀, y₀, by simp [childStep], hpt⟩
            have hsubV : s' ⊆ V := hpre'.subset_isClopen hV ⟨_, hu₁, hu₁V⟩
            obtain ⟨k, y, hk, -⟩ := hsubV (show (⟨.node u₂, hs hu₂⟩ : ({.apex}ᶜ : Set _)) ∈ s'
              from hu₂)
            rw [hst] at hk
            cases hk
          | some p =>
            rcases p with ⟨k₁, y₁⟩
            have hne_pt : (DoubleJones.Space.point k₀ y₀ : Cork) ≠ .point k₁ y₁ := by
              intro heq
              cases heq
              exact hne (eq_child_of_childStep_eq_some_of_depth_le hst hdep).symm
            obtain ⟨W, hW, hpt, hneg, hpos, hnot⟩ :=
              exists_isClopen_point_avoiding k₀ y₀ (.point k₁ y₁) hne_pt
            let V : Set ({.apex}ᶜ : Set (CorkscrewDispersionTree B)) :=
              Subtype.val ⁻¹' nodeHull w₀ W
            have hV : IsClopen V := isClopen_nodeHull w₀ hW hneg hpos
            have hu₁V : (⟨.node (.child w₀ k₀ y₀), hs hu₁⟩ : ({.apex}ᶜ : Set _)) ∈ V := by
              classical
              exact ⟨k₀, y₀, by simp [childStep], hpt⟩
            have hsubV : s' ⊆ V := hpre'.subset_isClopen hV ⟨_, hu₁, hu₁V⟩
            obtain ⟨k, y, hk, hmem⟩ := hsubV (show (⟨.node u₂, hs hu₂⟩ : ({.apex}ᶜ : Set _)) ∈ s'
              from hu₂)
            rw [hst] at hk
            cases hk
            exact hnot hmem
      rcases le_total v.depth u.depth with hle | hle
      · exact hsep u v hle huv hroot_eq hx hy
      · exact hsep v u hle huv.symm hroot_eq.symm hy hx

/-- Whenever `B` is totally disconnected, `CorkscrewDispersionTree B` has `.apex` as a dispersion
point. -/
theorem hasDispersionPoint_of_totallyDisconnected [TotallyDisconnectedSpace B] :
    HasDispersionPoint (CorkscrewDispersionTree B) where
  isPreconnected_univ := isPreconnected_univ
  exists_point := ⟨.apex, isTotallyDisconnected_compl_apex_of_totallyDisconnected⟩

/-! ### Hausdorff and Urysohn separation -/

/-- Disjoint open neighbourhoods of `.neg` and `.pos` in `Cork` whose closures are disjoint. -/
private theorem exists_cork_end_sep :
    ∃ Aneg Apos : Set Cork, IsOpen Aneg ∧ IsOpen Apos ∧
      DoubleJones.Space.neg ∈ Aneg ∧ DoubleJones.Space.pos ∈ Apos ∧
      Disjoint (closure Aneg) (closure Apos) := by
  obtain ⟨s, hs, t, ht, hst⟩ :=
    exists_nhds_disjoint_closure (x := (DoubleJones.Space.neg : Cork))
      (y := DoubleJones.Space.pos) (by intro h; cases h)
  obtain ⟨Aneg, hAs, hAo, hAn⟩ := mem_nhds_iff.mp hs
  obtain ⟨Apos, hBt, hBo, hAp⟩ := mem_nhds_iff.mp ht
  exact ⟨Aneg, Apos, hAo, hBo, hAn, hAp, hst.mono (closure_mono hAs) (closure_mono hBt)⟩

omit [TopologicalSpace B] in
/-- Every point of `grow False S₀ (fun _ ↦ ∅) Tneg Tpos` is a node whose stage-`0` root lies in
`S₀`. -/
private theorem root_mem_of_mem_grow_base {S₀ : Set B} {Tneg Tpos : Node B → Set Cork}
    {x : CorkscrewDispersionTree B} (hx : x ∈ grow False S₀ (fun _ ↦ ∅) Tneg Tpos) :
    match x with
    | .apex => False
    | .node w => w.root ∈ S₀ := by
  let U : Set (CorkscrewDispersionTree B) :=
    {z | match z with | .apex => False | .node w => w.root ∈ S₀}
  have h : x ∈ U := grow_subset (U := U) False.elim (fun b hb ↦ hb) (fun _ _ _ h ↦ False.elim h)
    (fun _ _ _ hw _ ↦ hw) (fun _ _ _ h _ ↦ h.elim) hx
  cases x <;> exact h

/-- Two points `x, y` have open neighbourhoods contained in disjoint closed sets. -/
private def ClosedNhdSep (x y : CorkscrewDispersionTree B) : Prop :=
  ∃ O₁ O₂ F₁ F₂ : Set (CorkscrewDispersionTree B),
    IsOpen O₁ ∧ IsOpen O₂ ∧ IsClosed F₁ ∧ IsClosed F₂ ∧
    x ∈ O₁ ∧ y ∈ O₂ ∧ O₁ ⊆ F₁ ∧ O₂ ⊆ F₂ ∧ Disjoint F₁ F₂

private theorem ClosedNhdSep.symm {x y : CorkscrewDispersionTree B} (h : ClosedNhdSep x y) :
    ClosedNhdSep y x := by
  obtain ⟨O₁, O₂, F₁, F₂, hO₁, hO₂, hF₁, hF₂, hx, hy, hs₁, hs₂, hd⟩ := h
  exact ⟨O₂, O₁, F₂, F₁, hO₂, hO₁, hF₂, hF₁, hy, hx, hs₂, hs₁, hd.symm⟩

/-- Separating a child node from `.apex` by closed neighbourhoods. -/
private theorem sep_child_apex (w₀ : Node B) (k₀ : ℤ) (y₀ : DeletedTychonoffPlank) :
    ClosedNhdSep (CorkscrewDispersionTree.node (.child w₀ k₀ y₀)) .apex := by
  classical
  obtain ⟨Aneg, Apos, hAneg_o, hApos_o, hneg_mem, hpos_mem, hAdisj⟩ := exists_cork_end_sep
  have hneg_cl_disj_pos : DoubleJones.Space.pos ∉ closure Aneg :=
    fun h ↦ disjoint_left.mp hAdisj h (subset_closure hpos_mem)
  have hpos_cl_disj_neg : DoubleJones.Space.neg ∉ closure Apos :=
    fun h ↦ disjoint_left.mp hAdisj (subset_closure hneg_mem) h
  obtain ⟨W, hW, hpt, hWneg, hWpos, _⟩ :=
    exists_isClopen_point_avoiding k₀ y₀ DoubleJones.Space.neg (by intro h; cases h)
  let S₁ (w : Node B) : Set Cork := if w = w₀ then W else ∅
  have hS₁_clopen (w : Node B) : IsClopen (S₁ w) := by
    dsimp [S₁]
    split_ifs
    · exact hW
    · exact isClopen_empty
  have hS₁_ends (w : Node B) :
      DoubleJones.Space.neg ∉ S₁ w ∧ DoubleJones.Space.pos ∉ S₁ w := by
    dsimp [S₁]
    split_ifs
    · exact ⟨hWneg, hWpos⟩
    · exact ⟨id, id⟩
  let Tneg' (w : Node B) : Set Cork := Aneg \ S₁ w
  let Tpos' (w : Node B) : Set Cork := Apos \ S₁ w
  have hTneg_o (w : Node B) : IsOpen (Tneg' w) := hAneg_o.sdiff (hS₁_clopen w).1
  have hTpos_o (w : Node B) : IsOpen (Tpos' w) := hApos_o.sdiff (hS₁_clopen w).1
  have hTneg_sub (w : Node B) : closure (Tneg' w) ⊆ closure Aneg := closure_mono sdiff_subset
  have hTpos_sub (w : Node B) : closure (Tpos' w) ⊆ closure Apos := closure_mono sdiff_subset
  have hTneg_S (w : Node B) : Disjoint (S₁ w) (closure (Tneg' w)) :=
    disjoint_compl_right.mono_right
      (closure_minimal (sdiff_subset_compl _ _) (hS₁_clopen w).2.isClosed_compl)
  have hTpos_S (w : Node B) : Disjoint (S₁ w) (closure (Tpos' w)) :=
    disjoint_compl_right.mono_right
      (closure_minimal (sdiff_subset_compl _ _) (hS₁_clopen w).2.isClosed_compl)
  have hneg_op (w : Node B) :
      DoubleJones.Space.neg ∈ Tneg' w ∧ DoubleJones.Space.pos ∉ Tneg' w :=
    ⟨⟨hneg_mem, (hS₁_ends w).1⟩, fun h ↦ hneg_cl_disj_pos (subset_closure h.1)⟩
  have hpos_op (w : Node B) :
      DoubleJones.Space.pos ∈ Tpos' w ∧ DoubleJones.Space.neg ∉ Tpos' w :=
    ⟨⟨hpos_mem, (hS₁_ends w).2⟩, fun h ↦ hpos_cl_disj_neg (subset_closure h.1)⟩
  have hneg_cl (w : Node B) :
      DoubleJones.Space.neg ∈ closure (Tneg' w) ∧ DoubleJones.Space.pos ∉ closure (Tneg' w) :=
    ⟨subset_closure (hneg_op w).1, fun h ↦ hneg_cl_disj_pos (hTneg_sub w h)⟩
  have hpos_cl (w : Node B) :
      DoubleJones.Space.pos ∈ closure (Tpos' w) ∧ DoubleJones.Space.neg ∉ closure (Tpos' w) :=
    ⟨subset_closure (hpos_op w).1, fun h ↦ hpos_cl_disj_neg (hTpos_sub w h)⟩
  let O₁ := grow False ∅ S₁ Tneg' Tpos'
  let F₁ := grow False ∅ S₁ (fun w ↦ closure (Tneg' w)) (fun w ↦ closure (Tpos' w))
  let O₂ := grow True ∅ (fun _ ↦ ∅) Tneg' Tpos'
  let F₂ := grow True ∅ (fun _ ↦ ∅) (fun w ↦ closure (Tneg' w)) (fun w ↦ closure (Tpos' w))
  refine ⟨O₁, O₂, F₁, F₂,
    isOpen_grow hS₁_ends hneg_op hpos_op isOpen_empty (fun w ↦ (hS₁_clopen w).2) hTneg_o hTpos_o,
    isOpen_grow (fun _ ↦ ⟨id, id⟩) hneg_op hpos_op isOpen_empty (fun _ ↦ isOpen_empty)
      hTneg_o hTpos_o,
    isClosed_grow hS₁_ends hneg_cl hpos_cl isClosed_empty (fun w ↦ (hS₁_clopen w).1)
      (fun _ ↦ isClosed_closure) (fun _ ↦ isClosed_closure),
    isClosed_grow (fun _ ↦ ⟨id, id⟩) hneg_cl hpos_cl isClosed_empty (fun _ ↦ isClosed_empty)
      (fun _ ↦ isClosed_closure) (fun _ ↦ isClosed_closure),
    Reached.corkSeed w₀ k₀ y₀ (by simp [S₁, hpt]),
    Reached.apexSeed trivial,
    grow_mono id Subset.rfl (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure) (fun _ ↦ subset_closure),
    grow_mono id Subset.rfl (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure) (fun _ ↦ subset_closure),
    ?_⟩
  refine disjoint_left.mpr ?_
  refine grow_subset (U := F₂ᶜ) False.elim (fun _ h ↦ False.elim h) ?_ ?_ (fun _ _ _ h _ ↦ h.elim)
  · intro w k y hS hF₂
    cases (show Reached True ∅ (fun _ ↦ ∅) (fun w ↦ closure (Tneg' w))
        (fun w ↦ closure (Tpos' w)) (.node (.child w k y)) from hF₂) with
    | corkSeed _ _ _ h => exact h
    | childNeg _ _ _ _ ht => exact disjoint_left.mp (hTneg_S w) hS ht
    | childPos _ _ _ _ ht => exact disjoint_left.mp (hTpos_S w) hS ht
  · intro w k y hw ht hF₂
    cases (show Reached True ∅ (fun _ ↦ ∅) (fun w ↦ closure (Tneg' w))
        (fun w ↦ closure (Tpos' w)) (.node (.child w k y)) from hF₂) with
    | corkSeed _ _ _ h => exact h
    | childNeg _ _ _ hw₂ _ => exact hw hw₂
    | childPos _ _ _ _ ht₂ =>
      exact disjoint_left.mp hAdisj (hTneg_sub w ht) (hTpos_sub w ht₂)

/-- Separating a child node from a stage-`0` base point by closed neighbourhoods. -/
private theorem sep_child_base (w₀ : Node B) (k₀ : ℤ) (y₀ : DeletedTychonoffPlank) (b : B) :
    ClosedNhdSep (CorkscrewDispersionTree.node (.child w₀ k₀ y₀)) (base b) := by
  classical
  obtain ⟨Aneg, Apos, hAneg_o, hApos_o, hneg_mem, hpos_mem, hAdisj⟩ := exists_cork_end_sep
  have hneg_cl_disj_pos : DoubleJones.Space.pos ∉ closure Aneg :=
    fun h ↦ disjoint_left.mp hAdisj h (subset_closure hpos_mem)
  have hpos_cl_disj_neg : DoubleJones.Space.neg ∉ closure Apos :=
    fun h ↦ disjoint_left.mp hAdisj (subset_closure hneg_mem) h
  obtain ⟨W, hW, hpt, hWneg, hWpos, _⟩ :=
    exists_isClopen_point_avoiding k₀ y₀ DoubleJones.Space.neg (by intro h; cases h)
  let S₁ (w : Node B) : Set Cork := if w = w₀ then W else ∅
  have hS₁_clopen (w : Node B) : IsClopen (S₁ w) := by
    dsimp [S₁]
    split_ifs
    · exact hW
    · exact isClopen_empty
  have hS₁_ends (w : Node B) :
      DoubleJones.Space.neg ∉ S₁ w ∧ DoubleJones.Space.pos ∉ S₁ w := by
    dsimp [S₁]
    split_ifs
    · exact ⟨hWneg, hWpos⟩
    · exact ⟨id, id⟩
  let Tneg' (w : Node B) : Set Cork := Aneg \ S₁ w
  let Tpos' (w : Node B) : Set Cork := Apos \ S₁ w
  have hTneg_o (w : Node B) : IsOpen (Tneg' w) := hAneg_o.sdiff (hS₁_clopen w).1
  have hTpos_o (w : Node B) : IsOpen (Tpos' w) := hApos_o.sdiff (hS₁_clopen w).1
  have hTneg_sub (w : Node B) : closure (Tneg' w) ⊆ closure Aneg := closure_mono sdiff_subset
  have hTpos_sub (w : Node B) : closure (Tpos' w) ⊆ closure Apos := closure_mono sdiff_subset
  have hTneg_S (w : Node B) : Disjoint (S₁ w) (closure (Tneg' w)) :=
    disjoint_compl_right.mono_right
      (closure_minimal (sdiff_subset_compl _ _) (hS₁_clopen w).2.isClosed_compl)
  have hneg_op (w : Node B) :
      DoubleJones.Space.neg ∈ Tneg' w ∧ DoubleJones.Space.pos ∉ Tneg' w :=
    ⟨⟨hneg_mem, (hS₁_ends w).1⟩, fun h ↦ hneg_cl_disj_pos (subset_closure h.1)⟩
  have hpos_op (w : Node B) :
      DoubleJones.Space.pos ∈ Tpos' w ∧ DoubleJones.Space.neg ∉ Tpos' w :=
    ⟨⟨hpos_mem, (hS₁_ends w).2⟩, fun h ↦ hpos_cl_disj_neg (subset_closure h.1)⟩
  have hneg_cl (w : Node B) :
      DoubleJones.Space.neg ∈ closure (Tneg' w) ∧ DoubleJones.Space.pos ∉ closure (Tneg' w) :=
    ⟨subset_closure (hneg_op w).1, fun h ↦ hneg_cl_disj_pos (hTneg_sub w h)⟩
  have hpos_cl (w : Node B) :
      DoubleJones.Space.pos ∈ closure (Tpos' w) ∧ DoubleJones.Space.neg ∉ closure (Tpos' w) :=
    ⟨subset_closure (hpos_op w).1, fun h ↦ hpos_cl_disj_neg (hTpos_sub w h)⟩
  let O₁ := grow False ∅ S₁ Tneg' Tpos'
  let F₁ := grow False ∅ S₁ (fun w ↦ closure (Tneg' w)) (fun w ↦ closure (Tpos' w))
  let O₂ := grow False univ (fun _ ↦ ∅) Tneg' Tpos'
  let F₂ := grow False univ (fun _ ↦ ∅) (fun w ↦ closure (Tneg' w)) (fun w ↦ closure (Tpos' w))
  refine ⟨O₁, O₂, F₁, F₂,
    isOpen_grow hS₁_ends hneg_op hpos_op isOpen_empty (fun w ↦ (hS₁_clopen w).2) hTneg_o hTpos_o,
    isOpen_grow (fun _ ↦ ⟨id, id⟩) hneg_op hpos_op isOpen_univ (fun _ ↦ isOpen_empty)
      hTneg_o hTpos_o,
    isClosed_grow hS₁_ends hneg_cl hpos_cl isClosed_empty (fun w ↦ (hS₁_clopen w).1)
      (fun _ ↦ isClosed_closure) (fun _ ↦ isClosed_closure),
    isClosed_grow (fun _ ↦ ⟨id, id⟩) hneg_cl hpos_cl isClosed_univ (fun _ ↦ isClosed_empty)
      (fun _ ↦ isClosed_closure) (fun _ ↦ isClosed_closure),
    Reached.corkSeed w₀ k₀ y₀ (by simp [S₁, hpt]),
    Reached.baseSeed b trivial,
    grow_mono id Subset.rfl (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure) (fun _ ↦ subset_closure),
    grow_mono id Subset.rfl (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure) (fun _ ↦ subset_closure),
    ?_⟩
  refine disjoint_left.mpr ?_
  refine grow_subset (U := F₂ᶜ) False.elim (fun _ h ↦ False.elim h) ?_ ?_ (fun _ _ _ h _ ↦ h.elim)
  · intro w k y hS hF₂
    cases (show Reached False univ (fun _ ↦ ∅) (fun w ↦ closure (Tneg' w))
        (fun w ↦ closure (Tpos' w)) (.node (.child w k y)) from hF₂) with
    | corkSeed _ _ _ h => exact h
    | childNeg _ _ _ _ ht => exact disjoint_left.mp (hTneg_S w) hS ht
    | childPos _ _ _ h _ => exact h
  · intro w k y hw _ hF₂
    cases (show Reached False univ (fun _ ↦ ∅) (fun w ↦ closure (Tneg' w))
        (fun w ↦ closure (Tpos' w)) (.node (.child w k y)) from hF₂) with
    | corkSeed _ _ _ h => exact h
    | childNeg _ _ _ hw₂ _ => exact hw hw₂
    | childPos _ _ _ h _ => exact h

/-- Separating two distinct child nodes by closed neighbourhoods. -/
private theorem sep_child_child (w₀ : Node B) (k₀ : ℤ) (y₀ : DeletedTychonoffPlank)
    (w₁ : Node B) (k₁ : ℤ) (y₁ : DeletedTychonoffPlank)
    (hne : CorkscrewDispersionTree.node (.child w₀ k₀ y₀) ≠ .node (.child w₁ k₁ y₁)) :
    ClosedNhdSep (CorkscrewDispersionTree.node (.child w₀ k₀ y₀)) (.node (.child w₁ k₁ y₁)) := by
  classical
  obtain ⟨Aneg, Apos, hAneg_o, hApos_o, hneg_mem, hpos_mem, hAdisj⟩ := exists_cork_end_sep
  have hneg_cl_disj_pos : DoubleJones.Space.pos ∉ closure Aneg :=
    fun h ↦ disjoint_left.mp hAdisj h (subset_closure hpos_mem)
  have hpos_cl_disj_neg : DoubleJones.Space.neg ∉ closure Apos :=
    fun h ↦ disjoint_left.mp hAdisj (subset_closure hneg_mem) h
  let q : Cork := if w₁ = w₀ then DoubleJones.Space.point k₁ y₁ else DoubleJones.Space.neg
  have hqne : DoubleJones.Space.point k₀ y₀ ≠ q := by
    dsimp [q]
    split_ifs with hw
    · subst hw
      intro heq
      cases heq
      exact hne rfl
    · intro heq; cases heq
  obtain ⟨W₁, hW₁, hpt₁, hW₁neg, hW₁pos, hW₁q⟩ := exists_isClopen_point_avoiding k₀ y₀ q hqne
  obtain ⟨W₂', hW₂', hpt₂', hW₂'neg, hW₂'pos, _⟩ :=
    exists_isClopen_point_avoiding k₁ y₁ DoubleJones.Space.neg (by intro h; cases h)
  let W₂ : Set Cork := if w₁ = w₀ then W₂' \ W₁ else W₂'
  have hW₂ : IsClopen W₂ := by
    dsimp [W₂]
    split_ifs
    · exact hW₂'.diff hW₁
    · exact hW₂'
  have hpt₂ : DoubleJones.Space.point k₁ y₁ ∈ W₂ := by
    dsimp [W₂]
    split_ifs with hw
    · exact ⟨hpt₂', by simpa [q, hw] using hW₁q⟩
    · exact hpt₂'
  have hW₂neg : DoubleJones.Space.neg ∉ W₂ := by
    dsimp [W₂]
    split_ifs
    · exact fun h ↦ hW₂'neg h.1
    · exact hW₂'neg
  have hW₂pos : DoubleJones.Space.pos ∉ W₂ := by
    dsimp [W₂]
    split_ifs
    · exact fun h ↦ hW₂'pos h.1
    · exact hW₂'pos
  let S₁ (w : Node B) : Set Cork := if w = w₀ then W₁ else ∅
  let S₂ (w : Node B) : Set Cork := if w = w₁ then W₂ else ∅
  let E (w : Node B) : Set Cork := S₁ w ∪ S₂ w
  have hS₁_clopen (w : Node B) : IsClopen (S₁ w) := by
    dsimp [S₁]
    split_ifs
    · exact hW₁
    · exact isClopen_empty
  have hS₂_clopen (w : Node B) : IsClopen (S₂ w) := by
    dsimp [S₂]
    split_ifs
    · exact hW₂
    · exact isClopen_empty
  have hE_clopen (w : Node B) : IsClopen (E w) := (hS₁_clopen w).union (hS₂_clopen w)
  have hS₁_ends (w : Node B) : DoubleJones.Space.neg ∉ S₁ w ∧ DoubleJones.Space.pos ∉ S₁ w := by
    dsimp [S₁]
    split_ifs
    · exact ⟨hW₁neg, hW₁pos⟩
    · exact ⟨id, id⟩
  have hS₂_ends (w : Node B) : DoubleJones.Space.neg ∉ S₂ w ∧ DoubleJones.Space.pos ∉ S₂ w := by
    dsimp [S₂]
    split_ifs
    · exact ⟨hW₂neg, hW₂pos⟩
    · exact ⟨id, id⟩
  have hS₁S₂_disj (w : Node B) : Disjoint (S₁ w) (S₂ w) := by
    refine disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    have hw₀ : w = w₀ := by by_contra h; simp [S₁, h] at ht₁
    have hw₁ : w = w₁ := by by_contra h; simp [S₂, h] at ht₂
    have heq : w₁ = w₀ := hw₁.symm.trans hw₀
    subst hw₀
    have h1 : t ∈ W₁ := by simpa [S₁] using ht₁
    have h2 : t ∈ W₂ := by simpa [S₂, hw₁] using ht₂
    simp only [W₂, heq, ↓reduceIte, Set.mem_sdiff] at h2
    exact h2.2 h1
  let Tneg' (w : Node B) : Set Cork := Aneg \ E w
  let Tpos' (w : Node B) : Set Cork := Apos \ E w
  have hTneg_o (w : Node B) : IsOpen (Tneg' w) := hAneg_o.sdiff (hE_clopen w).1
  have hTpos_o (w : Node B) : IsOpen (Tpos' w) := hApos_o.sdiff (hE_clopen w).1
  have hTneg_sub (w : Node B) : closure (Tneg' w) ⊆ closure Aneg := closure_mono sdiff_subset
  have hTpos_sub (w : Node B) : closure (Tpos' w) ⊆ closure Apos := closure_mono sdiff_subset
  have hTneg_E (w : Node B) : Disjoint (E w) (closure (Tneg' w)) :=
    disjoint_compl_right.mono_right
      (closure_minimal (sdiff_subset_compl _ _) (hE_clopen w).2.isClosed_compl)
  have hneg_op (w : Node B) :
      DoubleJones.Space.neg ∈ Tneg' w ∧ DoubleJones.Space.pos ∉ Tneg' w :=
    ⟨⟨hneg_mem, fun h ↦ h.elim (hS₁_ends w).1 (hS₂_ends w).1⟩,
      fun h ↦ hneg_cl_disj_pos (subset_closure h.1)⟩
  have hpos_op (w : Node B) :
      DoubleJones.Space.pos ∈ Tpos' w ∧ DoubleJones.Space.neg ∉ Tpos' w :=
    ⟨⟨hpos_mem, fun h ↦ h.elim (hS₁_ends w).2 (hS₂_ends w).2⟩,
      fun h ↦ hpos_cl_disj_neg (subset_closure h.1)⟩
  have hneg_cl (w : Node B) :
      DoubleJones.Space.neg ∈ closure (Tneg' w) ∧ DoubleJones.Space.pos ∉ closure (Tneg' w) :=
    ⟨subset_closure (hneg_op w).1, fun h ↦ hneg_cl_disj_pos (hTneg_sub w h)⟩
  have hpos_cl (w : Node B) :
      DoubleJones.Space.pos ∈ closure (Tpos' w) ∧ DoubleJones.Space.neg ∉ closure (Tpos' w) :=
    ⟨subset_closure (hpos_op w).1, fun h ↦ hpos_cl_disj_neg (hTpos_sub w h)⟩
  let O₁ := grow False ∅ S₁ Tneg' Tpos'
  let F₁ := grow False ∅ S₁ (fun w ↦ closure (Tneg' w)) (fun w ↦ closure (Tpos' w))
  let O₂ := grow False ∅ S₂ Tneg' Tpos'
  let F₂ := grow False ∅ S₂ (fun w ↦ closure (Tneg' w)) (fun w ↦ closure (Tpos' w))
  refine ⟨O₁, O₂, F₁, F₂,
    isOpen_grow hS₁_ends hneg_op hpos_op isOpen_empty (fun w ↦ (hS₁_clopen w).2) hTneg_o hTpos_o,
    isOpen_grow hS₂_ends hneg_op hpos_op isOpen_empty (fun w ↦ (hS₂_clopen w).2) hTneg_o hTpos_o,
    isClosed_grow hS₁_ends hneg_cl hpos_cl isClosed_empty (fun w ↦ (hS₁_clopen w).1)
      (fun _ ↦ isClosed_closure) (fun _ ↦ isClosed_closure),
    isClosed_grow hS₂_ends hneg_cl hpos_cl isClosed_empty (fun w ↦ (hS₂_clopen w).1)
      (fun _ ↦ isClosed_closure) (fun _ ↦ isClosed_closure),
    Reached.corkSeed w₀ k₀ y₀ (by simp [S₁, hpt₁]),
    Reached.corkSeed w₁ k₁ y₁ (by simp [S₂, hpt₂]),
    grow_mono id Subset.rfl (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure) (fun _ ↦ subset_closure),
    grow_mono id Subset.rfl (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure) (fun _ ↦ subset_closure),
    ?_⟩
  refine disjoint_left.mpr ?_
  refine grow_subset (U := F₂ᶜ) False.elim (fun _ h ↦ False.elim h) ?_ ?_ (fun _ _ _ h _ ↦ h.elim)
  · intro w k y hS hF₂
    cases (show Reached False ∅ S₂ (fun w ↦ closure (Tneg' w))
        (fun w ↦ closure (Tpos' w)) (.node (.child w k y)) from hF₂) with
    | corkSeed _ _ _ hS₂ => exact disjoint_left.mp (hS₁S₂_disj w) hS hS₂
    | childNeg _ _ _ _ ht => exact disjoint_left.mp (hTneg_E w) (Or.inl hS) ht
    | childPos _ _ _ h _ => exact h
  · intro w k y hw ht hF₂
    cases (show Reached False ∅ S₂ (fun w ↦ closure (Tneg' w))
        (fun w ↦ closure (Tpos' w)) (.node (.child w k y)) from hF₂) with
    | corkSeed _ _ _ hS₂ => exact disjoint_left.mp (hTneg_E w) (Or.inr hS₂) ht
    | childNeg _ _ _ hw₂ _ => exact hw hw₂
    | childPos _ _ _ h _ => exact h

/-- Separating `.apex` from a stage-`0` base point by closed neighbourhoods. -/
private theorem sep_apex_base (b : B) :
    ClosedNhdSep (CorkscrewDispersionTree.apex : CorkscrewDispersionTree B) (base b) := by
  obtain ⟨Aneg, Apos, hAneg_o, hApos_o, hneg_mem, hpos_mem, hAdisj⟩ := exists_cork_end_sep
  have hneg_cl_disj_pos : DoubleJones.Space.pos ∉ closure Aneg :=
    fun h ↦ disjoint_left.mp hAdisj h (subset_closure hpos_mem)
  have hpos_cl_disj_neg : DoubleJones.Space.neg ∉ closure Apos :=
    fun h ↦ disjoint_left.mp hAdisj (subset_closure hneg_mem) h
  have hneg_op : DoubleJones.Space.neg ∈ Aneg ∧ DoubleJones.Space.pos ∉ Aneg :=
    ⟨hneg_mem, fun h ↦ hneg_cl_disj_pos (subset_closure h)⟩
  have hpos_op : DoubleJones.Space.pos ∈ Apos ∧ DoubleJones.Space.neg ∉ Apos :=
    ⟨hpos_mem, fun h ↦ hpos_cl_disj_neg (subset_closure h)⟩
  have hneg_cl : DoubleJones.Space.neg ∈ closure Aneg ∧ DoubleJones.Space.pos ∉ closure Aneg :=
    ⟨subset_closure hneg_mem, hneg_cl_disj_pos⟩
  have hpos_cl : DoubleJones.Space.pos ∈ closure Apos ∧ DoubleJones.Space.neg ∉ closure Apos :=
    ⟨subset_closure hpos_mem, hpos_cl_disj_neg⟩
  let O₁ : Set (CorkscrewDispersionTree B) := grow True (∅ : Set B) (fun _ ↦ ∅)
    (fun _ ↦ Aneg) (fun _ ↦ Apos)
  let F₁ : Set (CorkscrewDispersionTree B) := grow True (∅ : Set B) (fun _ ↦ ∅)
    (fun _ ↦ closure Aneg) (fun _ ↦ closure Apos)
  let O₂ : Set (CorkscrewDispersionTree B) := grow False (univ : Set B) (fun _ ↦ ∅)
    (fun _ ↦ Aneg) (fun _ ↦ Apos)
  let F₂ : Set (CorkscrewDispersionTree B) := grow False (univ : Set B) (fun _ ↦ ∅)
    (fun _ ↦ closure Aneg) (fun _ ↦ closure Apos)
  refine ⟨O₁, O₂, F₁, F₂,
    isOpen_grow (fun _ ↦ ⟨id, id⟩) (fun _ ↦ hneg_op) (fun _ ↦ hpos_op) isOpen_empty
      (fun _ ↦ isOpen_empty) (fun _ ↦ hAneg_o) (fun _ ↦ hApos_o),
    isOpen_grow (fun _ ↦ ⟨id, id⟩) (fun _ ↦ hneg_op) (fun _ ↦ hpos_op) isOpen_univ
      (fun _ ↦ isOpen_empty) (fun _ ↦ hAneg_o) (fun _ ↦ hApos_o),
    isClosed_grow (fun _ ↦ ⟨id, id⟩) (fun _ ↦ hneg_cl) (fun _ ↦ hpos_cl) isClosed_empty
      (fun _ ↦ isClosed_empty) (fun _ ↦ isClosed_closure) (fun _ ↦ isClosed_closure),
    isClosed_grow (fun _ ↦ ⟨id, id⟩) (fun _ ↦ hneg_cl) (fun _ ↦ hpos_cl) isClosed_univ
      (fun _ ↦ isClosed_empty) (fun _ ↦ isClosed_closure) (fun _ ↦ isClosed_closure),
    Reached.apexSeed trivial,
    Reached.baseSeed b trivial,
    grow_mono id Subset.rfl (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure) (fun _ ↦ subset_closure),
    grow_mono id Subset.rfl (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure) (fun _ ↦ subset_closure),
    ?_⟩
  refine disjoint_right.mpr ?_
  refine grow_subset (U := F₁ᶜ) False.elim ?_ (fun _ _ _ h ↦ False.elim h) ?_
    (fun _ _ _ h _ ↦ h.elim)
  · intro b₀ _ hF₁
    cases (show Reached True ∅ (fun _ ↦ ∅) (fun _ ↦ closure Aneg) (fun _ ↦ closure Apos)
      (base b₀) from hF₁) with
    | baseSeed _ h => exact h
  · intro w k y hw ht hF₁
    cases (show Reached True ∅ (fun _ ↦ ∅) (fun _ ↦ closure Aneg) (fun _ ↦ closure Apos)
        (.node (.child w k y)) from hF₁) with
    | corkSeed _ _ _ h => exact h
    | childNeg _ _ _ hw₁ _ => exact hw hw₁
    | childPos _ _ _ _ ht₁ => exact disjoint_left.mp hAdisj ht ht₁

/-- Any two distinct points of `CorkscrewDispersionTree B` that are not both in stage `0` have open
neighbourhoods with disjoint closed supersets (hence disjoint closures). -/
private theorem exists_closed_nhds_sep_non_base {x y : CorkscrewDispersionTree B} (hxy : x ≠ y)
    (hnb : ¬∃ b₁ b₂ : B, x = base b₁ ∧ y = base b₂) : ClosedNhdSep x y := by
  cases x with
  | apex =>
    cases y with
    | apex => exact (hxy rfl).elim
    | node u =>
      cases u with
      | base b => exact sep_apex_base b
      | child w₀ k₀ y₀ => exact (sep_child_apex w₀ k₀ y₀).symm
  | node u =>
    cases u with
    | base b₁ =>
      cases y with
      | apex => exact (sep_apex_base b₁).symm
      | node v =>
        cases v with
        | base b₂ => exact (hnb ⟨b₁, b₂, rfl, rfl⟩).elim
        | child w₀ k₀ y₀ => exact (sep_child_base w₀ k₀ y₀ b₁).symm
    | child w₀ k₀ y₀ =>
      cases y with
      | apex => exact sep_child_apex w₀ k₀ y₀
      | node v =>
        cases v with
        | base b => exact sep_child_base w₀ k₀ y₀ b
        | child w₁ k₁ y₁ => exact sep_child_child w₀ k₀ y₀ w₁ k₁ y₁ hxy

/-- If `B` is Hausdorff, then `CorkscrewDispersionTree B` is Hausdorff. -/
theorem t2Space_of_t2Space [T2Space B] : T2Space (CorkscrewDispersionTree B) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  by_cases hbase : ∃ b₁ b₂ : B, x = base b₁ ∧ y = base b₂
  · obtain ⟨b₁, b₂, rfl, rfl⟩ := hbase
    have hb : b₁ ≠ b₂ := fun h ↦ hxy (congrArg base h)
    obtain ⟨U, V, hU, hV, hb₁, hb₂, hUV⟩ := t2_separation hb
    refine ⟨baseHull U, baseHull V, isOpen_baseHull hU, isOpen_baseHull hV, hb₁, hb₂, ?_⟩
    refine disjoint_left.mpr fun z hzU hzV ↦ ?_
    cases z with
    | apex => exact hzU
    | node w => exact disjoint_left.mp hUV hzU hzV
  · obtain ⟨O₁, O₂, F₁, F₂, hO₁, hO₂, -, -, hx₁, hy₂, hs₁, hs₂, hd⟩ :=
      exists_closed_nhds_sep_non_base hxy hbase
    exact ⟨O₁, O₂, hO₁, hO₂, hx₁, hy₂, hd.mono hs₁ hs₂⟩

/-- If `B` is Urysohn, then `CorkscrewDispersionTree B` is Urysohn. -/
theorem t25Space_of_t25Space [T25Space B] : T25Space (CorkscrewDispersionTree B) := by
  refine ⟨fun x y hxy ↦ ?_⟩
  by_cases hbase : ∃ b₁ b₂ : B, x = base b₁ ∧ y = base b₂
  · obtain ⟨b₁, b₂, rfl, rfl⟩ := hbase
    have hb : b₁ ≠ b₂ := fun h ↦ hxy (congrArg base h)
    obtain ⟨U, hU, V, hV, hUV⟩ := exists_nhds_disjoint_closure hb
    obtain ⟨U₀, hU₀U, hU₀o, hb₁⟩ := mem_nhds_iff.mp hU
    obtain ⟨V₀, hV₀V, hV₀o, hb₂⟩ := mem_nhds_iff.mp hV
    obtain ⟨Aneg, Apos, hAneg_o, hApos_o, hneg_mem, hpos_mem, hAdisj⟩ := exists_cork_end_sep
    have hneg_cl_disj_pos : DoubleJones.Space.pos ∉ closure Aneg :=
      fun h ↦ disjoint_left.mp hAdisj h (subset_closure hpos_mem)
    have hpos_cl_disj_neg : DoubleJones.Space.neg ∉ closure Apos :=
      fun h ↦ disjoint_left.mp hAdisj (subset_closure hneg_mem) h
    have hneg_op : DoubleJones.Space.neg ∈ Aneg ∧ DoubleJones.Space.pos ∉ Aneg :=
      ⟨hneg_mem, fun h ↦ hneg_cl_disj_pos (subset_closure h)⟩
    have hpos_op : DoubleJones.Space.pos ∈ Apos ∧ DoubleJones.Space.neg ∉ Apos :=
      ⟨hpos_mem, fun h ↦ hpos_cl_disj_neg (subset_closure h)⟩
    have hneg_cl :
        DoubleJones.Space.neg ∈ closure Aneg ∧ DoubleJones.Space.pos ∉ closure Aneg :=
      ⟨subset_closure hneg_mem, hneg_cl_disj_pos⟩
    have hpos_cl :
        DoubleJones.Space.pos ∈ closure Apos ∧ DoubleJones.Space.neg ∉ closure Apos :=
      ⟨subset_closure hpos_mem, hpos_cl_disj_neg⟩
    let O₁ := grow False U₀ (fun _ ↦ ∅) (fun _ ↦ Aneg) (fun _ ↦ Apos)
    let F₁ := grow False (closure U₀) (fun _ ↦ ∅) (fun _ ↦ closure Aneg) (fun _ ↦ closure Apos)
    let O₂ := grow False V₀ (fun _ ↦ ∅) (fun _ ↦ Aneg) (fun _ ↦ Apos)
    let F₂ := grow False (closure V₀) (fun _ ↦ ∅) (fun _ ↦ closure Aneg) (fun _ ↦ closure Apos)
    have hO₁ : IsOpen O₁ := isOpen_grow (fun _ ↦ ⟨id, id⟩) (fun _ ↦ hneg_op) (fun _ ↦ hpos_op)
      hU₀o (fun _ ↦ isOpen_empty) (fun _ ↦ hAneg_o) (fun _ ↦ hApos_o)
    have hO₂ : IsOpen O₂ := isOpen_grow (fun _ ↦ ⟨id, id⟩) (fun _ ↦ hneg_op) (fun _ ↦ hpos_op)
      hV₀o (fun _ ↦ isOpen_empty) (fun _ ↦ hAneg_o) (fun _ ↦ hApos_o)
    have hF₁ : IsClosed F₁ := isClosed_grow (fun _ ↦ ⟨id, id⟩) (fun _ ↦ hneg_cl) (fun _ ↦ hpos_cl)
      isClosed_closure (fun _ ↦ isClosed_empty) (fun _ ↦ isClosed_closure)
      (fun _ ↦ isClosed_closure)
    have hF₂ : IsClosed F₂ := isClosed_grow (fun _ ↦ ⟨id, id⟩) (fun _ ↦ hneg_cl) (fun _ ↦ hpos_cl)
      isClosed_closure (fun _ ↦ isClosed_empty) (fun _ ↦ isClosed_closure)
      (fun _ ↦ isClosed_closure)
    have hsub₁ : closure O₁ ⊆ F₁ := closure_minimal
      (grow_mono id subset_closure (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure)
        (fun _ ↦ subset_closure)) hF₁
    have hsub₂ : closure O₂ ⊆ F₂ := closure_minimal
      (grow_mono id subset_closure (fun _ ↦ Subset.rfl) (fun _ ↦ subset_closure)
        (fun _ ↦ subset_closure)) hF₂
    have hdF : Disjoint F₁ F₂ := by
      refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
      have h1 := root_mem_of_mem_grow_base hz₁
      have h2 := root_mem_of_mem_grow_base hz₂
      cases z with
      | apex => exact h1
      | node w => exact disjoint_left.mp hUV (closure_mono hU₀U h1) (closure_mono hV₀V h2)
    exact Filter.disjoint_iff.mpr ⟨closure O₁,
      Filter.mem_lift' (hO₁.mem_nhds (Reached.baseSeed b₁ hb₁)),
      closure O₂,
      Filter.mem_lift' (hO₂.mem_nhds (Reached.baseSeed b₂ hb₂)),
      hdF.mono hsub₁ hsub₂⟩
  · obtain ⟨O₁, O₂, F₁, F₂, hO₁, hO₂, hF₁, hF₂, hx₁, hy₂, hs₁, hs₂, hd⟩ :=
      exists_closed_nhds_sep_non_base hxy hbase
    exact Filter.disjoint_iff.mpr ⟨closure O₁,
      Filter.mem_lift' (hO₁.mem_nhds hx₁),
      closure O₂,
      Filter.mem_lift' (hO₂.mem_nhds hy₂),
      hd.mono (closure_minimal hs₁ hF₁) (closure_minimal hs₂ hF₂)⟩

/-! ### Hereditary separation-failure transfers -/

/-- Failure of Hausdorffness passes from `B` to `CorkscrewDispersionTree B`. -/
theorem not_t2Space_of_not (hB : ¬T2Space B) : ¬T2Space (CorkscrewDispersionTree B) := fun _ ↦
  hB (T2Space.of_injective_continuous (f := base (B := B)) base_injective continuous_base)

/-- Failure of Urysohn separation passes from `B` to `CorkscrewDispersionTree B`. -/
theorem not_t25Space_of_not (hB : ¬T25Space B) : ¬T25Space (CorkscrewDispersionTree B) := fun _ ↦
  hB (t25Space_of_injective_continuous (f := base (B := B)) base_injective continuous_base)

/-- Failure of regularity passes from `B` to `CorkscrewDispersionTree B`. -/
theorem not_regularSpace_of_not (hB : ¬RegularSpace B) :
    ¬RegularSpace (CorkscrewDispersionTree B) := fun _ ↦
  hB isClosedEmbedding_base.isInducing.regularSpace

end Tree

end S1ClusterCTree

end TopologyByExample
