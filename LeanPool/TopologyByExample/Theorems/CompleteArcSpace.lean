/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Metrizable.Basic
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.PathToArc

/-!
# The complete arc space over a topological space

Given any topological space `X`, `CompleteArcSpace X` adjoins an open unit interval `(0, 1)`
between every ordered pair of distinct points of `X`. A subset `W` is open if its trace on `X` is
open, its trace on every open edge is open, every vertex in `W` has a collar inside `W` on every
incident edge, and every vertex in `W` has an open neighbourhood in `X` all of whose internal edges
lie in `W`.

## Main results

* `TopologyByExample.CompleteArcSpace.isClosedEmbedding_vertex`: `X` embeds as a closed subspace
  of `CompleteArcSpace X`.
* `TopologyByExample.CompleteArcSpace.isOpenEmbedding_edgePt`: each open edge embeds openly.
* `TopologyByExample.CompleteArcSpace.t2Space`: `CompleteArcSpace X` preserves Hausdorffness.
* `TopologyByExample.CompleteArcSpace.normalSpace`: `CompleteArcSpace X` preserves normality.
* `TopologyByExample.CompleteArcSpace.completelyNormalSpace`: `CompleteArcSpace X` preserves
  complete normality.
* `TopologyByExample.CompleteArcSpace.pathPreconnectedSpace`,
  `TopologyByExample.CompleteArcSpace.pathConnectedSpace`,
  `TopologyByExample.CompleteArcSpace.connectedSpace`,
  `TopologyByExample.CompleteArcSpace.locallyPathConnectedSpace`,
  `TopologyByExample.CompleteArcSpace.arcConnectedSpace`,
  `TopologyByExample.CompleteArcSpace.locallyArcConnectedSpace`: connectedness and local
  connectedness properties of `CompleteArcSpace X`.
* `TopologyByExample.CompleteArcSpace.not_countablyMetacompactSpace_of_not`,
  `TopologyByExample.CompleteArcSpace.not_completelyNormalSpace_of_not`,
  `TopologyByExample.CompleteArcSpace.not_perfectlyNormalSpace_of_not`: closed-hereditary
  failures pass from `X` to `CompleteArcSpace X`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

namespace CompleteArcSpace

/-- Ordered pairs of distinct points of `X`, indexing the open arcs of `CompleteArcSpace X`. -/
abbrev Edge (X : Type*) : Type _ := { p : X × X // p.1 ≠ p.2 }

/-- The open unit interval `(0, 1)`. -/
abbrev OpenI : Type := Set.Ioo (0 : ℝ) 1

end CompleteArcSpace

/-- The complete arc space over `X`, joining every ordered pair of distinct points of `X` by an
open unit interval. -/
def CompleteArcSpace (X : Type*) : Type _ :=
  X ⊕ (CompleteArcSpace.Edge X × CompleteArcSpace.OpenI)

namespace CompleteArcSpace

variable {X : Type*}

/-- Inclusion of the vertex set `X` into `CompleteArcSpace X`. -/
def vertex (x : X) : CompleteArcSpace X := Sum.inl x

/-- Inclusion of an open edge interior `OpenI` along `e : Edge X`. -/
def edgePt (e : Edge X) (t : OpenI) : CompleteArcSpace X := Sum.inr (e, t)

theorem vertex_injective : Function.Injective (vertex : X → CompleteArcSpace X) :=
  Sum.inl_injective

theorem edgePt_injective (e : Edge X) : Function.Injective (edgePt e) :=
  fun _ _ h ↦ Prod.mk.inj (Sum.inr.inj h) |>.2

theorem vertex_ne_edgePt (x : X) (e : Edge X) (t : OpenI) : vertex x ≠ edgePt e t :=
  Sum.inl_ne_inr

theorem edgePt_eq_iff {e₁ e₂ : Edge X} {t₁ t₂ : OpenI} :
    edgePt e₁ t₁ = edgePt e₂ t₂ ↔ e₁ = e₂ ∧ t₁ = t₂ :=
  ⟨fun h ↦ Prod.mk.inj (Sum.inr.inj h), fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩

instance nonempty [Nonempty X] : Nonempty (CompleteArcSpace X) :=
  ⟨vertex (Classical.arbitrary X)⟩

instance nontrivial [Nontrivial X] : Nontrivial (CompleteArcSpace X) :=
  vertex_injective.nontrivial

/-! ### Topology on `CompleteArcSpace X` -/

variable [TopologicalSpace X]

/-- The open-set predicate defining the topology on `CompleteArcSpace X`. -/
def IsOpenSet (W : Set (CompleteArcSpace X)) : Prop :=
  IsOpen (vertex ⁻¹' W) ∧
  (∀ e : Edge X, IsOpen (edgePt e ⁻¹' W)) ∧
  (∀ x, vertex x ∈ W → ∀ y (hxy : x ≠ y),
    (∃ ε : ℝ, 0 < ε ∧ ∀ t : OpenI, t.val < ε → edgePt ⟨(x, y), hxy⟩ t ∈ W) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ t : OpenI, 1 - ε < t.val → edgePt ⟨(y, x), hxy.symm⟩ t ∈ W)) ∧
  (∀ x, vertex x ∈ W → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ vertex ⁻¹' W ∧
    ∀ u ∈ U, ∀ v ∈ U, ∀ (huv : u ≠ v), ∀ t : OpenI, edgePt ⟨(u, v), huv⟩ t ∈ W)

instance instTopologicalSpace : TopologicalSpace (CompleteArcSpace X) where
  IsOpen := IsOpenSet
  isOpen_univ := by
    refine ⟨isOpen_univ, fun _ ↦ isOpen_univ, fun _ _ _ _ ↦ ⟨⟨1, one_pos, fun _ _ ↦ trivial⟩,
      ⟨1, one_pos, fun _ _ ↦ trivial⟩⟩, fun _ _ ↦ ⟨univ, isOpen_univ, trivial, subset_univ _,
      fun _ _ _ _ _ _ ↦ trivial⟩⟩
  isOpen_inter W₁ W₂ h₁ h₂ := by
    refine ⟨h₁.1.inter h₂.1, fun e ↦ (h₁.2.1 e).inter (h₂.2.1 e), fun x hx y hxy ↦ ?_,
      fun x hx ↦ ?_⟩
    · obtain ⟨⟨ε₁, hε₁, h₁out⟩, ⟨δ₁, hδ₁, h₁in⟩⟩ := h₁.2.2.1 x hx.1 y hxy
      obtain ⟨⟨ε₂, hε₂, h₂out⟩, ⟨δ₂, hδ₂, h₂in⟩⟩ := h₂.2.2.1 x hx.2 y hxy
      refine ⟨⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht ↦
        ⟨h₁out t (lt_of_lt_of_le ht (min_le_left _ _)),
         h₂out t (lt_of_lt_of_le ht (min_le_right _ _))⟩⟩,
        ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦
          ⟨h₁in t (by linarith [min_le_left δ₁ δ₂]),
           h₂in t (by linarith [min_le_right δ₁ δ₂])⟩⟩⟩
    · obtain ⟨U₁, hU₁, hx₁, hsub₁, hedge₁⟩ := h₁.2.2.2 x hx.1
      obtain ⟨U₂, hU₂, hx₂, hsub₂, hedge₂⟩ := h₂.2.2.2 x hx.2
      exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩,
        inter_subset_inter hsub₁ hsub₂,
        fun u hu v hv huv t ↦ ⟨hedge₁ u hu.1 v hv.1 huv t, hedge₂ u hu.2 v hv.2 huv t⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun e ↦ ?_, fun x hx y hxy ↦ ?_, fun x hx ↦ ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun W hW ↦ (hS W hW).1
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun W hW ↦ (hS W hW).2.1 e
    · obtain ⟨W, hW, hxW⟩ := mem_sUnion.1 hx
      obtain ⟨⟨ε₁, hε₁, hout⟩, ⟨ε₂, hε₂, hin⟩⟩ := (hS W hW).2.2.1 x hxW y hxy
      exact ⟨⟨ε₁, hε₁, fun t ht ↦ mem_sUnion.2 ⟨W, hW, hout t ht⟩⟩,
        ⟨ε₂, hε₂, fun t ht ↦ mem_sUnion.2 ⟨W, hW, hin t ht⟩⟩⟩
    · obtain ⟨W, hW, hxW⟩ := mem_sUnion.1 hx
      obtain ⟨U, hU, hxU, hsub, hedge⟩ := (hS W hW).2.2.2 x hxW
      exact ⟨U, hU, hxU, hsub.trans (preimage_mono (subset_sUnion_of_mem hW)),
        fun u hu v hv huv t ↦ mem_sUnion.2 ⟨W, hW, hedge u hu v hv huv t⟩⟩

theorem isOpen_iff {W : Set (CompleteArcSpace X)} : IsOpen W ↔ IsOpenSet W := Iff.rfl

theorem continuous_vertex : Continuous (vertex : X → CompleteArcSpace X) :=
  continuous_def.2 fun _ hW ↦ hW.1

theorem continuous_edgePt (e : Edge X) : Continuous (edgePt e) :=
  continuous_def.2 fun _ hW ↦ hW.2.1 e

/-- A set containing no vertices is open whenever its trace on every open edge is open. -/
theorem isOpen_of_disjoint_range_vertex {W : Set (CompleteArcSpace X)}
    (hdisj : ∀ x, vertex x ∉ W) (hedge : ∀ e : Edge X, IsOpen (edgePt e ⁻¹' W)) :
    IsOpen W := by
  refine ⟨?_, hedge, fun x hx ↦ (hdisj x hx).elim, fun x hx ↦ (hdisj x hx).elim⟩
  have hpre : vertex ⁻¹' W = ∅ := eq_empty_of_forall_notMem hdisj
  rw [hpre]
  exact isOpen_empty

/-- A general open neighbourhood of `vertex '' U`: it contains all internal edges inside the
sub-neighbourhoods `N x` (`x ∈ U`) and collars of width `ε u v` around endpoints in `U`. -/
def halfEdgeNbhd (U : Set X) (N : X → Set X) (ε : X → X → ℝ) : Set (CompleteArcSpace X) :=
  { z | match z with
    | Sum.inl x => x ∈ U
    | Sum.inr (e, t) =>
      (∃ x ∈ U, e.val.1 ∈ N x ∧ e.val.2 ∈ N x) ∨
      (e.val.1 ∈ U ∧ t.val < ε e.val.1 e.val.2) ∨
      (e.val.2 ∈ U ∧ 1 - ε e.val.2 e.val.1 < t.val) }

omit [TopologicalSpace X] in
theorem preimage_vertex_halfEdgeNbhd (U : Set X) (N : X → Set X) (ε : X → X → ℝ) :
    vertex ⁻¹' halfEdgeNbhd U N ε = U := rfl

theorem isOpen_halfEdgeNbhd {U : Set X} {N : X → Set X} {ε : X → X → ℝ}
    (hU : IsOpen U) (hN_open : ∀ x ∈ U, IsOpen (N x)) (hN_mem : ∀ x ∈ U, x ∈ N x)
    (hN_sub : ∀ x ∈ U, N x ⊆ U) (hε : ∀ u ∈ U, ∀ v, u ≠ v → 0 < ε u v) :
    IsOpen (halfEdgeNbhd U N ε) := by
  refine ⟨hU, fun e ↦ ?_, fun x hx y hxy ↦ ?_, fun x hx ↦ ?_⟩
  · have hset : edgePt e ⁻¹' halfEdgeNbhd U N ε =
        { t : OpenI | ∃ x ∈ U, e.val.1 ∈ N x ∧ e.val.2 ∈ N x } ∪
        ({ t : OpenI | e.val.1 ∈ U } ∩ { t : OpenI | t.val < ε e.val.1 e.val.2 }) ∪
        ({ t : OpenI | e.val.2 ∈ U } ∩ { t : OpenI | 1 - ε e.val.2 e.val.1 < t.val }) := by
      ext t
      change ((∃ x ∈ U, e.val.1 ∈ N x ∧ e.val.2 ∈ N x) ∨
        (e.val.1 ∈ U ∧ t.val < ε e.val.1 e.val.2) ∨
        (e.val.2 ∈ U ∧ 1 - ε e.val.2 e.val.1 < t.val)) ↔
        (((∃ x ∈ U, e.val.1 ∈ N x ∧ e.val.2 ∈ N x) ∨
          (e.val.1 ∈ U ∧ t.val < ε e.val.1 e.val.2)) ∨
          (e.val.2 ∈ U ∧ 1 - ε e.val.2 e.val.1 < t.val))
      exact or_assoc.symm
    rw [hset]
    exact (isOpen_const.union
      (isOpen_const.inter (isOpen_lt continuous_subtype_val continuous_const))).union
      (isOpen_const.inter (isOpen_lt continuous_const continuous_subtype_val))
  · exact ⟨⟨ε x y, hε x hx y hxy, fun _ ht ↦ Or.inr (Or.inl ⟨hx, ht⟩)⟩,
      ⟨ε x y, hε x hx y hxy, fun _ ht ↦ Or.inr (Or.inr ⟨hx, ht⟩)⟩⟩
  · exact ⟨N x, hN_open x hx, hN_mem x hx, hN_sub x hx,
      fun _ hu _ hv _ _ ↦ Or.inl ⟨x, hx, hu, hv⟩⟩

/-- Canonical open lift of an open set `U ⊆ X` with collar radius `r`. -/
def openLiftWith (U : Set X) (r : ℝ) : Set (CompleteArcSpace X) :=
  halfEdgeNbhd U (fun _ ↦ U) (fun _ _ ↦ r)

theorem isOpen_openLiftWith {U : Set X} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) :
    IsOpen (openLiftWith U r) :=
  isOpen_halfEdgeNbhd hU (fun _ _ ↦ hU) (fun _ hx ↦ hx) (fun _ _ ↦ subset_rfl)
    (fun _ _ _ _ ↦ hr)

omit [TopologicalSpace X] in
theorem preimage_vertex_openLiftWith (U : Set X) (r : ℝ) :
    vertex ⁻¹' openLiftWith U r = U := rfl

/-! ### Embeddings of vertices and open edges -/

/-- The vertex map `X → CompleteArcSpace X` is a closed embedding. -/
theorem isClosedEmbedding_vertex : IsClosedEmbedding (vertex : X → CompleteArcSpace X) := by
  refine ⟨⟨⟨?_⟩, vertex_injective⟩, ?_⟩
  · ext U
    rw [isOpen_induced_iff]
    refine ⟨fun hU ↦ ⟨openLiftWith U (1 / 2), isOpen_openLiftWith hU (by norm_num),
      preimage_vertex_openLiftWith U (1 / 2)⟩, ?_⟩
    rintro ⟨W, hW, rfl⟩
    exact hW.1
  · rw [← isOpen_compl_iff]
    refine isOpen_of_disjoint_range_vertex (fun x hx ↦ hx (mem_range_self x)) fun e ↦ ?_
    have hpre : edgePt e ⁻¹' (range vertex)ᶜ = univ := by
      ext t
      simp only [mem_preimage, mem_compl_iff, mem_range, mem_univ, iff_true]
      rintro ⟨x, hx⟩
      exact vertex_ne_edgePt x e t hx
    rw [hpre]
    exact isOpen_univ

/-- Each open edge `OpenI → CompleteArcSpace X` is an open embedding. -/
theorem isOpenEmbedding_edgePt (e : Edge X) : IsOpenEmbedding (edgePt e) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_edgePt e)
    (edgePt_injective e) fun P hP ↦ ?_
  refine isOpen_of_disjoint_range_vertex ?_ fun e' ↦ ?_
  · rintro x ⟨t, _, ht⟩
    exact vertex_ne_edgePt x e t ht.symm
  · by_cases he : e' = e
    · subst he
      rwa [preimage_image_eq _ (edgePt_injective e')]
    · have hpre : edgePt e' ⁻¹' (edgePt e '' P) = ∅ := by
        ext t
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨s, _, hs⟩
        exact he (edgePt_eq_iff.1 hs).1.symm
      rw [hpre]
      exact isOpen_empty

/-! ### Hausdorff separation -/

omit [TopologicalSpace X] in
theorem disjoint_openLiftWith {U V : Set X} (hUV : Disjoint U V) {r : ℝ} (hr : r ≤ 1 / 2) :
    Disjoint (openLiftWith U r) (openLiftWith V r) := by
  rw [disjoint_left]
  intro z hzU hzV
  rcases z with x | ⟨e, t⟩
  · exact disjoint_left.1 hUV hzU hzV
  · rcases hzU with ⟨_, _, huU, hvU⟩ | ⟨huU, htU⟩ | ⟨hvU, htU⟩
    · rcases hzV with ⟨_, _, huV, _⟩ | ⟨huV, _⟩ | ⟨hvV, _⟩
      · exact disjoint_left.1 hUV huU huV
      · exact disjoint_left.1 hUV huU huV
      · exact disjoint_left.1 hUV hvU hvV
    · rcases hzV with ⟨_, _, huV, _⟩ | ⟨huV, _⟩ | ⟨_, htV⟩
      · exact disjoint_left.1 hUV huU huV
      · exact disjoint_left.1 hUV huU huV
      · linarith
    · rcases hzV with ⟨_, _, _, hvV⟩ | ⟨_, htV⟩ | ⟨hvV, _⟩
      · exact disjoint_left.1 hUV hvU hvV
      · linarith
      · exact disjoint_left.1 hUV hvU hvV

private theorem t2Separation_vertex_edgePt [T2Space X] (x : X) (e : Edge X) (t : OpenI) :
    ∃ U V : Set (CompleteArcSpace X), IsOpen U ∧ IsOpen V ∧
      vertex x ∈ U ∧ edgePt e t ∈ V ∧ Disjoint U V := by
  have hx1 : ∃ U₁ : Set X, IsOpen U₁ ∧ x ∈ U₁ ∧ (e.val.1 ∈ U₁ → e.val.1 = x) := by
    by_cases h : e.val.1 = x
    · exact ⟨univ, isOpen_univ, trivial, fun _ ↦ h⟩
    · obtain ⟨U₁, V₁, hU₁, _, hxU₁, heV₁, hdisj⟩ := t2_separation (Ne.symm h)
      exact ⟨U₁, hU₁, hxU₁, fun heU₁ ↦ (disjoint_left.1 hdisj heU₁ heV₁).elim⟩
  have hx2 : ∃ U₂ : Set X, IsOpen U₂ ∧ x ∈ U₂ ∧ (e.val.2 ∈ U₂ → e.val.2 = x) := by
    by_cases h : e.val.2 = x
    · exact ⟨univ, isOpen_univ, trivial, fun _ ↦ h⟩
    · obtain ⟨U₂, V₂, hU₂, _, hxU₂, heV₂, hdisj⟩ := t2_separation (Ne.symm h)
      exact ⟨U₂, hU₂, hxU₂, fun heU₂ ↦ (disjoint_left.1 hdisj heU₂ heV₂).elim⟩
  obtain ⟨U₁, hU₁, hxU₁, h1⟩ := hx1
  obtain ⟨U₂, hU₂, hxU₂, h2⟩ := hx2
  let U : Set X := U₁ ∩ U₂
  have hU : IsOpen U := hU₁.inter hU₂
  have hxU : x ∈ U := ⟨hxU₁, hxU₂⟩
  have hnotBoth : ¬(e.val.1 ∈ U ∧ e.val.2 ∈ U) := by
    rintro ⟨he1, he2⟩
    exact e.property ((h1 he1.1).trans (h2 he2.2).symm)
  let r : ℝ := min t.val (1 - t.val) / 2
  have hr_pos : 0 < r := by
    have ht1 : 0 < t.val := t.property.1
    have ht2 : 0 < 1 - t.val := sub_pos.2 t.property.2
    exact half_pos (lt_min ht1 ht2)
  have hr_lt : r < t.val := by
    have hle : min t.val (1 - t.val) ≤ t.val := min_le_left _ _
    have ht1 : 0 < t.val := t.property.1
    change min t.val (1 - t.val) / 2 < t.val
    linarith
  have hlt_sub : t.val < 1 - r := by
    have hle : min t.val (1 - t.val) ≤ 1 - t.val := min_le_right _ _
    have ht2 : 0 < 1 - t.val := sub_pos.2 t.property.2
    change t.val < 1 - min t.val (1 - t.val) / 2
    linarith
  let P : Set OpenI := { s : OpenI | r < s.val ∧ s.val < 1 - r }
  have hP : IsOpen P :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  refine ⟨openLiftWith U r, edgePt e '' P, isOpen_openLiftWith hU hr_pos,
    (isOpenEmbedding_edgePt e).isOpenMap P hP, hxU, ⟨t, ⟨hr_lt, hlt_sub⟩, rfl⟩, ?_⟩
  rw [disjoint_left]
  rintro _ hzU ⟨s, ⟨hrs, hsr⟩, rfl⟩
  rcases hzU with ⟨_, _, he1, he2⟩ | ⟨_, hlt⟩ | ⟨_, hgt⟩
  · exact hnotBoth ⟨he1, he2⟩
  · linarith
  · linarith

/-- `CompleteArcSpace X` is Hausdorff whenever `X` is Hausdorff. -/
instance t2Space [T2Space X] : T2Space (CompleteArcSpace X) where
  t2 z₁ z₂ hne := by
    rcases z₁ with x₁ | ⟨e₁, t₁⟩ <;> rcases z₂ with x₂ | ⟨e₂, t₂⟩
    · have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg vertex h)
      obtain ⟨U, V, hU, hV, hx₁, hx₂, hUV⟩ := t2_separation hx
      exact ⟨openLiftWith U (1 / 2), openLiftWith V (1 / 2),
        isOpen_openLiftWith hU (by norm_num), isOpen_openLiftWith hV (by norm_num),
        hx₁, hx₂, disjoint_openLiftWith hUV le_rfl⟩
    · exact t2Separation_vertex_edgePt x₁ e₂ t₂
    · obtain ⟨U, V, hU, hV, hx₂, ht₁, hUV⟩ := t2Separation_vertex_edgePt x₂ e₁ t₁
      exact ⟨V, U, hV, hU, ht₁, hx₂, hUV.symm⟩
    · by_cases he : e₁ = e₂
      · subst he
        have ht : t₁ ≠ t₂ := fun h ↦ hne (congrArg (edgePt e₁) h)
        obtain ⟨P, Q, hP, hQ, ht₁, ht₂, hPQ⟩ := t2_separation ht
        refine ⟨edgePt e₁ '' P, edgePt e₁ '' Q,
          (isOpenEmbedding_edgePt e₁).isOpenMap P hP,
          (isOpenEmbedding_edgePt e₁).isOpenMap Q hQ,
          ⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, rfl⟩, ?_⟩
        exact disjoint_image_of_injective (edgePt_injective e₁) hPQ
      · refine ⟨edgePt e₁ '' univ, edgePt e₂ '' univ,
          (isOpenEmbedding_edgePt e₁).isOpenMap univ isOpen_univ,
          (isOpenEmbedding_edgePt e₂).isOpenMap univ isOpen_univ,
          ⟨t₁, trivial, rfl⟩, ⟨t₂, trivial, rfl⟩, ?_⟩
        rw [disjoint_left]
        rintro _ ⟨s₁, _, rfl⟩ ⟨s₂, _, hs⟩
        exact he (edgePt_eq_iff.1 hs).1.symm

/-! ### Normality and complete normality -/

private theorem exists_collar_avoiding_closed {F : Set (CompleteArcSpace X)} (hF : IsClosed F)
    {U : Set X} (hUF : ∀ x ∈ U, vertex x ∉ F) :
    ∃ ε : X → X → ℝ,
      (∀ u ∈ U, ∀ v, u ≠ v → 0 < ε u v ∧ ε u v ≤ 1 / 4) ∧
      (∀ u ∈ U, ∀ v, ∀ huv : u ≠ v, ∀ t : OpenI,
        t.val ≤ ε u v → edgePt ⟨(u, v), huv⟩ t ∉ F) ∧
      (∀ u ∈ U, ∀ v, ∀ huv : u ≠ v, ∀ t : OpenI,
        1 - ε u v ≤ t.val → edgePt ⟨(v, u), huv.symm⟩ t ∉ F) := by
  classical
  have hex : ∀ u v : X, ∃ r : ℝ,
      0 < r ∧ r ≤ 1 / 4 ∧
      (u ∈ U → ∀ huv : u ≠ v,
        (∀ t : OpenI, t.val ≤ r → edgePt ⟨(u, v), huv⟩ t ∉ F) ∧
        (∀ t : OpenI, 1 - r ≤ t.val → edgePt ⟨(v, u), huv.symm⟩ t ∉ F)) := by
    intro u v
    by_cases h : u ∈ U ∧ u ≠ v
    · obtain ⟨hu, huv⟩ := h
      obtain ⟨⟨δ₁, hδ₁, hout⟩, ⟨δ₂, hδ₂, hin⟩⟩ := hF.isOpen_compl.2.2.1 u (hUF u hu) v huv
      let r : ℝ := min (min δ₁ δ₂ / 2) (1 / 4)
      have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
      have hr_pos : 0 < r := lt_min (half_pos hmin_pos) (by norm_num)
      have hr_le : r ≤ 1 / 4 := min_le_right _ _
      have hr_lt₁ : r < δ₁ := by
        have h1 : r ≤ min δ₁ δ₂ / 2 := min_le_left _ _
        have h2 : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
        linarith
      have hr_lt₂ : r < δ₂ := by
        have h1 : r ≤ min δ₁ δ₂ / 2 := min_le_left _ _
        have h2 : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
        linarith
      refine ⟨r, hr_pos, hr_le, fun _ huv' ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
      · exact hout t (lt_of_le_of_lt ht hr_lt₁)
      · exact hin t (by linarith)
    · refine ⟨1 / 4, by norm_num, le_rfl, fun hu huv ↦ (h ⟨hu, huv⟩).elim⟩
  choose ε hε_pos hε_le hε_avoid using hex
  exact ⟨ε, fun u _ v _ ↦ ⟨hε_pos u v, hε_le u v⟩,
    fun u hu v huv t ht ↦ (hε_avoid u v hu huv).1 t ht,
    fun u hu v huv t ht ↦ (hε_avoid u v hu huv).2 t ht⟩

private theorem exists_internal_nbhd_avoiding_closed
    {F : Set (CompleteArcSpace X)} (hF : IsClosed F)
    {U : Set X} (hU : IsOpen U) (hUF : ∀ x ∈ U, vertex x ∉ F) :
    ∃ N : X → Set X,
      (∀ x ∈ U, IsOpen (N x)) ∧
      (∀ x ∈ U, x ∈ N x) ∧
      (∀ x ∈ U, N x ⊆ U) ∧
      (∀ x ∈ U, ∀ u ∈ N x, ∀ v ∈ N x, ∀ huv : u ≠ v, ∀ t : OpenI,
        edgePt ⟨(u, v), huv⟩ t ∉ F) := by
  classical
  have hex : ∀ x : X, ∃ N : Set X,
      x ∈ U → IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧
        ∀ u ∈ N, ∀ v ∈ N, ∀ huv : u ≠ v, ∀ t : OpenI, edgePt ⟨(u, v), huv⟩ t ∉ F := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨V, hV, hxV, _, hedge⟩ := hF.isOpen_compl.2.2.2 x (hUF x hx)
      exact ⟨V ∩ U, fun _ ↦ ⟨hV.inter hU, ⟨hxV, hx⟩, inter_subset_right,
        fun u hu v hv huv t ↦ hedge u hu.1 v hv.1 huv t⟩⟩
    · exact ⟨∅, fun h ↦ (hx h).elim⟩
  choose N hN using hex
  exact ⟨N, fun x hx ↦ (hN x hx).1, fun x hx ↦ (hN x hx).2.1,
    fun x hx ↦ (hN x hx).2.2.1, fun x hx ↦ (hN x hx).2.2.2⟩

/-- Core separation lemma: separated subsets of `CompleteArcSpace X` whose vertex traces admit
disjoint open neighbourhoods in `X` admit disjoint open neighbourhoods in `CompleteArcSpace X`. -/
private theorem exists_disjoint_open_of_separated_and_vertex_sep
    {A B : Set (CompleteArcSpace X)} (hAB : Disjoint (closure A) B) (hBA : Disjoint A (closure B))
    {U₀ V₀ : Set X} (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) (hUV₀ : Disjoint U₀ V₀)
    (hAU₀ : vertex ⁻¹' A ⊆ U₀) (hBV₀ : vertex ⁻¹' B ⊆ V₀) :
    ∃ G_A G_B : Set (CompleteArcSpace X), IsOpen G_A ∧ IsOpen G_B ∧
      A ⊆ G_A ∧ B ⊆ G_B ∧ Disjoint G_A G_B := by
  let U_A : Set X := U₀ \ (vertex ⁻¹' closure B)
  let U_B : Set X := V₀ \ (vertex ⁻¹' closure A)
  have hU_A : IsOpen U_A := hU₀.sdiff (isClosed_closure.preimage continuous_vertex)
  have hU_B : IsOpen U_B := hV₀.sdiff (isClosed_closure.preimage continuous_vertex)
  have hU_disj : Disjoint U_A U_B := hUV₀.mono sdiff_subset sdiff_subset
  have hA_sub : vertex ⁻¹' A ⊆ U_A := fun x hx ↦ ⟨hAU₀ hx, disjoint_left.1 hBA hx⟩
  have hB_sub : vertex ⁻¹' B ⊆ U_B := fun x hx ↦ ⟨hBV₀ hx, disjoint_right.1 hAB hx⟩
  have hUA_avoid : ∀ x ∈ U_A, vertex x ∉ closure B := fun _ hx ↦ hx.2
  have hUB_avoid : ∀ x ∈ U_B, vertex x ∉ closure A := fun _ hx ↦ hx.2
  obtain ⟨N, hN_open, hN_mem, hN_sub, hN_avoid⟩ :=
    exists_internal_nbhd_avoiding_closed isClosed_closure hU_A hUA_avoid
  obtain ⟨M, hM_open, hM_mem, hM_sub, hM_avoid⟩ :=
    exists_internal_nbhd_avoiding_closed isClosed_closure hU_B hUB_avoid
  obtain ⟨εA, hεA_bd, hεA_out, hεA_in⟩ :=
    exists_collar_avoiding_closed isClosed_closure hUA_avoid
  obtain ⟨εB, hεB_bd, hεB_out, hεB_in⟩ :=
    exists_collar_avoiding_closed isClosed_closure hUB_avoid
  let O_A : Set (CompleteArcSpace X) := halfEdgeNbhd U_A N εA
  let O_B : Set (CompleteArcSpace X) := halfEdgeNbhd U_B M εB
  have hOA_open : IsOpen O_A :=
    isOpen_halfEdgeNbhd hU_A hN_open hN_mem hN_sub fun u hu v huv ↦ (hεA_bd u hu v huv).1
  have hOB_open : IsOpen O_B :=
    isOpen_halfEdgeNbhd hU_B hM_open hM_mem hM_sub fun u hu v huv ↦ (hεB_bd u hu v huv).1
  have hO_disj : Disjoint O_A O_B := by
    rw [disjoint_left]
    intro z hzA hzB
    rcases z with x | ⟨e, t⟩
    · exact disjoint_left.1 hU_disj hzA hzB
    · rcases hzA with ⟨x, hx, huN, hvN⟩ | ⟨huA, htA⟩ | ⟨hvA, htA⟩
      · have huA : e.val.1 ∈ U_A := hN_sub x hx huN
        have hvA : e.val.2 ∈ U_A := hN_sub x hx hvN
        rcases hzB with ⟨y, hy, huM, _⟩ | ⟨huB, _⟩ | ⟨hvB, _⟩
        · exact disjoint_left.1 hU_disj huA (hM_sub y hy huM)
        · exact disjoint_left.1 hU_disj huA huB
        · exact disjoint_left.1 hU_disj hvA hvB
      · rcases hzB with ⟨y, hy, huM, _⟩ | ⟨huB, _⟩ | ⟨hvB, htB⟩
        · exact disjoint_left.1 hU_disj huA (hM_sub y hy huM)
        · exact disjoint_left.1 hU_disj huA huB
        · have h1 := (hεA_bd e.val.1 huA e.val.2 e.property).2
          have h2 := (hεB_bd e.val.2 hvB e.val.1 e.property.symm).2
          linarith
      · rcases hzB with ⟨y, hy, _, hvM⟩ | ⟨huB, htB⟩ | ⟨hvB, _⟩
        · exact disjoint_left.1 hU_disj hvA (hM_sub y hy hvM)
        · have h1 := (hεA_bd e.val.2 hvA e.val.1 e.property.symm).2
          have h2 := (hεB_bd e.val.1 huB e.val.2 e.property).2
          linarith
        · exact disjoint_left.1 hU_disj hvA hvB
  have hcl_OB_A : ∀ e : Edge X, Disjoint (closure (edgePt e ⁻¹' O_B)) (edgePt e ⁻¹' A) := by
    intro e
    by_cases hM_both : ∃ y ∈ U_B, e.val.1 ∈ M y ∧ e.val.2 ∈ M y
    · obtain ⟨y, hy, huM, hvM⟩ := hM_both
      rw [disjoint_right]
      intro t htA _
      exact hM_avoid y hy e.val.1 huM e.val.2 hvM e.property t (subset_closure htA)
    · let F : Set OpenI :=
        ({ t : OpenI | e.val.1 ∈ U_B } ∩ { t : OpenI | t.val ≤ εB e.val.1 e.val.2 }) ∪
        ({ t : OpenI | e.val.2 ∈ U_B } ∩ { t : OpenI | 1 - εB e.val.2 e.val.1 ≤ t.val })
      have hF_closed : IsClosed F :=
        (isClosed_const.inter (isClosed_le continuous_subtype_val continuous_const)).union
          (isClosed_const.inter (isClosed_le continuous_const continuous_subtype_val))
      have hsub_F : edgePt e ⁻¹' O_B ⊆ F := by
        intro t ht
        rcases ht with hboth | ⟨huB, hlt⟩ | ⟨hvB, hgt⟩
        · exact (hM_both hboth).elim
        · exact Or.inl ⟨huB, hlt.le⟩
        · exact Or.inr ⟨hvB, hgt.le⟩
      refine (disjoint_left.2 fun t htF htA ↦ ?_).mono_left (closure_minimal hsub_F hF_closed)
      rcases htF with ⟨huB, hle⟩ | ⟨hvB, hge⟩
      · exact hεB_out e.val.1 huB e.val.2 e.property t hle (subset_closure htA)
      · exact hεB_in e.val.2 hvB e.val.1 e.property.symm t hge (subset_closure htA)
  have hcl_OA_B : ∀ e : Edge X, Disjoint (closure (edgePt e ⁻¹' O_A)) (edgePt e ⁻¹' B) := by
    intro e
    by_cases hN_both : ∃ x ∈ U_A, e.val.1 ∈ N x ∧ e.val.2 ∈ N x
    · obtain ⟨x, hx, huN, hvN⟩ := hN_both
      rw [disjoint_right]
      intro t htB _
      exact hN_avoid x hx e.val.1 huN e.val.2 hvN e.property t (subset_closure htB)
    · let F : Set OpenI :=
        ({ t : OpenI | e.val.1 ∈ U_A } ∩ { t : OpenI | t.val ≤ εA e.val.1 e.val.2 }) ∪
        ({ t : OpenI | e.val.2 ∈ U_A } ∩ { t : OpenI | 1 - εA e.val.2 e.val.1 ≤ t.val })
      have hF_closed : IsClosed F :=
        (isClosed_const.inter (isClosed_le continuous_subtype_val continuous_const)).union
          (isClosed_const.inter (isClosed_le continuous_const continuous_subtype_val))
      have hsub_F : edgePt e ⁻¹' O_A ⊆ F := by
        intro t ht
        rcases ht with hboth | ⟨huA, hlt⟩ | ⟨hvA, hgt⟩
        · exact (hN_both hboth).elim
        · exact Or.inl ⟨huA, hlt.le⟩
        · exact Or.inr ⟨hvA, hgt.le⟩
      refine (disjoint_left.2 fun t htF htB ↦ ?_).mono_left (closure_minimal hsub_F hF_closed)
      rcases htF with ⟨huA, hle⟩ | ⟨hvA, hge⟩
      · exact hεA_out e.val.1 huA e.val.2 e.property t hle (subset_closure htB)
      · exact hεA_in e.val.2 hvA e.val.1 e.property.symm t hge (subset_closure htB)
  have hedge_sep : ∀ e : Edge X, ∃ P Q : Set OpenI, IsOpen P ∧ IsOpen Q ∧
      edgePt e ⁻¹' A ⊆ P ∧ edgePt e ⁻¹' B ⊆ Q ∧ Disjoint P Q := by
    intro e
    have h1 : Disjoint (closure (edgePt e ⁻¹' A)) (edgePt e ⁻¹' B) :=
      (hAB.preimage (edgePt e)).mono_left ((continuous_edgePt e).closure_preimage_subset A)
    have h2 : Disjoint (edgePt e ⁻¹' A) (closure (edgePt e ⁻¹' B)) :=
      (hBA.preimage (edgePt e)).mono_right ((continuous_edgePt e).closure_preimage_subset B)
    exact separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
  choose P₀ Q₀ hP₀ hQ₀ hAP₀ hBQ₀ hPQ₀ using hedge_sep
  let P : Edge X → Set OpenI := fun e ↦ P₀ e \ closure (edgePt e ⁻¹' O_B)
  let Q : Edge X → Set OpenI := fun e ↦ Q₀ e \ closure (edgePt e ⁻¹' O_A)
  have hP_open : ∀ e, IsOpen (P e) := fun e ↦ (hP₀ e).sdiff isClosed_closure
  have hQ_open : ∀ e, IsOpen (Q e) := fun e ↦ (hQ₀ e).sdiff isClosed_closure
  let G_A : Set (CompleteArcSpace X) := O_A ∪ ⋃ e : Edge X, edgePt e '' P e
  let G_B : Set (CompleteArcSpace X) := O_B ∪ ⋃ e : Edge X, edgePt e '' Q e
  refine ⟨G_A, G_B,
    hOA_open.union (isOpen_iUnion fun e ↦ (isOpenEmbedding_edgePt e).isOpenMap _ (hP_open e)),
    hOB_open.union (isOpen_iUnion fun e ↦ (isOpenEmbedding_edgePt e).isOpenMap _ (hQ_open e)),
    ?_, ?_, ?_⟩
  · intro z hz
    rcases z with x | ⟨e, t⟩
    · exact Or.inl (hA_sub hz)
    · exact Or.inr (mem_iUnion.2 ⟨e, t, ⟨hAP₀ e hz, disjoint_right.1 (hcl_OB_A e) hz⟩, rfl⟩)
  · intro z hz
    rcases z with x | ⟨e, t⟩
    · exact Or.inl (hB_sub hz)
    · exact Or.inr (mem_iUnion.2 ⟨e, t, ⟨hBQ₀ e hz, disjoint_right.1 (hcl_OA_B e) hz⟩, rfl⟩)
  · rw [disjoint_left]
    intro z hzA hzB
    rcases hzA with hzOA | hzPA
    · rcases hzB with hzOB | hzQB
      · exact disjoint_left.1 hO_disj hzOA hzOB
      · obtain ⟨e, t, ⟨_, htnot⟩, rfl⟩ := mem_iUnion.1 hzQB
        exact htnot (subset_closure hzOA)
    · obtain ⟨e₁, t₁, ⟨htP, htnot⟩, rfl⟩ := mem_iUnion.1 hzPA
      rcases hzB with hzOB | hzQB
      · exact htnot (subset_closure hzOB)
      · obtain ⟨e₂, t₂, ⟨htQ, _⟩, heq⟩ := mem_iUnion.1 hzQB
        obtain ⟨rfl, rfl⟩ := edgePt_eq_iff.1 heq
        exact disjoint_left.1 (hPQ₀ e₂) htP htQ

/-- `CompleteArcSpace X` is normal whenever `X` is normal. -/
instance normalSpace [NormalSpace X] : NormalSpace (CompleteArcSpace X) where
  normal A B hA hB hAB := by
    have hA' : IsClosed (vertex ⁻¹' A) := hA.preimage continuous_vertex
    have hB' : IsClosed (vertex ⁻¹' B) := hB.preimage continuous_vertex
    obtain ⟨U₀, V₀, hU₀, hV₀, hAU₀, hBV₀, hUV₀⟩ :=
      normal_separation hA' hB' (hAB.preimage vertex)
    exact exists_disjoint_open_of_separated_and_vertex_sep
      (by rwa [hA.closure_eq]) (by rwa [hB.closure_eq]) hU₀ hV₀ hUV₀ hAU₀ hBV₀

/-- `CompleteArcSpace X` is completely normal whenever `X` is completely normal. -/
instance completelyNormalSpace [CompletelyNormalSpace X] :
    CompletelyNormalSpace (CompleteArcSpace X) where
  completely_normal A B hAB hBA := by
    have h1 : Disjoint (closure (vertex ⁻¹' A)) (vertex ⁻¹' B) :=
      (hAB.preimage vertex).mono_left (continuous_vertex.closure_preimage_subset A)
    have h2 : Disjoint (vertex ⁻¹' A) (closure (vertex ⁻¹' B)) :=
      (hBA.preimage vertex).mono_right (continuous_vertex.closure_preimage_subset B)
    obtain ⟨U₀, V₀, hU₀, hV₀, hAU₀, hBV₀, hUV₀⟩ :=
      separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
    exact separatedNhds_iff_disjoint.1
      (exists_disjoint_open_of_separated_and_vertex_sep hAB hBA hU₀ hV₀ hUV₀ hAU₀ hBV₀)

/-! ### Connectedness and local connectedness -/

/-- The underlying map of the canonical arc along an edge `e : Edge X`. -/
def edgeArcFun (e : Edge X) (t : unitInterval) : CompleteArcSpace X :=
  if h0 : t.val = 0 then vertex e.val.1
  else if h1 : t.val = 1 then vertex e.val.2
  else edgePt e ⟨t.val, lt_of_le_of_ne t.property.1 (Ne.symm h0),
    lt_of_le_of_ne t.property.2 h1⟩

omit [TopologicalSpace X] in
theorem edgeArcFun_zero (e : Edge X) : edgeArcFun e 0 = vertex e.val.1 := by
  simp [edgeArcFun]

omit [TopologicalSpace X] in
theorem edgeArcFun_one (e : Edge X) : edgeArcFun e 1 = vertex e.val.2 := by
  simp [edgeArcFun]

omit [TopologicalSpace X] in
theorem edgeArcFun_of_mem_Ioo (e : Edge X) (t : OpenI) :
    edgeArcFun e ⟨t.val, t.property.1.le, t.property.2.le⟩ = edgePt e t := by
  have h0 : t.val ≠ 0 := t.property.1.ne'
  have h1 : t.val ≠ 1 := t.property.2.ne
  simp [edgeArcFun, h0, h1]

theorem continuous_edgeArcFun (e : Edge X) : Continuous (edgeArcFun e) := by
  rw [continuous_def]
  intro W hW
  rw [isOpen_iff_mem_nhds]
  intro t ht
  by_cases h0 : t.val = 0
  · have hv : vertex e.val.1 ∈ W := by simpa [edgeArcFun, h0] using ht
    obtain ⟨⟨ε, hε, hout⟩, _⟩ := hW.2.2.1 e.val.1 hv e.val.2 e.property
    let S : Set unitInterval := { s : unitInterval | s.val < min ε 1 }
    have hS : IsOpen S := isOpen_lt continuous_subtype_val continuous_const
    have htS : t ∈ S := by
      change t.val < min ε 1
      rw [h0]
      exact lt_min hε one_pos
    refine Filter.mem_of_superset (hS.mem_nhds htS) fun s hs ↦ ?_
    change edgeArcFun e s ∈ W
    by_cases hs0 : s.val = 0
    · simpa [edgeArcFun, hs0] using hv
    · have hs1 : s.val ≠ 1 := (lt_of_lt_of_le hs (min_le_right _ _)).ne
      have hs_lt : s.val < ε := lt_of_lt_of_le hs (min_le_left _ _)
      have hpos : 0 < s.val := lt_of_le_of_ne s.property.1 (Ne.symm hs0)
      have hlt1 : s.val < 1 := lt_of_le_of_ne s.property.2 hs1
      simpa [edgeArcFun, hs0, hs1] using hout ⟨s.val, hpos, hlt1⟩ hs_lt
  · by_cases h1 : t.val = 1
    · have hv : vertex e.val.2 ∈ W := by simpa [edgeArcFun, h0, h1] using ht
      obtain ⟨_, ⟨ε, hε, hin⟩⟩ := hW.2.2.1 e.val.2 hv e.val.1 e.property.symm
      let S : Set unitInterval := { s : unitInterval | max 0 (1 - ε) < s.val }
      have hS : IsOpen S := isOpen_lt continuous_const continuous_subtype_val
      have htS : t ∈ S := by
        change max 0 (1 - ε) < t.val
        rw [h1]
        exact max_lt one_pos (by linarith)
      refine Filter.mem_of_superset (hS.mem_nhds htS) fun s hs ↦ ?_
      change edgeArcFun e s ∈ W
      have hs_pos : 0 < s.val := lt_of_le_of_lt (le_max_left _ _) hs
      have hs0 : s.val ≠ 0 := hs_pos.ne'
      by_cases hs1 : s.val = 1
      · simpa [edgeArcFun, hs0, hs1] using hv
      · have hs_gt : 1 - ε < s.val := lt_of_le_of_lt (le_max_right _ _) hs
        have hlt1 : s.val < 1 := lt_of_le_of_ne s.property.2 hs1
        have heq : (⟨(e.val.1, e.val.2), e.property.symm.symm⟩ : Edge X) = e := rfl
        have hmem := hin ⟨s.val, hs_pos, hlt1⟩ hs_gt
        simpa [edgeArcFun, hs0, hs1, heq] using hmem
    · have hpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm h0)
      have hlt1 : t.val < 1 := lt_of_le_of_ne t.property.2 h1
      have hpt : edgePt e ⟨t.val, hpos, hlt1⟩ ∈ W := by simpa [edgeArcFun, h0, h1] using ht
      obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.1 (hW.2.1 e)
      have htU : t.val ∈ U := by
        have : (⟨t.val, hpos, hlt1⟩ : OpenI) ∈ Subtype.val ⁻¹' U := hpre.symm ▸ hpt
        exact this
      let S : Set unitInterval :=
        (Subtype.val ⁻¹' U) ∩ { s : unitInterval | 0 < s.val ∧ s.val < 1 }
      have hS : IsOpen S := (hU.preimage continuous_subtype_val).inter
        ((isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const))
      refine Filter.mem_of_superset (hS.mem_nhds ⟨htU, hpos, hlt1⟩) fun s ⟨hsU, hs0', hs1'⟩ ↦ ?_
      have hs0 : s.val ≠ 0 := hs0'.ne'
      have hs1 : s.val ≠ 1 := hs1'.ne
      have hmem : (⟨s.val, hs0', hs1'⟩ : OpenI) ∈ edgePt e ⁻¹' W := hpre ▸ hsU
      simpa [edgeArcFun, hs0, hs1] using hmem

/-- The canonical continuous path along an edge `e : Edge X`. -/
def edgeArc (e : Edge X) : Path (vertex e.val.1) (vertex e.val.2) where
  toFun := edgeArcFun e
  continuous_toFun := continuous_edgeArcFun e
  source' := edgeArcFun_zero e
  target' := edgeArcFun_one e

/-- Path from `vertex e.val.1` to `edgePt e t` staying on `{vertex e.val.1}` and `(0, t]` of `e`. -/
private theorem joinedIn_vertex_left_edgePt {C : Set (CompleteArcSpace X)} (e : Edge X) (t : OpenI)
    (h1 : vertex e.val.1 ∈ C) (hseg : ∀ s : OpenI, s.val ≤ t.val → edgePt e s ∈ C) :
    JoinedIn C (vertex e.val.1) (edgePt e t) := by
  let g : unitInterval → unitInterval := fun r ↦
    ⟨r.val * t.val, mul_nonneg r.property.1 t.property.1.le,
      (mul_le_of_le_one_left t.property.1.le r.property.2).trans t.property.2.le⟩
  have hg : Continuous g :=
    (continuous_subtype_val.mul continuous_const).subtype_mk _
  let p : Path (vertex e.val.1) (edgePt e t) :=
    { toFun := fun r ↦ edgeArcFun e (g r)
      continuous_toFun := (continuous_edgeArcFun e).comp hg
      source' := by
        have h0 : g 0 = 0 := Subtype.ext (zero_mul t.val)
        rw [h0, edgeArcFun_zero]
      target' := by
        have h1' : g 1 = ⟨t.val, t.property.1.le, t.property.2.le⟩ := Subtype.ext (one_mul t.val)
        rw [h1', edgeArcFun_of_mem_Ioo] }
  refine ⟨p, fun r ↦ ?_⟩
  by_cases hr0 : r.val = 0
  · have h0 : g r = 0 := Subtype.ext (by simp [g, hr0])
    change edgeArcFun e (g r) ∈ C
    rw [h0, edgeArcFun_zero]
    exact h1
  · have hpos : 0 < (g r).val := mul_pos (lt_of_le_of_ne r.property.1 (Ne.symm hr0)) t.property.1
    have hle : (g r).val ≤ t.val := mul_le_of_le_one_left t.property.1.le r.property.2
    have hlt1 : (g r).val < 1 := lt_of_le_of_lt hle t.property.2
    change edgeArcFun e (g r) ∈ C
    have hgr : g r = ⟨(g r).val, hpos.le, hlt1.le⟩ := rfl
    rw [hgr, edgeArcFun_of_mem_Ioo e ⟨(g r).val, hpos, hlt1⟩]
    exact hseg ⟨(g r).val, hpos, hlt1⟩ hle

/-- Path from `vertex e.val.2` to `edgePt e t` staying on `{vertex e.val.2}` and `[t, 1)` of `e`. -/
private theorem joinedIn_vertex_right_edgePt {C : Set (CompleteArcSpace X)} (e : Edge X) (t : OpenI)
    (h2 : vertex e.val.2 ∈ C) (hseg : ∀ s : OpenI, t.val ≤ s.val → edgePt e s ∈ C) :
    JoinedIn C (vertex e.val.2) (edgePt e t) := by
  let g : unitInterval → unitInterval := fun r ↦
    ⟨1 - r.val * (1 - t.val), by
        have h1 : 0 ≤ 1 - t.val := sub_nonneg.2 t.property.2.le
        have h2' : r.val * (1 - t.val) ≤ 1 - t.val := mul_le_of_le_one_left h1 r.property.2
        linarith [t.property.1],
      by
        have h1 : 0 ≤ r.val * (1 - t.val) := mul_nonneg r.property.1 (sub_nonneg.2 t.property.2.le)
        linarith⟩
  have hg : Continuous g :=
    (continuous_const.sub (continuous_subtype_val.mul continuous_const)).subtype_mk _
  let p : Path (vertex e.val.2) (edgePt e t) :=
    { toFun := fun r ↦ edgeArcFun e (g r)
      continuous_toFun := (continuous_edgeArcFun e).comp hg
      source' := by
        have h0 : g 0 = 1 := Subtype.ext (by simp [g])
        rw [h0, edgeArcFun_one]
      target' := by
        have h1' : g 1 = ⟨t.val, t.property.1.le, t.property.2.le⟩ := Subtype.ext (by simp [g])
        rw [h1', edgeArcFun_of_mem_Ioo] }
  refine ⟨p, fun r ↦ ?_⟩
  by_cases hr0 : r.val = 0
  · have h0 : g r = 1 := Subtype.ext (by simp [g, hr0])
    change edgeArcFun e (g r) ∈ C
    rw [h0, edgeArcFun_one]
    exact h2
  · have hge : t.val ≤ (g r).val := by
      have h1 : 0 ≤ 1 - t.val := sub_nonneg.2 t.property.2.le
      have h2' : r.val * (1 - t.val) ≤ 1 - t.val := mul_le_of_le_one_left h1 r.property.2
      change t.val ≤ 1 - r.val * (1 - t.val)
      linarith
    have hpos : 0 < (g r).val := lt_of_lt_of_le t.property.1 hge
    have hlt1 : (g r).val < 1 := by
      have h1 : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr0)
      have h2' : 0 < 1 - t.val := sub_pos.2 t.property.2
      have h3 : 0 < r.val * (1 - t.val) := mul_pos h1 h2'
      change 1 - r.val * (1 - t.val) < 1
      linarith
    change edgeArcFun e (g r) ∈ C
    have hgr : g r = ⟨(g r).val, hpos.le, hlt1.le⟩ := rfl
    rw [hgr, edgeArcFun_of_mem_Ioo e ⟨(g r).val, hpos, hlt1⟩]
    exact hseg ⟨(g r).val, hpos, hlt1⟩ hge

/-- `CompleteArcSpace X` is path preconnected. -/
instance pathPreconnectedSpace : PathPreconnectedSpace (CompleteArcSpace X) where
  joined z₁ z₂ := by
    have hvv : ∀ x y : X, Joined (vertex x) (vertex y) := fun x y ↦ by
      by_cases h : x = y
      · subst h; exact Joined.refl _
      · exact ⟨edgeArc ⟨(x, y), h⟩⟩
    have hve : ∀ (e : Edge X) (t : OpenI), Joined (vertex e.val.1) (edgePt e t) := fun e t ↦
      (joinedIn_vertex_left_edgePt (C := univ) e t trivial fun _ _ ↦ trivial).joined
    rcases z₁ with x₁ | ⟨e₁, t₁⟩ <;> rcases z₂ with x₂ | ⟨e₂, t₂⟩
    · exact hvv x₁ x₂
    · exact (hvv x₁ e₂.val.1).trans (hve e₂ t₂)
    · exact (hve e₁ t₁).symm.trans (hvv e₁.val.1 x₂)
    · exact (hve e₁ t₁).symm.trans ((hvv e₁.val.1 e₂.val.1).trans (hve e₂ t₂))

/-- `CompleteArcSpace X` is preconnected. -/
instance preconnectedSpace : PreconnectedSpace (CompleteArcSpace X) := inferInstance

/-- `CompleteArcSpace X` is path connected whenever `X` is nonempty. -/
instance pathConnectedSpace [Nonempty X] : PathConnectedSpace (CompleteArcSpace X) :=
  PathPreconnectedSpace.pathConnectedSpace

/-- `CompleteArcSpace X` is connected whenever `X` is nonempty. -/
instance connectedSpace [Nonempty X] : ConnectedSpace (CompleteArcSpace X) := inferInstance

/-- `CompleteArcSpace X` is arc connected whenever `X` is Hausdorff. -/
instance arcConnectedSpace [T2Space X] : ArcConnectedSpace (CompleteArcSpace X) :=
  arcConnectedSpace_of_t2_pathPreconnected

/-- `CompleteArcSpace X` is locally path connected. -/
instance locallyPathConnectedSpace : LocallyPathConnectedSpace (CompleteArcSpace X) := by
  classical
  constructor
  intro z
  rw [hasBasis_self]
  intro S hS
  obtain ⟨W, hWS, hW, hzW⟩ := mem_nhds_iff.1 hS
  rcases z with x | ⟨e, t⟩
  · obtain ⟨U, hU, hxU, hUW, hUedge⟩ := hW.2.2.2 x hzW
    have hex : ∀ u v : X, ∃ r : ℝ, 0 < r ∧
        (u ∈ U → ∀ huv : u ≠ v,
          (∀ s : OpenI, s.val < r → edgePt ⟨(u, v), huv⟩ s ∈ W) ∧
          (∀ s : OpenI, 1 - r < s.val → edgePt ⟨(v, u), huv.symm⟩ s ∈ W)) := by
      intro u v
      by_cases h : u ∈ U ∧ u ≠ v
      · obtain ⟨hu, huv⟩ := h
        obtain ⟨⟨ε₁, hε₁, hout⟩, ⟨ε₂, hε₂, hin⟩⟩ := hW.2.2.1 u (hUW hu) v huv
        let r : ℝ := min ε₁ ε₂
        refine ⟨r, lt_min hε₁ hε₂, fun _ _ ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩⟩
        · exact hout s (lt_of_lt_of_le hs (min_le_left _ _))
        · exact hin s (by linarith [min_le_right ε₁ ε₂])
      · exact ⟨1 / 2, by norm_num, fun hu huv ↦ (h ⟨hu, huv⟩).elim⟩
    choose ε hε_pos hε_mem using hex
    let C : Set (CompleteArcSpace X) := halfEdgeNbhd U (fun _ ↦ U) ε
    have hC_open : IsOpen C :=
      isOpen_halfEdgeNbhd hU (fun _ _ ↦ hU) (fun _ hu ↦ hu) (fun _ _ ↦ subset_rfl)
        (fun u _ v _ ↦ hε_pos u v)
    have hC_sub : C ⊆ W := by
      intro w hw
      rcases w with u | ⟨e', s⟩
      · exact hUW hw
      · rcases hw with ⟨_, _, huU, hvU⟩ | ⟨huU, hlt⟩ | ⟨hvU, hgt⟩
        · exact hUedge e'.val.1 huU e'.val.2 hvU e'.property s
        · exact (hε_mem e'.val.1 e'.val.2 huU e'.property).1 s hlt
        · exact (hε_mem e'.val.2 e'.val.1 hvU e'.property.symm).2 s hgt
    have hjoin_vert : ∀ u ∈ U, JoinedIn C (vertex x) (vertex u) := fun u hu ↦ by
      by_cases hxu : x = u
      · subst hxu; exact JoinedIn.refl hxU
      · refine ⟨edgeArc ⟨(x, u), hxu⟩, fun r ↦ ?_⟩
        change edgeArcFun ⟨(x, u), hxu⟩ r ∈ C
        by_cases hr0 : r.val = 0
        · rw [show r = 0 from Subtype.ext hr0, edgeArcFun_zero]
          exact hxU
        · by_cases hr1 : r.val = 1
          · rw [show r = 1 from Subtype.ext hr1, edgeArcFun_one]
            exact hu
          · have hpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr0)
            have hlt1 : r.val < 1 := lt_of_le_of_ne r.property.2 hr1
            have hr : r = ⟨r.val, hpos.le, hlt1.le⟩ := rfl
            rw [hr, edgeArcFun_of_mem_Ioo ⟨(x, u), hxu⟩ ⟨r.val, hpos, hlt1⟩]
            exact Or.inl ⟨x, hxU, hxU, hu⟩
    have hC_pc : IsPathConnected C := by
      refine ⟨vertex x, hxU, fun w hw ↦ ?_⟩
      rcases w with u | ⟨e', s⟩
      · exact hjoin_vert u hw
      · rcases hw with ⟨_, _, huU, hvU⟩ | ⟨huU, hlt⟩ | ⟨hvU, hgt⟩
        · exact (hjoin_vert e'.val.1 huU).trans
            (joinedIn_vertex_left_edgePt e' s huU fun _ _ ↦ Or.inl ⟨e'.val.1, huU, huU, hvU⟩)
        · exact (hjoin_vert e'.val.1 huU).trans
            (joinedIn_vertex_left_edgePt e' s huU fun s' hs' ↦
              Or.inr (Or.inl ⟨huU, lt_of_le_of_lt hs' hlt⟩))
        · exact (hjoin_vert e'.val.2 hvU).trans
            (joinedIn_vertex_right_edgePt e' s hvU fun s' hs' ↦
              Or.inr (Or.inr ⟨hvU, lt_of_lt_of_le hgt hs'⟩))
    exact ⟨C, hC_open.mem_nhds hxU, hC_pc, hC_sub.trans hWS⟩
  · obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.1 (hW.2.1 e)
    have htU : t.val ∈ U := by
      have : t ∈ Subtype.val ⁻¹' U := hpre.symm ▸ hzW
      exact this
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 (hU.inter isOpen_Ioo) t.val ⟨htU, t.property⟩
    let B : Set ℝ := Metric.ball t.val δ
    let P : Set OpenI := Subtype.val ⁻¹' B
    have hP_open : IsOpen P := Metric.isOpen_ball.preimage continuous_subtype_val
    have hP_sub : P ⊆ edgePt e ⁻¹' W := fun s hs ↦ by
      have : s.val ∈ U := (hδ_sub hs).1
      exact hpre ▸ this
    have hB_pc : IsPathConnected B := (convex_ball t.val δ).isPathConnected
      ⟨t.val, Metric.mem_ball_self hδ_pos⟩
    have hP_pc : IsPathConnected P := by
      obtain ⟨b₀, hb₀, hjoin⟩ := hB_pc
      refine ⟨⟨b₀, (hδ_sub hb₀).2⟩, hb₀, fun s hs ↦ ?_⟩
      obtain ⟨p, hp⟩ := hjoin hs
      refine ⟨{ toFun := fun r ↦ ⟨p r, (hδ_sub (hp r)).2⟩
                continuous_toFun := p.continuous.subtype_mk _
                source' := Subtype.ext p.source
                target' := Subtype.ext p.target }, fun r ↦ hp r⟩
    refine ⟨edgePt e '' P,
      ((isOpenEmbedding_edgePt e).isOpenMap P hP_open).mem_nhds
        ⟨t, Metric.mem_ball_self hδ_pos, rfl⟩,
      hP_pc.image (continuous_edgePt e), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hWS (hP_sub hs)

/-- `CompleteArcSpace X` is locally connected. -/
instance locallyConnectedSpace : LocallyConnectedSpace (CompleteArcSpace X) := inferInstance

/-- `CompleteArcSpace X` is locally arc connected whenever `X` is Hausdorff. -/
instance locallyArcConnectedSpace [T2Space X] : LocallyArcConnectedSpace (CompleteArcSpace X) :=
  locallyArcConnectedSpace_of_t2_locallyPathConnected

/-! ### Closed-hereditary negative transfers -/

/-- If `X` is not countably metacompact, neither is `CompleteArcSpace X`. -/
theorem not_countablyMetacompactSpace_of_not (h : ¬CountablyMetacompactSpace X) :
    ¬CountablyMetacompactSpace (CompleteArcSpace X) := fun _ ↦
  h isClosedEmbedding_vertex.countablyMetacompactSpace

/-- If `X` is not completely normal, neither is `CompleteArcSpace X`. -/
theorem not_completelyNormalSpace_of_not (h : ¬CompletelyNormalSpace X) :
    ¬CompletelyNormalSpace (CompleteArcSpace X) := fun _ ↦
  h isClosedEmbedding_vertex.isInducing.completelyNormalSpace

/-- If `X` is not perfectly normal, neither is `CompleteArcSpace X`. -/
theorem not_perfectlyNormalSpace_of_not (h : ¬PerfectlyNormalSpace X) :
    ¬PerfectlyNormalSpace (CompleteArcSpace X) := fun _ ↦
  h isClosedEmbedding_vertex.isInducing.perfectlyNormalSpace

end CompleteArcSpace

end TopologyByExample
