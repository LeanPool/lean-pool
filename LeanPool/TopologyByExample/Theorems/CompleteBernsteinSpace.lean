/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Metrizable.Basic
public import LeanPool.TopologyByExample.Spaces.BernsteinPlane
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Metacompactness
import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.Separation
public import LeanPool.TopologyByExample.Theorems.SeparationVariants

/-!
# The complete Bernstein space over a topological space

Given any topological space `X`, `CompleteBernsteinSpace X` adjoins a copy of the doubly-punctured
Bernstein plane `BernsteinPlane.carrier \ {p₀, p₁}` between every ordered pair of distinct points
of `X`, attaching the two punctures `p₀` and `p₁` to the two endpoints with the same collar and
internal-edge topology as `CompleteArcSpace X`.

Because every metric ball in `BernsteinPlane.carrier` is preconnected while `BernsteinPlane.carrier`
itself is totally path disconnected, `CompleteBernsteinSpace X` turns any nonempty totally path
disconnected space `X` into a connected, locally connected, totally path disconnected space while
preserving Hausdorffness, normality, complete normality, and closed-hereditary failures.

## Main results

* `TopologyByExample.CompleteBernsteinSpace.isClosedEmbedding_vertex`: `X` embeds as a closed
  subspace of `CompleteBernsteinSpace X`.
* `TopologyByExample.CompleteBernsteinSpace.isOpenEmbedding_edgePt`: each open edge embeds openly.
* `TopologyByExample.CompleteBernsteinSpace.t1Space`,
  `TopologyByExample.CompleteBernsteinSpace.t2Space`,
  `TopologyByExample.CompleteBernsteinSpace.t25Space`,
  `TopologyByExample.CompleteBernsteinSpace.functionallyHausdorffSpace`,
  `TopologyByExample.CompleteBernsteinSpace.regularSpace`,
  `TopologyByExample.CompleteBernsteinSpace.completelyRegularSpace`,
  `TopologyByExample.CompleteBernsteinSpace.normalSpace`,
  `TopologyByExample.CompleteBernsteinSpace.completelyNormalSpace`: separation transfers.
* `TopologyByExample.CompleteBernsteinSpace.countablyMetacompactSpace`: countable metacompactness
  passes from `X` to `CompleteBernsteinSpace X`.
* `TopologyByExample.CompleteBernsteinSpace.preconnectedSpace`,
  `TopologyByExample.CompleteBernsteinSpace.connectedSpace`,
  `TopologyByExample.CompleteBernsteinSpace.locallyConnectedSpace`,
  `TopologyByExample.CompleteBernsteinSpace.totallyPathDisconnectedSpace`: connectedness, local
  connectedness, and total path disconnectedness.
* `TopologyByExample.CompleteBernsteinSpace.not_biconnectedSpace`,
  `TopologyByExample.CompleteBernsteinSpace.not_stronglyConnectedSpace`: non-biconnectedness and
  non-strong connectedness for nontrivial inputs.
* `TopologyByExample.CompleteBernsteinSpace.not_t25Space_of_not`,
  `TopologyByExample.CompleteBernsteinSpace.not_functionallyHausdorffSpace_of_not`,
  `TopologyByExample.CompleteBernsteinSpace.not_regularSpace_of_not`,
  `TopologyByExample.CompleteBernsteinSpace.not_completelyRegularSpace_of_not`,
  `TopologyByExample.CompleteBernsteinSpace.not_countablyMetacompactSpace_of_not`,
  `TopologyByExample.CompleteBernsteinSpace.not_completelyNormalSpace_of_not`,
  `TopologyByExample.CompleteBernsteinSpace.not_perfectlyNormalSpace_of_not`: subspace and
  closed-hereditary failures pass from `X` to `CompleteBernsteinSpace X`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

namespace CompleteBernsteinSpace

/-- Ordered pairs of distinct points of `X`, indexing the Bernstein edges of
`CompleteBernsteinSpace X`. -/
abbrev Edge (X : Type*) : Type _ := { p : X × X // p.1 ≠ p.2 }

/-- The underlying Bernstein plane carrier. -/
abbrev Bernstein : Type := BernsteinPlane.carrier

/-- First chosen attachment point in `Bernstein`, lying on the vertical line `x = 0`. -/
def p₀ : Bernstein :=
  ⟨(BernsteinPlane.meets (BernsteinPlane.vertical 0)).choose,
    (BernsteinPlane.meets (BernsteinPlane.vertical 0)).choose_spec.2⟩

/-- Second chosen attachment point in `Bernstein`, lying on the vertical line `x = 1`. -/
def p₁ : Bernstein :=
  ⟨(BernsteinPlane.meets (BernsteinPlane.vertical 1)).choose,
    (BernsteinPlane.meets (BernsteinPlane.vertical 1)).choose_spec.2⟩

theorem p₀_fst : p₀.val.1 = 0 :=
  (BernsteinPlane.meets (BernsteinPlane.vertical 0)).choose_spec.1

theorem p₁_fst : p₁.val.1 = 1 :=
  (BernsteinPlane.meets (BernsteinPlane.vertical 1)).choose_spec.1

/-- The two attachment points `p₀` and `p₁` are distinct. -/
theorem p₀_ne_p₁ : p₀ ≠ p₁ := by
  intro h
  have h1 : p₀.val.1 = p₁.val.1 := congrArg (fun z : Bernstein ↦ z.val.1) h
  rw [p₀_fst, p₁_fst] at h1
  norm_num at h1

/-- Distance between the two attachment points `p₀` and `p₁`. -/
def d₀ : ℝ := dist p₀ p₁

theorem d₀_pos : 0 < d₀ := dist_pos.2 p₀_ne_p₁

/-- The doubly-punctured Bernstein plane used as the interior of each edge. -/
abbrev OpenB : Type := { w : Bernstein // w ≠ p₀ ∧ w ≠ p₁ }

/-- Every metric ball in `Bernstein` is preconnected. -/
theorem isPreconnected_ball (z : Bernstein) (r : ℝ) :
    IsPreconnected (Metric.ball z r) :=
  BernsteinPlane.isPreconnected_ball z r

/-- `Bernstein` is preconnected. -/
theorem preconnectedSpace_bernstein : PreconnectedSpace Bernstein :=
  Subtype.preconnectedSpace BernsteinPlane.isPreconnected_carrier

/-- `Bernstein` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace_bernstein : TotallyPathDisconnectedSpace Bernstein :=
  BernsteinPlane.totally_path_disconnected

/-- `OpenB` is totally path disconnected. -/
theorem totallyPathDisconnectedSpace_openB : TotallyPathDisconnectedSpace OpenB := by
  let _ : TotallyPathDisconnectedSpace Bernstein := totallyPathDisconnectedSpace_bernstein
  exact TotallyPathDisconnectedSpace.of_injective Subtype.val_injective continuous_subtype_val

end CompleteBernsteinSpace

/-- The complete Bernstein space over `X`, joining every ordered pair of distinct points of `X`
by a copy of the doubly-punctured Bernstein plane. -/
def CompleteBernsteinSpace (X : Type*) : Type _ :=
  X ⊕ (CompleteBernsteinSpace.Edge X × CompleteBernsteinSpace.OpenB)

namespace CompleteBernsteinSpace

variable {X : Type*}

/-- Inclusion of the vertex set `X` into `CompleteBernsteinSpace X`. -/
def vertex (x : X) : CompleteBernsteinSpace X := Sum.inl x

/-- Inclusion of an open Bernstein edge interior `OpenB` along `e : Edge X`. -/
def edgePt (e : Edge X) (s : OpenB) : CompleteBernsteinSpace X := Sum.inr (e, s)

theorem vertex_injective : Function.Injective (vertex : X → CompleteBernsteinSpace X) :=
  Sum.inl_injective

theorem edgePt_injective (e : Edge X) : Function.Injective (edgePt e) :=
  fun _ _ h ↦ Prod.mk.inj (Sum.inr.inj h) |>.2

theorem vertex_ne_edgePt (x : X) (e : Edge X) (s : OpenB) : vertex x ≠ edgePt e s :=
  Sum.inl_ne_inr

theorem edgePt_eq_iff {e₁ e₂ : Edge X} {s₁ s₂ : OpenB} :
    edgePt e₁ s₁ = edgePt e₂ s₂ ↔ e₁ = e₂ ∧ s₁ = s₂ :=
  ⟨fun h ↦ Prod.mk.inj (Sum.inr.inj h), fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩

instance nonempty [Nonempty X] : Nonempty (CompleteBernsteinSpace X) :=
  ⟨vertex (Classical.arbitrary X)⟩

instance nontrivial [Nontrivial X] : Nontrivial (CompleteBernsteinSpace X) :=
  vertex_injective.nontrivial

/-- If `X` is nontrivial, `CompleteBernsteinSpace X` is not a subsingleton. -/
theorem not_subsingleton [Nontrivial X] : ¬Subsingleton (CompleteBernsteinSpace X) :=
  not_subsingleton_iff_nontrivial.2 inferInstance

/-! ### Topology on `CompleteBernsteinSpace X` -/

variable [TopologicalSpace X]

/-- The open-set predicate defining the topology on `CompleteBernsteinSpace X`. -/
def IsOpenSet (W : Set (CompleteBernsteinSpace X)) : Prop :=
  IsOpen (vertex ⁻¹' W) ∧
  (∀ e : Edge X, IsOpen (edgePt e ⁻¹' W)) ∧
  (∀ x, vertex x ∈ W → ∀ y (hxy : x ≠ y),
    (∃ ε : ℝ, 0 < ε ∧ ∀ s : OpenB, dist s.val p₀ < ε → edgePt ⟨(x, y), hxy⟩ s ∈ W) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ s : OpenB, dist s.val p₁ < ε → edgePt ⟨(y, x), hxy.symm⟩ s ∈ W)) ∧
  (∀ x, vertex x ∈ W → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ vertex ⁻¹' W ∧
    ∀ u ∈ U, ∀ v ∈ U, ∀ (huv : u ≠ v), ∀ s : OpenB, edgePt ⟨(u, v), huv⟩ s ∈ W)

instance instTopologicalSpace : TopologicalSpace (CompleteBernsteinSpace X) where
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
      refine ⟨⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs ↦
        ⟨h₁out s (lt_of_lt_of_le hs (min_le_left _ _)),
         h₂out s (lt_of_lt_of_le hs (min_le_right _ _))⟩⟩,
        ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦
          ⟨h₁in s (lt_of_lt_of_le hs (min_le_left _ _)),
           h₂in s (lt_of_lt_of_le hs (min_le_right _ _))⟩⟩⟩
    · obtain ⟨U₁, hU₁, hx₁, hsub₁, hedge₁⟩ := h₁.2.2.2 x hx.1
      obtain ⟨U₂, hU₂, hx₂, hsub₂, hedge₂⟩ := h₂.2.2.2 x hx.2
      exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩,
        inter_subset_inter hsub₁ hsub₂,
        fun u hu v hv huv s ↦ ⟨hedge₁ u hu.1 v hv.1 huv s, hedge₂ u hu.2 v hv.2 huv s⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, fun e ↦ ?_, fun x hx y hxy ↦ ?_, fun x hx ↦ ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun W hW ↦ (hS W hW).1
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun W hW ↦ (hS W hW).2.1 e
    · obtain ⟨W, hW, hxW⟩ := mem_sUnion.1 hx
      obtain ⟨⟨ε₁, hε₁, hout⟩, ⟨ε₂, hε₂, hin⟩⟩ := (hS W hW).2.2.1 x hxW y hxy
      exact ⟨⟨ε₁, hε₁, fun s hs ↦ mem_sUnion.2 ⟨W, hW, hout s hs⟩⟩,
        ⟨ε₂, hε₂, fun s hs ↦ mem_sUnion.2 ⟨W, hW, hin s hs⟩⟩⟩
    · obtain ⟨W, hW, hxW⟩ := mem_sUnion.1 hx
      obtain ⟨U, hU, hxU, hsub, hedge⟩ := (hS W hW).2.2.2 x hxW
      exact ⟨U, hU, hxU, hsub.trans (preimage_mono (subset_sUnion_of_mem hW)),
        fun u hu v hv huv s ↦ mem_sUnion.2 ⟨W, hW, hedge u hu v hv huv s⟩⟩

theorem isOpen_iff {W : Set (CompleteBernsteinSpace X)} : IsOpen W ↔ IsOpenSet W := Iff.rfl

theorem continuous_vertex : Continuous (vertex : X → CompleteBernsteinSpace X) :=
  continuous_def.2 fun _ hW ↦ hW.1

theorem continuous_edgePt (e : Edge X) : Continuous (edgePt e) :=
  continuous_def.2 fun _ hW ↦ hW.2.1 e

/-- A set containing no vertices is open whenever its trace on every open edge is open. -/
theorem isOpen_of_disjoint_range_vertex {W : Set (CompleteBernsteinSpace X)}
    (hdisj : ∀ x, vertex x ∉ W) (hedge : ∀ e : Edge X, IsOpen (edgePt e ⁻¹' W)) :
    IsOpen W := by
  refine ⟨?_, hedge, fun x hx ↦ (hdisj x hx).elim, fun x hx ↦ (hdisj x hx).elim⟩
  have hpre : vertex ⁻¹' W = ∅ := eq_empty_of_forall_notMem hdisj
  rw [hpre]
  exact isOpen_empty

/-- A general open neighbourhood of `vertex '' U`: it contains all internal edges inside the
sub-neighbourhoods `N x` (`x ∈ U`) and collars of radius `ε u v` around endpoints in `U`. -/
def halfEdgeNbhd (U : Set X) (N : X → Set X) (ε : X → X → ℝ) : Set (CompleteBernsteinSpace X) :=
  { z | match z with
    | Sum.inl x => x ∈ U
    | Sum.inr (e, s) =>
      (∃ x ∈ U, e.val.1 ∈ N x ∧ e.val.2 ∈ N x) ∨
      (e.val.1 ∈ U ∧ dist s.val p₀ < ε e.val.1 e.val.2) ∨
      (e.val.2 ∈ U ∧ dist s.val p₁ < ε e.val.2 e.val.1) }

omit [TopologicalSpace X] in
theorem preimage_vertex_halfEdgeNbhd (U : Set X) (N : X → Set X) (ε : X → X → ℝ) :
    vertex ⁻¹' halfEdgeNbhd U N ε = U := rfl

theorem isOpen_halfEdgeNbhd {U : Set X} {N : X → Set X} {ε : X → X → ℝ}
    (hU : IsOpen U) (hN_open : ∀ x ∈ U, IsOpen (N x)) (hN_mem : ∀ x ∈ U, x ∈ N x)
    (hN_sub : ∀ x ∈ U, N x ⊆ U) (hε : ∀ u ∈ U, ∀ v, u ≠ v → 0 < ε u v) :
    IsOpen (halfEdgeNbhd U N ε) := by
  refine ⟨hU, fun e ↦ ?_, fun x hx y hxy ↦ ?_, fun x hx ↦ ?_⟩
  · have hset : edgePt e ⁻¹' halfEdgeNbhd U N ε =
        { s : OpenB | ∃ x ∈ U, e.val.1 ∈ N x ∧ e.val.2 ∈ N x } ∪
        ({ s : OpenB | e.val.1 ∈ U } ∩ { s : OpenB | dist s.val p₀ < ε e.val.1 e.val.2 }) ∪
        ({ s : OpenB | e.val.2 ∈ U } ∩ { s : OpenB | dist s.val p₁ < ε e.val.2 e.val.1 }) := by
      ext s
      change ((∃ x ∈ U, e.val.1 ∈ N x ∧ e.val.2 ∈ N x) ∨
        (e.val.1 ∈ U ∧ dist s.val p₀ < ε e.val.1 e.val.2) ∨
        (e.val.2 ∈ U ∧ dist s.val p₁ < ε e.val.2 e.val.1)) ↔
        (((∃ x ∈ U, e.val.1 ∈ N x ∧ e.val.2 ∈ N x) ∨
          (e.val.1 ∈ U ∧ dist s.val p₀ < ε e.val.1 e.val.2)) ∨
          (e.val.2 ∈ U ∧ dist s.val p₁ < ε e.val.2 e.val.1))
      exact or_assoc.symm
    rw [hset]
    exact (isOpen_const.union
      (isOpen_const.inter
        (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const))).union
      (isOpen_const.inter
        (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const))
  · exact ⟨⟨ε x y, hε x hx y hxy, fun _ hs ↦ Or.inr (Or.inl ⟨hx, hs⟩)⟩,
      ⟨ε x y, hε x hx y hxy, fun _ hs ↦ Or.inr (Or.inr ⟨hx, hs⟩)⟩⟩
  · exact ⟨N x, hN_open x hx, hN_mem x hx, hN_sub x hx,
      fun _ hu _ hv _ _ ↦ Or.inl ⟨x, hx, hu, hv⟩⟩

/-- Canonical open lift of an open set `U ⊆ X` with collar radius `r`. -/
def openLiftWith (U : Set X) (r : ℝ) : Set (CompleteBernsteinSpace X) :=
  halfEdgeNbhd U (fun _ ↦ U) (fun _ _ ↦ r)

theorem isOpen_openLiftWith {U : Set X} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) :
    IsOpen (openLiftWith U r) :=
  isOpen_halfEdgeNbhd hU (fun _ _ ↦ hU) (fun _ hx ↦ hx) (fun _ _ ↦ subset_rfl)
    (fun _ _ _ _ ↦ hr)

omit [TopologicalSpace X] in
theorem preimage_vertex_openLiftWith (U : Set X) (r : ℝ) :
    vertex ⁻¹' openLiftWith U r = U := rfl

/-! ### Embeddings of vertices and open edges -/

/-- The vertex map `X → CompleteBernsteinSpace X` is a closed embedding. -/
theorem isClosedEmbedding_vertex : IsClosedEmbedding (vertex : X → CompleteBernsteinSpace X) := by
  refine ⟨⟨⟨?_⟩, vertex_injective⟩, ?_⟩
  · ext U
    rw [isOpen_induced_iff]
    refine ⟨fun hU ↦ ⟨openLiftWith U (d₀ / 2), isOpen_openLiftWith hU (half_pos d₀_pos),
      preimage_vertex_openLiftWith U (d₀ / 2)⟩, ?_⟩
    rintro ⟨W, hW, rfl⟩
    exact hW.1
  · rw [← isOpen_compl_iff]
    refine isOpen_of_disjoint_range_vertex (fun x hx ↦ hx (mem_range_self x)) fun e ↦ ?_
    have hpre : edgePt e ⁻¹' (range vertex)ᶜ = univ := by
      ext s
      simp only [mem_preimage, mem_compl_iff, mem_range, mem_univ, iff_true]
      rintro ⟨x, hx⟩
      exact vertex_ne_edgePt x e s hx
    rw [hpre]
    exact isOpen_univ

/-- Each open edge `OpenB → CompleteBernsteinSpace X` is an open embedding. -/
theorem isOpenEmbedding_edgePt (e : Edge X) : IsOpenEmbedding (edgePt e) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_edgePt e)
    (edgePt_injective e) fun P hP ↦ ?_
  refine isOpen_of_disjoint_range_vertex ?_ fun e' ↦ ?_
  · rintro x ⟨s, _, hs⟩
    exact vertex_ne_edgePt x e s hs.symm
  · by_cases he : e' = e
    · subst he
      rwa [preimage_image_eq _ (edgePt_injective e')]
    · have hpre : edgePt e' ⁻¹' (edgePt e '' P) = ∅ := by
        ext s
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
        rintro ⟨t, _, ht⟩
        exact he (edgePt_eq_iff.1 ht).1.symm
      rw [hpre]
      exact isOpen_empty

/-! ### T₁ and Hausdorff separation -/

/-- `CompleteBernsteinSpace X` is T₁ whenever `X` is T₁. -/
instance t1Space [T1Space X] : T1Space (CompleteBernsteinSpace X) where
  t1 z := by
    rw [← isOpen_compl_iff]
    rcases z with x | ⟨e, s⟩
    · change IsOpen ({vertex x}ᶜ : Set (CompleteBernsteinSpace X))
      refine ⟨?_, fun e ↦ ?_, fun y hy w hwy ↦ ?_, fun y hy ↦ ?_⟩
      · have hpre : vertex ⁻¹' ({vertex x}ᶜ) = ({x}ᶜ : Set X) := by
          ext u
          simp [vertex_injective.eq_iff]
        rw [hpre]
        exact isClosed_singleton.isOpen_compl
      · have hpre : edgePt e ⁻¹' ({vertex x}ᶜ) = univ := by
          ext t
          exact iff_of_true (vertex_ne_edgePt x e t).symm trivial
        rw [hpre]
        exact isOpen_univ
      · refine ⟨⟨1, one_pos, fun t _ ↦ (vertex_ne_edgePt x _ t).symm⟩,
          ⟨1, one_pos, fun t _ ↦ (vertex_ne_edgePt x _ t).symm⟩⟩
      · refine ⟨{x}ᶜ, isClosed_singleton.isOpen_compl, ?_, ?_,
          fun _ _ _ _ _ t ↦ (vertex_ne_edgePt x _ t).symm⟩
        · exact fun h ↦ hy (congrArg vertex h)
        · intro u hu hux
          exact hu (vertex_injective hux)
    · change IsOpen ({edgePt e s}ᶜ : Set (CompleteBernsteinSpace X))
      refine ⟨?_, fun e' ↦ ?_, fun y _ w hwy ↦ ?_, fun y _ ↦ ?_⟩
      · have hpre : vertex ⁻¹' ({edgePt e s}ᶜ) = univ := by
          ext u
          exact iff_of_true (vertex_ne_edgePt u e s) trivial
        rw [hpre]
        exact isOpen_univ
      · by_cases he : e' = e
        · subst he
          have hpre : edgePt e' ⁻¹' ({edgePt e' s}ᶜ) = ({s}ᶜ : Set OpenB) := by
            ext t
            simp [edgePt_eq_iff]
          rw [hpre]
          exact isClosed_singleton.isOpen_compl
        · have hpre : edgePt e' ⁻¹' ({edgePt e s}ᶜ) = univ := by
            ext t
            simp [edgePt_eq_iff, he]
          rw [hpre]
          exact isOpen_univ
      · refine ⟨⟨dist s.val p₀, dist_pos.2 s.property.1, fun t ht heq ↦ ?_⟩,
          ⟨dist s.val p₁, dist_pos.2 s.property.2, fun t ht heq ↦ ?_⟩⟩
        · obtain ⟨_, rfl⟩ := edgePt_eq_iff.1 heq
          exact lt_irrefl _ ht
        · obtain ⟨_, rfl⟩ := edgePt_eq_iff.1 heq
          exact lt_irrefl _ ht
      · by_cases hy1 : y = e.val.1
        · refine ⟨{e.val.2}ᶜ, isClosed_singleton.isOpen_compl, ?_,
            fun u _ ↦ vertex_ne_edgePt u e s, fun u _ v hv huv t heq ↦ ?_⟩
          · rw [hy1]
            exact e.property
          · obtain ⟨he', _⟩ := edgePt_eq_iff.1 heq
            exact hv (congrArg (fun p : Edge X ↦ p.val.2) he')
        · refine ⟨{e.val.1}ᶜ, isClosed_singleton.isOpen_compl, hy1,
            fun u _ ↦ vertex_ne_edgePt u e s, fun u hu v _ huv t heq ↦ ?_⟩
          obtain ⟨he', _⟩ := edgePt_eq_iff.1 heq
          exact hu (congrArg (fun p : Edge X ↦ p.val.1) he')

omit [TopologicalSpace X] in
theorem disjoint_openLiftWith {U V : Set X} (hUV : Disjoint U V) {r : ℝ} (hr : r ≤ d₀ / 2) :
    Disjoint (openLiftWith U r) (openLiftWith V r) := by
  rw [disjoint_left]
  intro z hzU hzV
  rcases z with x | ⟨e, s⟩
  · exact disjoint_left.1 hUV hzU hzV
  · rcases hzU with ⟨_, _, huU, hvU⟩ | ⟨huU, hsU⟩ | ⟨hvU, hsU⟩
    · rcases hzV with ⟨_, _, huV, _⟩ | ⟨huV, _⟩ | ⟨hvV, _⟩
      · exact disjoint_left.1 hUV huU huV
      · exact disjoint_left.1 hUV huU huV
      · exact disjoint_left.1 hUV hvU hvV
    · rcases hzV with ⟨_, _, huV, _⟩ | ⟨huV, _⟩ | ⟨_, hsV⟩
      · exact disjoint_left.1 hUV huU huV
      · exact disjoint_left.1 hUV huU huV
      · have htri : d₀ ≤ dist s.val p₀ + dist s.val p₁ := by
          simpa [d₀, dist_comm] using dist_triangle p₀ s.val p₁
        linarith
    · rcases hzV with ⟨_, _, _, hvV⟩ | ⟨_, hsV⟩ | ⟨hvV, _⟩
      · exact disjoint_left.1 hUV hvU hvV
      · have htri : d₀ ≤ dist s.val p₀ + dist s.val p₁ := by
          simpa [d₀, dist_comm] using dist_triangle p₀ s.val p₁
        linarith
      · exact disjoint_left.1 hUV hvU hvV

private theorem t2Separation_vertex_edgePt [T2Space X] (x : X) (e : Edge X) (s : OpenB) :
    ∃ U V : Set (CompleteBernsteinSpace X), IsOpen U ∧ IsOpen V ∧
      vertex x ∈ U ∧ edgePt e s ∈ V ∧ Disjoint U V := by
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
  let r : ℝ := min (dist s.val p₀) (dist s.val p₁) / 2
  have hs0 : 0 < dist s.val p₀ := dist_pos.2 s.property.1
  have hs1 : 0 < dist s.val p₁ := dist_pos.2 s.property.2
  have hr_pos : 0 < r := half_pos (lt_min hs0 hs1)
  have hr_lt0 : r < dist s.val p₀ := by
    have hle : min (dist s.val p₀) (dist s.val p₁) ≤ dist s.val p₀ := min_le_left _ _
    change min (dist s.val p₀) (dist s.val p₁) / 2 < dist s.val p₀
    linarith
  have hr_lt1 : r < dist s.val p₁ := by
    have hle : min (dist s.val p₀) (dist s.val p₁) ≤ dist s.val p₁ := min_le_right _ _
    change min (dist s.val p₀) (dist s.val p₁) / 2 < dist s.val p₁
    linarith
  let P : Set OpenB := { t : OpenB | r < dist t.val p₀ ∧ r < dist t.val p₁ }
  have hP : IsOpen P :=
    (isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const)).inter
      (isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const))
  refine ⟨openLiftWith U r, edgePt e '' P, isOpen_openLiftWith hU hr_pos,
    (isOpenEmbedding_edgePt e).isOpenMap P hP, hxU, ⟨s, ⟨hr_lt0, hr_lt1⟩, rfl⟩, ?_⟩
  rw [disjoint_left]
  rintro _ hzU ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rcases hzU with ⟨_, _, he1, he2⟩ | ⟨_, hlt⟩ | ⟨_, hlt⟩
  · exact hnotBoth ⟨he1, he2⟩
  · linarith
  · linarith

/-- `CompleteBernsteinSpace X` is Hausdorff whenever `X` is Hausdorff. -/
instance t2Space [T2Space X] : T2Space (CompleteBernsteinSpace X) where
  t2 z₁ z₂ hne := by
    rcases z₁ with x₁ | ⟨e₁, s₁⟩ <;> rcases z₂ with x₂ | ⟨e₂, s₂⟩
    · have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg vertex h)
      obtain ⟨U, V, hU, hV, hx₁, hx₂, hUV⟩ := t2_separation hx
      exact ⟨openLiftWith U (d₀ / 2), openLiftWith V (d₀ / 2),
        isOpen_openLiftWith hU (half_pos d₀_pos), isOpen_openLiftWith hV (half_pos d₀_pos),
        hx₁, hx₂, disjoint_openLiftWith hUV le_rfl⟩
    · exact t2Separation_vertex_edgePt x₁ e₂ s₂
    · obtain ⟨U, V, hU, hV, hx₂, hs₁, hUV⟩ := t2Separation_vertex_edgePt x₂ e₁ s₁
      exact ⟨V, U, hV, hU, hs₁, hx₂, hUV.symm⟩
    · by_cases he : e₁ = e₂
      · subst he
        have hs : s₁ ≠ s₂ := fun h ↦ hne (congrArg (edgePt e₁) h)
        obtain ⟨P, Q, hP, hQ, hs₁, hs₂, hPQ⟩ := t2_separation hs
        refine ⟨edgePt e₁ '' P, edgePt e₁ '' Q,
          (isOpenEmbedding_edgePt e₁).isOpenMap P hP,
          (isOpenEmbedding_edgePt e₁).isOpenMap Q hQ,
          ⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, rfl⟩, ?_⟩
        exact disjoint_image_of_injective (edgePt_injective e₁) hPQ
      · refine ⟨edgePt e₁ '' univ, edgePt e₂ '' univ,
          (isOpenEmbedding_edgePt e₁).isOpenMap univ isOpen_univ,
          (isOpenEmbedding_edgePt e₂).isOpenMap univ isOpen_univ,
          ⟨s₁, trivial, rfl⟩, ⟨s₂, trivial, rfl⟩, ?_⟩
        rw [disjoint_left]
        rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, _, ht⟩
        exact he (edgePt_eq_iff.1 ht).1.symm

/-! ### Normality and complete normality -/

private theorem exists_collar_avoiding_closed {F : Set (CompleteBernsteinSpace X)} (hF : IsClosed F)
    {U : Set X} (hUF : ∀ x ∈ U, vertex x ∉ F) :
    ∃ ε : X → X → ℝ,
      (∀ u ∈ U, ∀ v, u ≠ v → 0 < ε u v ∧ ε u v ≤ d₀ / 4) ∧
      (∀ u ∈ U, ∀ v, ∀ huv : u ≠ v, ∀ s : OpenB,
        dist s.val p₀ ≤ ε u v → edgePt ⟨(u, v), huv⟩ s ∉ F) ∧
      (∀ u ∈ U, ∀ v, ∀ huv : u ≠ v, ∀ s : OpenB,
        dist s.val p₁ ≤ ε u v → edgePt ⟨(v, u), huv.symm⟩ s ∉ F) := by
  classical
  have hex : ∀ u v : X, ∃ r : ℝ,
      0 < r ∧ r ≤ d₀ / 4 ∧
      (u ∈ U → ∀ huv : u ≠ v,
        (∀ s : OpenB, dist s.val p₀ ≤ r → edgePt ⟨(u, v), huv⟩ s ∉ F) ∧
        (∀ s : OpenB, dist s.val p₁ ≤ r → edgePt ⟨(v, u), huv.symm⟩ s ∉ F)) := by
    intro u v
    by_cases h : u ∈ U ∧ u ≠ v
    · obtain ⟨hu, huv⟩ := h
      obtain ⟨⟨δ₁, hδ₁, hout⟩, ⟨δ₂, hδ₂, hin⟩⟩ := hF.isOpen_compl.2.2.1 u (hUF u hu) v huv
      let r : ℝ := min (min δ₁ δ₂ / 2) (d₀ / 4)
      have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
      have hr_pos : 0 < r := lt_min (half_pos hmin_pos) (by linarith [d₀_pos])
      have hr_le : r ≤ d₀ / 4 := min_le_right _ _
      have hr_lt₁ : r < δ₁ := by
        have h1 : r ≤ min δ₁ δ₂ / 2 := min_le_left _ _
        have h2 : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
        linarith
      have hr_lt₂ : r < δ₂ := by
        have h1 : r ≤ min δ₁ δ₂ / 2 := min_le_left _ _
        have h2 : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
        linarith
      refine ⟨r, hr_pos, hr_le, fun _ huv' ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩⟩
      · exact hout s (lt_of_le_of_lt hs hr_lt₁)
      · exact hin s (lt_of_le_of_lt hs hr_lt₂)
    · refine ⟨d₀ / 4, by linarith [d₀_pos], le_rfl, fun hu huv ↦ (h ⟨hu, huv⟩).elim⟩
  choose ε hε_pos hε_le hε_avoid using hex
  exact ⟨ε, fun u _ v _ ↦ ⟨hε_pos u v, hε_le u v⟩,
    fun u hu v huv s hs ↦ (hε_avoid u v hu huv).1 s hs,
    fun u hu v huv s hs ↦ (hε_avoid u v hu huv).2 s hs⟩

private theorem exists_internal_nbhd_avoiding_closed
    {F : Set (CompleteBernsteinSpace X)} (hF : IsClosed F)
    {U : Set X} (hU : IsOpen U) (hUF : ∀ x ∈ U, vertex x ∉ F) :
    ∃ N : X → Set X,
      (∀ x ∈ U, IsOpen (N x)) ∧
      (∀ x ∈ U, x ∈ N x) ∧
      (∀ x ∈ U, N x ⊆ U) ∧
      (∀ x ∈ U, ∀ u ∈ N x, ∀ v ∈ N x, ∀ huv : u ≠ v, ∀ s : OpenB,
        edgePt ⟨(u, v), huv⟩ s ∉ F) := by
  classical
  have hex : ∀ x : X, ∃ N : Set X,
      x ∈ U → IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧
        ∀ u ∈ N, ∀ v ∈ N, ∀ huv : u ≠ v, ∀ s : OpenB, edgePt ⟨(u, v), huv⟩ s ∉ F := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨V, hV, hxV, _, hedge⟩ := hF.isOpen_compl.2.2.2 x (hUF x hx)
      exact ⟨V ∩ U, fun _ ↦ ⟨hV.inter hU, ⟨hxV, hx⟩, inter_subset_right,
        fun u hu v hv huv s ↦ hedge u hu.1 v hv.1 huv s⟩⟩
    · exact ⟨∅, fun h ↦ (hx h).elim⟩
  choose N hN using hex
  exact ⟨N, fun x hx ↦ (hN x hx).1, fun x hx ↦ (hN x hx).2.1,
    fun x hx ↦ (hN x hx).2.2.1, fun x hx ↦ (hN x hx).2.2.2⟩

/-- Core separation lemma: separated subsets of `CompleteBernsteinSpace X` whose vertex traces
admit disjoint open neighbourhoods in `X` admit disjoint open neighbourhoods in
`CompleteBernsteinSpace X`. -/
private theorem exists_disjoint_open_of_separated_and_vertex_sep
    {A B : Set (CompleteBernsteinSpace X)} (hAB : Disjoint (closure A) B)
    (hBA : Disjoint A (closure B))
    {U₀ V₀ : Set X} (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) (hUV₀ : Disjoint U₀ V₀)
    (hAU₀ : vertex ⁻¹' A ⊆ U₀) (hBV₀ : vertex ⁻¹' B ⊆ V₀) :
    ∃ G_A G_B : Set (CompleteBernsteinSpace X), IsOpen G_A ∧ IsOpen G_B ∧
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
  let O_A : Set (CompleteBernsteinSpace X) := halfEdgeNbhd U_A N εA
  let O_B : Set (CompleteBernsteinSpace X) := halfEdgeNbhd U_B M εB
  have hOA_open : IsOpen O_A :=
    isOpen_halfEdgeNbhd hU_A hN_open hN_mem hN_sub fun u hu v huv ↦ (hεA_bd u hu v huv).1
  have hOB_open : IsOpen O_B :=
    isOpen_halfEdgeNbhd hU_B hM_open hM_mem hM_sub fun u hu v huv ↦ (hεB_bd u hu v huv).1
  have hO_disj : Disjoint O_A O_B := by
    rw [disjoint_left]
    intro z hzA hzB
    rcases z with x | ⟨e, s⟩
    · exact disjoint_left.1 hU_disj hzA hzB
    · rcases hzA with ⟨x, hx, huN, hvN⟩ | ⟨huA, hsA⟩ | ⟨hvA, hsA⟩
      · have huA : e.val.1 ∈ U_A := hN_sub x hx huN
        have hvA : e.val.2 ∈ U_A := hN_sub x hx hvN
        rcases hzB with ⟨y, hy, huM, _⟩ | ⟨huB, _⟩ | ⟨hvB, _⟩
        · exact disjoint_left.1 hU_disj huA (hM_sub y hy huM)
        · exact disjoint_left.1 hU_disj huA huB
        · exact disjoint_left.1 hU_disj hvA hvB
      · rcases hzB with ⟨y, hy, huM, _⟩ | ⟨huB, _⟩ | ⟨hvB, hsB⟩
        · exact disjoint_left.1 hU_disj huA (hM_sub y hy huM)
        · exact disjoint_left.1 hU_disj huA huB
        · have h1 := (hεA_bd e.val.1 huA e.val.2 e.property).2
          have h2 := (hεB_bd e.val.2 hvB e.val.1 e.property.symm).2
          have htri : d₀ ≤ dist s.val p₀ + dist s.val p₁ := by
            simpa [d₀, dist_comm] using dist_triangle p₀ s.val p₁
          linarith [d₀_pos]
      · rcases hzB with ⟨y, hy, _, hvM⟩ | ⟨huB, hsB⟩ | ⟨hvB, _⟩
        · exact disjoint_left.1 hU_disj hvA (hM_sub y hy hvM)
        · have h1 := (hεA_bd e.val.2 hvA e.val.1 e.property.symm).2
          have h2 := (hεB_bd e.val.1 huB e.val.2 e.property).2
          have htri : d₀ ≤ dist s.val p₀ + dist s.val p₁ := by
            simpa [d₀, dist_comm] using dist_triangle p₀ s.val p₁
          linarith [d₀_pos]
        · exact disjoint_left.1 hU_disj hvA hvB
  have hcl_OB_A : ∀ e : Edge X, Disjoint (closure (edgePt e ⁻¹' O_B)) (edgePt e ⁻¹' A) := by
    intro e
    by_cases hM_both : ∃ y ∈ U_B, e.val.1 ∈ M y ∧ e.val.2 ∈ M y
    · obtain ⟨y, hy, huM, hvM⟩ := hM_both
      rw [disjoint_right]
      intro s hsA _
      exact hM_avoid y hy e.val.1 huM e.val.2 hvM e.property s (subset_closure hsA)
    · let F : Set OpenB :=
        ({ s : OpenB | e.val.1 ∈ U_B } ∩ { s : OpenB | dist s.val p₀ ≤ εB e.val.1 e.val.2 }) ∪
        ({ s : OpenB | e.val.2 ∈ U_B } ∩ { s : OpenB | dist s.val p₁ ≤ εB e.val.2 e.val.1 })
      have hF_closed : IsClosed F :=
        (isClosed_const.inter
          (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const)).union
          (isClosed_const.inter
            (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const))
      have hsub_F : edgePt e ⁻¹' O_B ⊆ F := by
        intro s hs
        rcases hs with hboth | ⟨huB, hlt⟩ | ⟨hvB, hlt⟩
        · exact (hM_both hboth).elim
        · exact Or.inl ⟨huB, hlt.le⟩
        · exact Or.inr ⟨hvB, hlt.le⟩
      refine (disjoint_left.2 fun s hsF hsA ↦ ?_).mono_left (closure_minimal hsub_F hF_closed)
      rcases hsF with ⟨huB, hle⟩ | ⟨hvB, hle⟩
      · exact hεB_out e.val.1 huB e.val.2 e.property s hle (subset_closure hsA)
      · exact hεB_in e.val.2 hvB e.val.1 e.property.symm s hle (subset_closure hsA)
  have hcl_OA_B : ∀ e : Edge X, Disjoint (closure (edgePt e ⁻¹' O_A)) (edgePt e ⁻¹' B) := by
    intro e
    by_cases hN_both : ∃ x ∈ U_A, e.val.1 ∈ N x ∧ e.val.2 ∈ N x
    · obtain ⟨x, hx, huN, hvN⟩ := hN_both
      rw [disjoint_right]
      intro s hsB _
      exact hN_avoid x hx e.val.1 huN e.val.2 hvN e.property s (subset_closure hsB)
    · let F : Set OpenB :=
        ({ s : OpenB | e.val.1 ∈ U_A } ∩ { s : OpenB | dist s.val p₀ ≤ εA e.val.1 e.val.2 }) ∪
        ({ s : OpenB | e.val.2 ∈ U_A } ∩ { s : OpenB | dist s.val p₁ ≤ εA e.val.2 e.val.1 })
      have hF_closed : IsClosed F :=
        (isClosed_const.inter
          (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const)).union
          (isClosed_const.inter
            (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const))
      have hsub_F : edgePt e ⁻¹' O_A ⊆ F := by
        intro s hs
        rcases hs with hboth | ⟨huA, hlt⟩ | ⟨hvA, hlt⟩
        · exact (hN_both hboth).elim
        · exact Or.inl ⟨huA, hlt.le⟩
        · exact Or.inr ⟨hvA, hlt.le⟩
      refine (disjoint_left.2 fun s hsF hsB ↦ ?_).mono_left (closure_minimal hsub_F hF_closed)
      rcases hsF with ⟨huA, hle⟩ | ⟨hvA, hle⟩
      · exact hεA_out e.val.1 huA e.val.2 e.property s hle (subset_closure hsB)
      · exact hεA_in e.val.2 hvA e.val.1 e.property.symm s hle (subset_closure hsB)
  have hedge_sep : ∀ e : Edge X, ∃ P Q : Set OpenB, IsOpen P ∧ IsOpen Q ∧
      edgePt e ⁻¹' A ⊆ P ∧ edgePt e ⁻¹' B ⊆ Q ∧ Disjoint P Q := by
    intro e
    have h1 : Disjoint (closure (edgePt e ⁻¹' A)) (edgePt e ⁻¹' B) :=
      (hAB.preimage (edgePt e)).mono_left ((continuous_edgePt e).closure_preimage_subset A)
    have h2 : Disjoint (edgePt e ⁻¹' A) (closure (edgePt e ⁻¹' B)) :=
      (hBA.preimage (edgePt e)).mono_right ((continuous_edgePt e).closure_preimage_subset B)
    exact separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
  choose P₀ Q₀ hP₀ hQ₀ hAP₀ hBQ₀ hPQ₀ using hedge_sep
  let P : Edge X → Set OpenB := fun e ↦ P₀ e \ closure (edgePt e ⁻¹' O_B)
  let Q : Edge X → Set OpenB := fun e ↦ Q₀ e \ closure (edgePt e ⁻¹' O_A)
  have hP_open : ∀ e, IsOpen (P e) := fun e ↦ (hP₀ e).sdiff isClosed_closure
  have hQ_open : ∀ e, IsOpen (Q e) := fun e ↦ (hQ₀ e).sdiff isClosed_closure
  let G_A : Set (CompleteBernsteinSpace X) := O_A ∪ ⋃ e : Edge X, edgePt e '' P e
  let G_B : Set (CompleteBernsteinSpace X) := O_B ∪ ⋃ e : Edge X, edgePt e '' Q e
  refine ⟨G_A, G_B,
    hOA_open.union (isOpen_iUnion fun e ↦ (isOpenEmbedding_edgePt e).isOpenMap _ (hP_open e)),
    hOB_open.union (isOpen_iUnion fun e ↦ (isOpenEmbedding_edgePt e).isOpenMap _ (hQ_open e)),
    ?_, ?_, ?_⟩
  · intro z hz
    rcases z with x | ⟨e, s⟩
    · exact Or.inl (hA_sub hz)
    · exact Or.inr (mem_iUnion.2 ⟨e, s, ⟨hAP₀ e hz, disjoint_right.1 (hcl_OB_A e) hz⟩, rfl⟩)
  · intro z hz
    rcases z with x | ⟨e, s⟩
    · exact Or.inl (hB_sub hz)
    · exact Or.inr (mem_iUnion.2 ⟨e, s, ⟨hBQ₀ e hz, disjoint_right.1 (hcl_OA_B e) hz⟩, rfl⟩)
  · rw [disjoint_left]
    intro z hzA hzB
    rcases hzA with hzOA | hzPA
    · rcases hzB with hzOB | hzQB
      · exact disjoint_left.1 hO_disj hzOA hzOB
      · obtain ⟨e, s, ⟨_, hsnot⟩, rfl⟩ := mem_iUnion.1 hzQB
        exact hsnot (subset_closure hzOA)
    · obtain ⟨e₁, s₁, ⟨hsP, hsnot⟩, rfl⟩ := mem_iUnion.1 hzPA
      rcases hzB with hzOB | hzQB
      · exact hsnot (subset_closure hzOB)
      · obtain ⟨e₂, s₂, ⟨hsQ, _⟩, heq⟩ := mem_iUnion.1 hzQB
        obtain ⟨rfl, rfl⟩ := edgePt_eq_iff.1 heq
        exact disjoint_left.1 (hPQ₀ e₂) hsP hsQ

/-- `CompleteBernsteinSpace X` is normal whenever `X` is normal. -/
instance normalSpace [NormalSpace X] : NormalSpace (CompleteBernsteinSpace X) where
  normal A B hA hB hAB := by
    have hA' : IsClosed (vertex ⁻¹' A) := hA.preimage continuous_vertex
    have hB' : IsClosed (vertex ⁻¹' B) := hB.preimage continuous_vertex
    obtain ⟨U₀, V₀, hU₀, hV₀, hAU₀, hBV₀, hUV₀⟩ :=
      normal_separation hA' hB' (hAB.preimage vertex)
    exact exists_disjoint_open_of_separated_and_vertex_sep
      (by rwa [hA.closure_eq]) (by rwa [hB.closure_eq]) hU₀ hV₀ hUV₀ hAU₀ hBV₀

/-- `CompleteBernsteinSpace X` is completely normal whenever `X` is completely normal. -/
instance completelyNormalSpace [CompletelyNormalSpace X] :
    CompletelyNormalSpace (CompleteBernsteinSpace X) where
  completely_normal A B hAB hBA := by
    have h1 : Disjoint (closure (vertex ⁻¹' A)) (vertex ⁻¹' B) :=
      (hAB.preimage vertex).mono_left (continuous_vertex.closure_preimage_subset A)
    have h2 : Disjoint (vertex ⁻¹' A) (closure (vertex ⁻¹' B)) :=
      (hBA.preimage vertex).mono_right (continuous_vertex.closure_preimage_subset B)
    obtain ⟨U₀, V₀, hU₀, hV₀, hAU₀, hBV₀, hUV₀⟩ :=
      separatedNhds_iff_disjoint.2 (completely_normal h1 h2)
    exact separatedNhds_iff_disjoint.1
      (exists_disjoint_open_of_separated_and_vertex_sep hAB hBA hU₀ hV₀ hUV₀ hAU₀ hBV₀)

/-! ### Edge maps, connectedness, and local connectedness -/

/-- The canonical continuous map from `Bernstein` onto the closed edge `e : Edge X`. -/
def edgeMap (e : Edge X) (w : Bernstein) : CompleteBernsteinSpace X :=
  if h0 : w = p₀ then vertex e.val.1
  else if h1 : w = p₁ then vertex e.val.2
  else edgePt e ⟨w, h0, h1⟩

omit [TopologicalSpace X] in
theorem edgeMap_p₀ (e : Edge X) : edgeMap e p₀ = vertex e.val.1 := by
  simp [edgeMap]

omit [TopologicalSpace X] in
theorem edgeMap_p₁ (e : Edge X) : edgeMap e p₁ = vertex e.val.2 := by
  simp [edgeMap, p₀_ne_p₁.symm]

omit [TopologicalSpace X] in
theorem edgeMap_of_mem_openB (e : Edge X) (s : OpenB) :
    edgeMap e s.val = edgePt e s := by
  simp [edgeMap, s.property.1, s.property.2]

theorem continuous_edgeMap (e : Edge X) : Continuous (edgeMap e) := by
  rw [continuous_def]
  intro W hW
  rw [isOpen_iff_mem_nhds]
  intro w hw
  by_cases h0 : w = p₀
  · subst h0
    have hv : vertex e.val.1 ∈ W := by simpa [edgeMap] using hw
    obtain ⟨⟨ε, hε, hout⟩, _⟩ := hW.2.2.1 e.val.1 hv e.val.2 e.property
    let r : ℝ := min ε d₀
    have hr : 0 < r := lt_min hε d₀_pos
    refine Filter.mem_of_superset (Metric.ball_mem_nhds p₀ hr) fun q hq ↦ ?_
    change edgeMap e q ∈ W
    by_cases hq0 : q = p₀
    · simpa [edgeMap, hq0] using hv
    · have hq1 : q ≠ p₁ := by
        intro heq
        subst heq
        have hlt : dist p₁ p₀ < d₀ := lt_of_lt_of_le hq (min_le_right _ _)
        rw [dist_comm] at hlt
        exact lt_irrefl _ hlt
      have hq_lt : dist q p₀ < ε := lt_of_lt_of_le hq (min_le_left _ _)
      simpa [edgeMap, hq0, hq1] using hout ⟨q, hq0, hq1⟩ hq_lt
  · by_cases h1 : w = p₁
    · subst h1
      have hv : vertex e.val.2 ∈ W := by simpa [edgeMap, p₀_ne_p₁.symm] using hw
      obtain ⟨_, ⟨ε, hε, hin⟩⟩ := hW.2.2.1 e.val.2 hv e.val.1 e.property.symm
      let r : ℝ := min ε d₀
      have hr : 0 < r := lt_min hε d₀_pos
      refine Filter.mem_of_superset (Metric.ball_mem_nhds p₁ hr) fun q hq ↦ ?_
      change edgeMap e q ∈ W
      have hq0 : q ≠ p₀ := by
        intro heq
        subst heq
        have hlt : dist p₀ p₁ < d₀ := lt_of_lt_of_le hq (min_le_right _ _)
        exact lt_irrefl _ hlt
      by_cases hq1 : q = p₁
      · rw [hq1, edgeMap_p₁]; exact hv
      · have hq_lt : dist q p₁ < ε := lt_of_lt_of_le hq (min_le_left _ _)
        have heq : (⟨(e.val.1, e.val.2), e.property.symm.symm⟩ : Edge X) = e := rfl
        have hmem := hin ⟨q, hq0, hq1⟩ hq_lt
        simpa [edgeMap, hq0, hq1, heq] using hmem
    · have hpt : edgePt e ⟨w, h0, h1⟩ ∈ W := by simpa [edgeMap, h0, h1] using hw
      obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.1 (hW.2.1 e)
      have hwU : w ∈ U := by
        have : (⟨w, h0, h1⟩ : OpenB) ∈ Subtype.val ⁻¹' U := hpre.symm ▸ hpt
        exact this
      let S : Set Bernstein := U ∩ ({p₀, p₁}ᶜ : Set Bernstein)
      have hS : IsOpen S :=
        hU.inter (isClosed_singleton.union isClosed_singleton).isOpen_compl
      have hwS : w ∈ S := ⟨hwU, by simp [h0, h1]⟩
      refine Filter.mem_of_superset (hS.mem_nhds hwS) fun q ⟨hqU, hqnot⟩ ↦ ?_
      have hq0 : q ≠ p₀ := fun h ↦ hqnot (Or.inl h)
      have hq1 : q ≠ p₁ := fun h ↦ hqnot (Or.inr h)
      have hmem : (⟨q, hq0, hq1⟩ : OpenB) ∈ edgePt e ⁻¹' W := hpre ▸ hqU
      simpa [edgeMap, hq0, hq1] using hmem

/-- `CompleteBernsteinSpace X` is preconnected. -/
instance preconnectedSpace : PreconnectedSpace (CompleteBernsteinSpace X) := by
  let _ : PreconnectedSpace Bernstein := preconnectedSpace_bernstein
  refine ⟨?_⟩
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
  · have hEmpty : IsEmpty (CompleteBernsteinSpace X) :=
      ⟨fun z ↦ match z with
        | Sum.inl x => hE.false x
        | Sum.inr (e, _) => hE.false e.val.1⟩
    exact (Set.subsingleton_of_subsingleton (s := univ)).isPreconnected
  · refine isPreconnected_of_forall (vertex x₀) fun z _ ↦ ?_
    have hvv : ∀ x : X, ∃ S : Set (CompleteBernsteinSpace X),
        IsPreconnected S ∧ vertex x₀ ∈ S ∧ vertex x ∈ S := fun x ↦ by
      by_cases h : x₀ = x
      · subst h
        exact ⟨{vertex x₀}, isPreconnected_singleton, rfl, rfl⟩
      · refine ⟨range (edgeMap ⟨(x₀, x), h⟩),
          isPreconnected_range (continuous_edgeMap _),
          ⟨p₀, edgeMap_p₀ _⟩, ⟨p₁, edgeMap_p₁ _⟩⟩
    rcases z with x | ⟨e, s⟩
    · obtain ⟨S, hS, h0, hx⟩ := hvv x
      exact ⟨S, subset_univ _, h0, hx, hS⟩
    · obtain ⟨S₁, hS₁, h0, h1⟩ := hvv e.val.1
      let S₂ : Set (CompleteBernsteinSpace X) := range (edgeMap e)
      have hS₂ : IsPreconnected S₂ := isPreconnected_range (continuous_edgeMap e)
      have hv1 : vertex e.val.1 ∈ S₂ := ⟨p₀, edgeMap_p₀ e⟩
      have hs2 : edgePt e s ∈ S₂ := ⟨s.val, edgeMap_of_mem_openB e s⟩
      exact ⟨S₁ ∪ S₂, subset_univ _, Or.inl h0, Or.inr hs2,
        hS₁.union' ⟨vertex e.val.1, h1, hv1⟩ hS₂⟩

/-- `CompleteBernsteinSpace X` is connected whenever `X` is nonempty. -/
instance connectedSpace [Nonempty X] : ConnectedSpace (CompleteBernsteinSpace X) where
  isPreconnected_univ := preconnectedSpace.isPreconnected_univ
  toNonempty := inferInstance

/-- `CompleteBernsteinSpace X` is locally connected. -/
instance locallyConnectedSpace : LocallyConnectedSpace (CompleteBernsteinSpace X) := by
  classical
  let _ : PreconnectedSpace Bernstein := preconnectedSpace_bernstein
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro z S hS
  obtain ⟨W, hWS, hW, hzW⟩ := mem_nhds_iff.1 hS
  rcases z with x | ⟨e, s⟩
  · obtain ⟨U, hU, hxU, hUW, hUedge⟩ := hW.2.2.2 x hzW
    have hex : ∀ u v : X, ∃ r : ℝ, 0 < r ∧ r ≤ d₀ / 2 ∧
        (u ∈ U → ∀ huv : u ≠ v,
          (∀ t : OpenB, dist t.val p₀ < r → edgePt ⟨(u, v), huv⟩ t ∈ W) ∧
          (∀ t : OpenB, dist t.val p₁ < r → edgePt ⟨(v, u), huv.symm⟩ t ∈ W)) := by
      intro u v
      by_cases h : u ∈ U ∧ u ≠ v
      · obtain ⟨hu, huv⟩ := h
        obtain ⟨⟨ε₁, hε₁, hout⟩, ⟨ε₂, hε₂, hin⟩⟩ := hW.2.2.1 u (hUW hu) v huv
        let r : ℝ := min (min ε₁ ε₂) (d₀ / 2)
        refine ⟨r, lt_min (lt_min hε₁ hε₂) (half_pos d₀_pos), min_le_right _ _,
          fun _ _ ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
        · exact hout t (lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_left _ _)))
        · exact hin t (lt_of_lt_of_le ht ((min_le_left _ _).trans (min_le_right _ _)))
      · exact ⟨d₀ / 2, half_pos d₀_pos, le_rfl, fun hu huv ↦ (h ⟨hu, huv⟩).elim⟩
    choose ε hε_pos hε_le hε_mem using hex
    let C : Set (CompleteBernsteinSpace X) := halfEdgeNbhd U (fun _ ↦ U) ε
    have hC_open : IsOpen C :=
      isOpen_halfEdgeNbhd hU (fun _ _ ↦ hU) (fun _ hu ↦ hu) (fun _ _ ↦ subset_rfl)
        (fun u _ v _ ↦ hε_pos u v)
    have hC_sub : C ⊆ W := by
      intro w hw
      rcases w with u | ⟨e', t⟩
      · exact hUW hw
      · rcases hw with ⟨_, _, huU, hvU⟩ | ⟨huU, hlt⟩ | ⟨hvU, hlt⟩
        · exact hUedge e'.val.1 huU e'.val.2 hvU e'.property t
        · exact (hε_mem e'.val.1 e'.val.2 huU e'.property).1 t hlt
        · exact (hε_mem e'.val.2 e'.val.1 hvU e'.property.symm).2 t hlt
    have hconn_vert : ∀ u ∈ U, ∃ T ⊆ C, vertex x ∈ T ∧ vertex u ∈ T ∧ IsPreconnected T :=
      fun u hu ↦ by
        by_cases hxu : x = u
        · subst hxu
          exact ⟨{vertex x}, singleton_subset_iff.2 hxU, rfl, rfl, isPreconnected_singleton⟩
        · refine ⟨range (edgeMap ⟨(x, u), hxu⟩), ?_,
            ⟨p₀, edgeMap_p₀ _⟩, ⟨p₁, edgeMap_p₁ _⟩,
            isPreconnected_range (continuous_edgeMap _)⟩
          rintro _ ⟨q, rfl⟩
          by_cases hq0 : q = p₀
          · rw [hq0, edgeMap_p₀]; exact hxU
          · by_cases hq1 : q = p₁
            · rw [hq1, edgeMap_p₁]; exact hu
            · simp only [edgeMap, hq0, hq1, ↓reduceDIte]
              exact Or.inl ⟨x, hxU, hxU, hu⟩
    have hC_conn : IsPreconnected C := by
      refine isPreconnected_of_forall (vertex x) fun w hw ↦ ?_
      rcases w with u | ⟨e', t⟩
      · exact hconn_vert u hw
      · rcases hw with ⟨_, _, huU, hvU⟩ | ⟨huU, hlt⟩ | ⟨hvU, hlt⟩
        · obtain ⟨T₁, hT₁C, hxT₁, huT₁, hT₁⟩ := hconn_vert e'.val.1 huU
          let T₂ : Set (CompleteBernsteinSpace X) := range (edgeMap e')
          have hT₂C : T₂ ⊆ C := by
            rintro _ ⟨q, rfl⟩
            by_cases hq0 : q = p₀
            · rw [hq0, edgeMap_p₀]; exact huU
            · by_cases hq1 : q = p₁
              · rw [hq1, edgeMap_p₁]; exact hvU
              · simp only [edgeMap, hq0, hq1, ↓reduceDIte]
                exact Or.inl ⟨e'.val.1, huU, huU, hvU⟩
          exact ⟨T₁ ∪ T₂, union_subset hT₁C hT₂C, Or.inl hxT₁,
            Or.inr ⟨t.val, edgeMap_of_mem_openB e' t⟩,
            hT₁.union' ⟨vertex e'.val.1, huT₁, ⟨p₀, edgeMap_p₀ e'⟩⟩
              (isPreconnected_range (continuous_edgeMap e'))⟩
        · obtain ⟨T₁, hT₁C, hxT₁, huT₁, hT₁⟩ := hconn_vert e'.val.1 huU
          let r := ε e'.val.1 e'.val.2
          let T₂ : Set (CompleteBernsteinSpace X) := edgeMap e' '' Metric.ball p₀ r
          have hT₂C : T₂ ⊆ C := by
            rintro _ ⟨q, hq, rfl⟩
            by_cases hq0 : q = p₀
            · rw [hq0, edgeMap_p₀]; exact huU
            · have hq1 : q ≠ p₁ := by
                intro heq
                subst heq
                have hle : r ≤ d₀ / 2 := hε_le e'.val.1 e'.val.2
                have hlt' : dist p₁ p₀ < r := hq
                rw [dist_comm] at hlt'
                change d₀ < r at hlt'
                linarith [d₀_pos]
              simp only [edgeMap, hq0, hq1, ↓reduceDIte]
              exact Or.inr (Or.inl ⟨huU, hq⟩)
          have hT₂ : IsPreconnected T₂ :=
            (isPreconnected_ball p₀ r).image _ (continuous_edgeMap e').continuousOn
          have hv1 : vertex e'.val.1 ∈ T₂ :=
            ⟨p₀, Metric.mem_ball_self (hε_pos e'.val.1 e'.val.2), edgeMap_p₀ e'⟩
          have ht2 : edgePt e' t ∈ T₂ := ⟨t.val, hlt, edgeMap_of_mem_openB e' t⟩
          exact ⟨T₁ ∪ T₂, union_subset hT₁C hT₂C, Or.inl hxT₁, Or.inr ht2,
            hT₁.union' ⟨vertex e'.val.1, huT₁, hv1⟩ hT₂⟩
        · obtain ⟨T₁, hT₁C, hxT₁, hvT₁, hT₁⟩ := hconn_vert e'.val.2 hvU
          let r := ε e'.val.2 e'.val.1
          let T₂ : Set (CompleteBernsteinSpace X) := edgeMap e' '' Metric.ball p₁ r
          have hT₂C : T₂ ⊆ C := by
            rintro _ ⟨q, hq, rfl⟩
            have hq0 : q ≠ p₀ := by
              intro heq
              subst heq
              have hle : r ≤ d₀ / 2 := hε_le e'.val.2 e'.val.1
              have hlt' : dist p₀ p₁ < r := hq
              change d₀ < r at hlt'
              linarith [d₀_pos]
            by_cases hq1 : q = p₁
            · rw [hq1, edgeMap_p₁]; exact hvU
            · simp only [edgeMap, hq0, hq1, ↓reduceDIte]
              exact Or.inr (Or.inr ⟨hvU, hq⟩)
          have hT₂ : IsPreconnected T₂ :=
            (isPreconnected_ball p₁ r).image _ (continuous_edgeMap e').continuousOn
          have hv2 : vertex e'.val.2 ∈ T₂ :=
            ⟨p₁, Metric.mem_ball_self (hε_pos e'.val.2 e'.val.1), edgeMap_p₁ e'⟩
          have ht2 : edgePt e' t ∈ T₂ := ⟨t.val, hlt, edgeMap_of_mem_openB e' t⟩
          exact ⟨T₁ ∪ T₂, union_subset hT₁C hT₂C, Or.inl hxT₁, Or.inr ht2,
            hT₁.union' ⟨vertex e'.val.2, hvT₁, hv2⟩ hT₂⟩
    exact ⟨C, hC_open.mem_nhds hxU, hC_conn, hC_sub.trans hWS⟩
  · obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.1 (hW.2.1 e)
    have hsU : s.val ∈ U := by
      have : s ∈ Subtype.val ⁻¹' U := hpre.symm ▸ hzW
      exact this
    have hO_open : IsOpen (U ∩ ({p₀, p₁}ᶜ : Set Bernstein)) :=
      hU.inter (isClosed_singleton.union isClosed_singleton).isOpen_compl
    have hsO : s.val ∈ U ∩ ({p₀, p₁}ᶜ : Set Bernstein) :=
      ⟨hsU, by simp [s.property.1, s.property.2]⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hO_open s.val hsO
    let B : Set Bernstein := Metric.ball s.val δ
    let P : Set OpenB := Subtype.val ⁻¹' B
    have hP_open : IsOpen P := Metric.isOpen_ball.preimage continuous_subtype_val
    have hP_sub : P ⊆ edgePt e ⁻¹' W := fun t ht ↦ by
      have : t.val ∈ U := (hδ_sub ht).1
      exact hpre ▸ this
    have himg : edgePt e '' P = edgeMap e '' B := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t.val, ht, edgeMap_of_mem_openB e t⟩
      · rintro ⟨q, hq, rfl⟩
        have hqnot := (hδ_sub hq).2
        have hq0 : q ≠ p₀ := fun h ↦ hqnot (Or.inl h)
        have hq1 : q ≠ p₁ := fun h ↦ hqnot (Or.inr h)
        exact ⟨⟨q, hq0, hq1⟩, hq, (edgeMap_of_mem_openB e ⟨q, hq0, hq1⟩).symm⟩
    refine ⟨edgePt e '' P,
      ((isOpenEmbedding_edgePt e).isOpenMap P hP_open).mem_nhds
        ⟨s, Metric.mem_ball_self hδ_pos, rfl⟩,
      ?_, ?_⟩
    · rw [himg]
      exact (isPreconnected_ball s.val δ).image _ (continuous_edgeMap e).continuousOn
    · rintro _ ⟨t, ht, rfl⟩
      exact hWS (hP_sub ht)

/-! ### Total path disconnectedness -/

/-- `CompleteBernsteinSpace X` is totally path disconnected whenever `X` is totally path
disconnected. -/
instance totallyPathDisconnectedSpace [TotallyPathDisconnectedSpace X] :
    TotallyPathDisconnectedSpace (CompleteBernsteinSpace X) where
  eq_of_joined a b h := by
    obtain ⟨γ⟩ := h
    by_cases hedge : ∃ (t₀ : unitInterval) (e : Edge X) (s : OpenB), γ t₀ = edgePt e s
    · obtain ⟨t₀, e, s, ht₀⟩ := hedge
      let _ : TotallyPathDisconnectedSpace OpenB := totallyPathDisconnectedSpace_openB
      let K : Set unitInterval := γ ⁻¹' {edgePt e s}
      have hK_closed : IsClosed K := isClosed_singleton.preimage γ.continuous
      have hK_open : IsOpen K := by
        rw [isOpen_iff_mem_nhds]
        intro t ht
        have hγt : γ t = edgePt e s := ht
        have hV_open : IsOpen (γ ⁻¹' range (edgePt e)) :=
          (isOpenEmbedding_edgePt e).isOpen_range.preimage γ.continuous
        obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
          Metric.isOpen_iff.1 hV_open t ⟨s, hγt.symm⟩
        refine Filter.mem_of_superset (Metric.ball_mem_nhds t hδ_pos) fun t' ht' ↦ ?_
        have hball_conv : Convex ℝ (Subtype.val '' Metric.ball t δ) := by
          have heq : (Subtype.val '' Metric.ball t δ : Set ℝ) =
              Metric.ball t.val δ ∩ Set.Icc (0 : ℝ) 1 := by
            ext r
            constructor
            · rintro ⟨q, hq, rfl⟩
              exact ⟨hq, q.property⟩
            · rintro ⟨hq, hr⟩
              exact ⟨⟨r, hr⟩, hq, rfl⟩
          rw [heq]
          exact (convex_ball t.val δ).inter (convex_Icc 0 1)
        let seg : unitInterval → unitInterval := fun r ↦
          ⟨(1 - r.val) * t.val + r.val * t'.val, by
            have hmem := hball_conv ⟨t, Metric.mem_ball_self hδ_pos, rfl⟩
              ⟨t', ht', rfl⟩ (sub_nonneg.2 r.property.2) r.property.1 (by ring)
            rcases hmem with ⟨q, _, hq⟩
            simpa [smul_eq_mul] using hq ▸ q.property⟩
        have hseg_cont : Continuous seg :=
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)).subtype_mk _
        have hseg_mem : ∀ r : unitInterval, seg r ∈ Metric.ball t δ := fun r ↦ by
          have hmem := hball_conv ⟨t, Metric.mem_ball_self hδ_pos, rfl⟩
            ⟨t', ht', rfl⟩ (sub_nonneg.2 r.property.2) r.property.1 (by ring)
          rcases hmem with ⟨q, hq, hqeq⟩
          have hq' : q = seg r := Subtype.ext (by simpa [seg, smul_eq_mul] using hqeq)
          exact hq' ▸ hq
        have hlift : ∀ r : unitInterval, ∃ w : OpenB, edgePt e w = γ (seg r) :=
          fun r ↦ hδ_sub (hseg_mem r)
        choose f hf using hlift
        have hf_cont : Continuous f := by
          rw [(isOpenEmbedding_edgePt e).isInducing.continuous_iff]
          have hcomp : (edgePt e ∘ f) = γ ∘ seg := funext hf
          rw [hcomp]
          exact γ.continuous.comp hseg_cont
        have hf0 : f 0 = s := by
          apply edgePt_injective e
          rw [hf 0]
          have h0 : seg 0 = t := Subtype.ext (by simp [seg])
          rw [h0, hγt]
        have hf1 : edgePt e (f 1) = γ t' := by
          rw [hf 1]
          have h1 : seg 1 = t' := Subtype.ext (by simp [seg])
          rw [h1]
        have hjoined : Joined (f 0) (f 1) :=
          ⟨{ toFun := f, continuous_toFun := hf_cont, source' := rfl, target' := rfl }⟩
        have heq : f 0 = f 1 := TotallyPathDisconnectedSpace.eq_of_joined _ _ hjoined
        change γ t' = edgePt e s
        rw [← hf1, ← heq, hf0]
      have hK_univ : K = univ := IsClopen.eq_univ ⟨hK_closed, hK_open⟩ ⟨t₀, ht₀⟩
      have h0 : γ 0 = edgePt e s := by
        have : (0 : unitInterval) ∈ K := hK_univ ▸ mem_univ 0
        exact this
      have h1 : γ 1 = edgePt e s := by
        have : (1 : unitInterval) ∈ K := hK_univ ▸ mem_univ 1
        exact this
      exact γ.source.symm.trans (h0.trans (h1.symm.trans γ.target))
    · push Not at hedge
      have hlift : ∀ t : unitInterval, ∃ x : X, vertex x = γ t := fun t ↦ by
        rcases hγt : γ t with x | ⟨e, s⟩
        · exact ⟨x, rfl⟩
        · exact (hedge t e s hγt).elim
      choose f hf using hlift
      have hf_cont : Continuous f := by
        rw [isClosedEmbedding_vertex.isInducing.continuous_iff]
        have hcomp : (vertex ∘ f) = γ := funext hf
        rw [hcomp]
        exact γ.continuous
      have hjoined : Joined (f 0) (f 1) :=
        ⟨{ toFun := f, continuous_toFun := hf_cont, source' := rfl, target' := rfl }⟩
      have heq : f 0 = f 1 := TotallyPathDisconnectedSpace.eq_of_joined _ _ hjoined
      exact γ.source.symm.trans
        ((hf 0).symm.trans ((congrArg vertex heq).trans ((hf 1).trans γ.target)))

/-! ### Non-biconnectedness and non-strong connectedness -/

/-- Auxiliary interior point on the vertical line `x = 2`. -/
private def q₁ : Bernstein :=
  ⟨(BernsteinPlane.meets (BernsteinPlane.vertical 2)).choose,
    (BernsteinPlane.meets (BernsteinPlane.vertical 2)).choose_spec.2⟩

/-- Auxiliary interior point on the vertical line `x = 3`. -/
private def q₂ : Bernstein :=
  ⟨(BernsteinPlane.meets (BernsteinPlane.vertical 3)).choose,
    (BernsteinPlane.meets (BernsteinPlane.vertical 3)).choose_spec.2⟩

private theorem q₁_fst : q₁.val.1 = 2 :=
  (BernsteinPlane.meets (BernsteinPlane.vertical 2)).choose_spec.1

private theorem q₂_fst : q₂.val.1 = 3 :=
  (BernsteinPlane.meets (BernsteinPlane.vertical 3)).choose_spec.1

private theorem ball_nontrivial (z : Bernstein) {r : ℝ} (hr : 0 < r) :
    (Metric.ball z r).Nontrivial := by
  let c : ℝ × ℝ := (z.val.1 + r / 2, z.val.2)
  have hc_open : IsOpen (Metric.ball c (r / 4)) := Metric.isOpen_ball
  obtain ⟨w, hw_ball, hw_car⟩ := BernsteinPlane.dense_carrier.inter_open_nonempty
    (Metric.ball c (r / 4)) hc_open ⟨c, Metric.mem_ball_self (by linarith)⟩
  have hzc : dist z.val c = r / 2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp [c, abs_of_pos (half_pos hr), (half_pos hr).le]
  have hwz : dist w z.val < r := by
    have h1 : dist w c < r / 4 := hw_ball
    have h2 : dist c z.val = r / 2 := by rw [dist_comm, hzc]
    have htri : dist w z.val ≤ dist w c + dist c z.val := dist_triangle w c z.val
    linarith
  have hw_ne : (⟨w, hw_car⟩ : Bernstein) ≠ z := by
    intro heq
    have h1 : w = z.val := congrArg Subtype.val heq
    rw [h1] at hw_ball
    have : dist z.val c < r / 4 := hw_ball
    linarith
  exact ⟨z, Metric.mem_ball_self hr, ⟨w, hw_car⟩, hwz, hw_ne.symm⟩

/-- For any nontrivial `X`, `CompleteBernsteinSpace X` is not biconnected. -/
theorem not_biconnectedSpace [Nontrivial X] : ¬BiconnectedSpace (CompleteBernsteinSpace X) := by
  intro _
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let e : Edge X := ⟨(x, y), hxy⟩
  let B₁ : Set Bernstein := Metric.ball q₁ (1 / 3)
  let B₂ : Set Bernstein := Metric.ball q₂ (1 / 3)
  have hdist_fst : ∀ a b : Bernstein, |a.val.1 - b.val.1| ≤ dist a b := fun a b ↦ by
    change |a.val.1 - b.val.1| ≤ dist a.val b.val
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_left _ _
  have hB₁_avoid : ∀ w ∈ B₁, w ≠ p₀ ∧ w ≠ p₁ := fun w hw ↦ by
    have h1 : |w.val.1 - q₁.val.1| ≤ dist w q₁ := hdist_fst w q₁
    have hlt : dist w q₁ < 1 / 3 := hw
    rw [q₁_fst] at h1
    constructor
    · intro heq; subst heq; rw [p₀_fst] at h1; norm_num at h1; linarith
    · intro heq; subst heq; rw [p₁_fst] at h1; norm_num at h1; linarith
  have hB₂_avoid : ∀ w ∈ B₂, w ≠ p₀ ∧ w ≠ p₁ := fun w hw ↦ by
    have h1 : |w.val.1 - q₂.val.1| ≤ dist w q₂ := hdist_fst w q₂
    have hlt : dist w q₂ < 1 / 3 := hw
    rw [q₂_fst] at h1
    constructor
    · intro heq; subst heq; rw [p₀_fst] at h1; norm_num at h1; linarith
    · intro heq; subst heq; rw [p₁_fst] at h1; norm_num at h1; linarith
  have hdisj_B : Disjoint B₁ B₂ := by
    rw [disjoint_left]
    intro w hw1 hw2
    have h1 : |w.val.1 - q₁.val.1| ≤ dist w q₁ := hdist_fst w q₁
    have h2 : |w.val.1 - q₂.val.1| ≤ dist w q₂ := hdist_fst w q₂
    have hlt1 : dist w q₁ < 1 / 3 := hw1
    have hlt2 : dist w q₂ < 1 / 3 := hw2
    rw [q₁_fst] at h1
    rw [q₂_fst] at h2
    have h1' := abs_le.1 (h1.trans hlt1.le)
    have h2' := abs_le.1 (h2.trans hlt2.le)
    linarith
  have hdisj : Disjoint (edgeMap e '' B₁) (edgeMap e '' B₂) := by
    rw [disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    have ha1 := hB₁_avoid w₁ hw₁
    have ha2 := hB₂_avoid w₂ hw₂
    simp only [edgeMap, ha1.1, ha1.2, ha2.1, ha2.2, ↓reduceDIte] at heq
    have hw : w₁ = w₂ := congrArg Subtype.val (edgePt_eq_iff.1 heq).2.symm
    exact disjoint_left.1 hdisj_B hw₁ (hw ▸ hw₂)
  have hnt₁ : (edgeMap e '' B₁).Nontrivial := by
    obtain ⟨a, ha, b, hb, hab⟩ := ball_nontrivial q₁ (r := 1 / 3) (by norm_num)
    refine ⟨edgeMap e a, ⟨a, ha, rfl⟩, edgeMap e b, ⟨b, hb, rfl⟩, fun heq ↦ hab ?_⟩
    have ha' := hB₁_avoid a ha
    have hb' := hB₁_avoid b hb
    simp only [edgeMap, ha'.1, ha'.2, hb'.1, hb'.2, ↓reduceDIte] at heq
    exact congrArg Subtype.val (edgePt_eq_iff.1 heq).2
  have hnt₂ : (edgeMap e '' B₂).Nontrivial := by
    obtain ⟨a, ha, b, hb, hab⟩ := ball_nontrivial q₂ (r := 1 / 3) (by norm_num)
    refine ⟨edgeMap e a, ⟨a, ha, rfl⟩, edgeMap e b, ⟨b, hb, rfl⟩, fun heq ↦ hab ?_⟩
    have ha' := hB₂_avoid a ha
    have hb' := hB₂_avoid b hb
    simp only [edgeMap, ha'.1, ha'.2, hb'.1, hb'.2, ↓reduceDIte] at heq
    exact congrArg Subtype.val (edgePt_eq_iff.1 heq).2
  have hsub := BiconnectedSpace.subsingleton_or_subsingleton
    ((isPreconnected_ball q₁ (1 / 3)).image _ (continuous_edgeMap e).continuousOn)
    ((isPreconnected_ball q₂ (1 / 3)).image _ (continuous_edgeMap e).continuousOn)
    hdisj
  rcases hsub with hs | hs
  · exact hnt₁.not_subsingleton hs
  · exact hnt₂.not_subsingleton hs

/-- For any nontrivial T₁ space `X`, `CompleteBernsteinSpace X` is not strongly connected. -/
theorem not_stronglyConnectedSpace [T1Space X] [Nontrivial X] :
    ¬StronglyConnectedSpace (CompleteBernsteinSpace X) := by
  classical
  intro hSC
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let e : Edge X := ⟨(x, y), hxy⟩
  have hdist_fst : ∀ a b : Bernstein, |a.val.1 - b.val.1| ≤ dist a b := fun a b ↦ by
    change |a.val.1 - b.val.1| ≤ dist a.val b.val
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_left _ _
  have hq1_ne0 : q₁ ≠ p₀ := by
    intro heq
    have h1 : q₁.val.1 = p₀.val.1 := congrArg (fun z : Bernstein ↦ z.val.1) heq
    rw [q₁_fst, p₀_fst] at h1
    norm_num at h1
  have hq1_ne1 : q₁ ≠ p₁ := by
    intro heq
    have h1 : q₁.val.1 = p₁.val.1 := congrArg (fun z : Bernstein ↦ z.val.1) heq
    rw [q₁_fst, p₁_fst] at h1
    norm_num at h1
  let q₁' : OpenB := ⟨q₁, hq1_ne0, hq1_ne1⟩
  let g : OpenB → ℝ := fun s ↦ max 0 (1 / 3 - dist s.val q₁)
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.sub (continuous_subtype_val.dist continuous_const))
  let f : CompleteBernsteinSpace X → ℝ := fun z ↦
    match z with
    | Sum.inl _ => 0
    | Sum.inr (e', s) => if e' = e then g s else 0
  have hf_cont : Continuous f := by
    rw [continuous_def]
    intro U hU
    by_cases h0U : (0 : ℝ) ∈ U
    · refine ⟨?_, fun e' ↦ ?_, fun z _ w hzw ↦ ?_, fun z _ ↦ ?_⟩
      · have hpre : vertex ⁻¹' (f ⁻¹' U) = univ := by
          ext u; exact iff_of_true h0U trivial
        rw [hpre]
        exact isOpen_univ
      · by_cases he' : e' = e
        · subst he'
          have hpre : edgePt e ⁻¹' (f ⁻¹' U) = g ⁻¹' U := by
            ext s
            change f (edgePt e s) ∈ U ↔ g s ∈ U
            simp [f, edgePt]
          rw [hpre]
          exact hU.preimage hg_cont
        · have hpre : edgePt e' ⁻¹' (f ⁻¹' U) = univ := by
            ext s
            change f (edgePt e' s) ∈ U ↔ True
            simp [f, edgePt, he', h0U]
          rw [hpre]
          exact isOpen_univ
      · refine ⟨⟨1 / 3, by norm_num, fun s hs ↦ ?_⟩, ⟨1 / 3, by norm_num, fun s hs ↦ ?_⟩⟩
        · change f (edgePt ⟨(z, w), hzw⟩ s) ∈ U
          dsimp only [f, edgePt]
          split_ifs with heq
          · have hdist_p0 : 2 ≤ dist p₀ q₁ := by
              have h := hdist_fst p₀ q₁
              rw [p₀_fst, q₁_fst] at h
              norm_num at h
              exact h
            have htri : dist p₀ q₁ ≤ dist p₀ s.val + dist s.val q₁ := dist_triangle p₀ s.val q₁
            rw [dist_comm p₀ s.val] at htri
            have hge : 1 / 3 ≤ dist s.val q₁ := by linarith
            have hg0 : g s = 0 := max_eq_left (by linarith)
            rwa [hg0]
          · exact h0U
        · change f (edgePt ⟨(w, z), hzw.symm⟩ s) ∈ U
          dsimp only [f, edgePt]
          split_ifs with heq
          · have hdist_p1 : 1 ≤ dist p₁ q₁ := by
              have h := hdist_fst p₁ q₁
              rw [p₁_fst, q₁_fst] at h
              norm_num at h
              exact h
            have htri : dist p₁ q₁ ≤ dist p₁ s.val + dist s.val q₁ := dist_triangle p₁ s.val q₁
            rw [dist_comm p₁ s.val] at htri
            have hge : 1 / 3 ≤ dist s.val q₁ := by linarith
            have hg0 : g s = 0 := max_eq_left (by linarith)
            rwa [hg0]
          · exact h0U
      · by_cases hzx : z = x
        · refine ⟨{y}ᶜ, isClosed_singleton.isOpen_compl, ?_, fun _ _ ↦ h0U,
            fun u _ v hv huv s ↦ ?_⟩
          · rw [hzx]; exact hxy
          · change f (edgePt ⟨(u, v), huv⟩ s) ∈ U
            have hne : (⟨(u, v), huv⟩ : Edge X) ≠ e := fun heq ↦
              hv (congrArg (fun p : Edge X ↦ p.val.2) heq)
            simp [f, edgePt, hne, h0U]
        · refine ⟨{x}ᶜ, isClosed_singleton.isOpen_compl, hzx, fun _ _ ↦ h0U,
            fun u hu v _ huv s ↦ ?_⟩
          change f (edgePt ⟨(u, v), huv⟩ s) ∈ U
          have hne : (⟨(u, v), huv⟩ : Edge X) ≠ e := fun heq ↦
            hu (congrArg (fun p : Edge X ↦ p.val.1) heq)
          simp [f, edgePt, hne, h0U]
    · refine isOpen_of_disjoint_range_vertex (fun u hu ↦ h0U hu) fun e' ↦ ?_
      by_cases he' : e' = e
      · subst he'
        have hpre : edgePt e ⁻¹' (f ⁻¹' U) = g ⁻¹' U := by
          ext s
          change f (edgePt e s) ∈ U ↔ g s ∈ U
          simp [f, edgePt]
        rw [hpre]
        exact hU.preimage hg_cont
      · have hpre : edgePt e' ⁻¹' (f ⁻¹' U) = ∅ := by
          ext s
          change f (edgePt e' s) ∈ U ↔ False
          simp [f, edgePt, he', h0U]
        rw [hpre]
        exact isOpen_empty
  have heq := hSC.apply_eq_apply ⟨f, hf_cont⟩ (vertex x) (edgePt e q₁')
  change (0 : ℝ) = if e = e then max 0 (1 / 3 - dist q₁ q₁) else 0 at heq
  simp only [↓reduceIte, dist_self, sub_zero] at heq
  have hmax : max (0 : ℝ) (1 / 3) = 1 / 3 := max_eq_right (by norm_num)
  rw [hmax] at heq
  norm_num at heq

/-! ### Urysohn, regular, functionally Hausdorff, and completely regular transfers -/

/-- Closed collar neighbourhood of a closed vertex set `K ⊆ X` with radii `ε u v`. -/
def closedHalfEdgeNbhd (K : Set X) (ε : X → X → ℝ) : Set (CompleteBernsteinSpace X) :=
  { z | match z with
    | Sum.inl x => x ∈ K
    | Sum.inr (e, s) =>
      (e.val.1 ∈ K ∧ e.val.2 ∈ K) ∨
      (e.val.1 ∈ K ∧ dist s.val p₀ ≤ ε e.val.1 e.val.2) ∨
      (e.val.2 ∈ K ∧ dist s.val p₁ ≤ ε e.val.2 e.val.1) }

theorem isClosed_closedHalfEdgeNbhd {K : Set X} (hK : IsClosed K) {ε : X → X → ℝ}
    (hε : ∀ u ∈ K, ∀ v, u ≠ v → ε u v ≤ d₀ / 2) :
    IsClosed (closedHalfEdgeNbhd K ε) := by
  rw [← isOpen_compl_iff]
  refine ⟨?_, fun e ↦ ?_, fun x hx y hxy ↦ ?_, fun x hx ↦ ?_⟩
  · have hpre : vertex ⁻¹' (closedHalfEdgeNbhd K ε)ᶜ = Kᶜ := rfl
    rw [hpre]
    exact hK.isOpen_compl
  · rw [preimage_compl, ← isClosed_compl_iff, compl_compl]
    have hset : edgePt e ⁻¹' closedHalfEdgeNbhd K ε =
        { s : OpenB | e.val.1 ∈ K ∧ e.val.2 ∈ K } ∪
        ({ s : OpenB | e.val.1 ∈ K } ∩ { s : OpenB | dist s.val p₀ ≤ ε e.val.1 e.val.2 }) ∪
        ({ s : OpenB | e.val.2 ∈ K } ∩ { s : OpenB | dist s.val p₁ ≤ ε e.val.2 e.val.1 }) := by
      ext s
      change ((e.val.1 ∈ K ∧ e.val.2 ∈ K) ∨
        (e.val.1 ∈ K ∧ dist s.val p₀ ≤ ε e.val.1 e.val.2) ∨
        (e.val.2 ∈ K ∧ dist s.val p₁ ≤ ε e.val.2 e.val.1)) ↔
        (((e.val.1 ∈ K ∧ e.val.2 ∈ K) ∨
          (e.val.1 ∈ K ∧ dist s.val p₀ ≤ ε e.val.1 e.val.2)) ∨
          (e.val.2 ∈ K ∧ dist s.val p₁ ≤ ε e.val.2 e.val.1))
      exact or_assoc.symm
    rw [hset]
    exact (isClosed_const.union
      (isClosed_const.inter
        (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const))).union
      (isClosed_const.inter
        (isClosed_le (continuous_subtype_val.dist continuous_const) continuous_const))
  · have hxK : x ∉ K := hx
    refine ⟨⟨d₀ / 2, half_pos d₀_pos, fun s hs hmem ↦ ?_⟩,
      ⟨d₀ / 2, half_pos d₀_pos, fun s hs hmem ↦ ?_⟩⟩
    · rcases hmem with ⟨hx', _⟩ | ⟨hx', _⟩ | ⟨hyK, hle⟩
      · exact hxK hx'
      · exact hxK hx'
      · have hbd := hε y hyK x hxy.symm
        have htri : d₀ ≤ dist s.val p₀ + dist s.val p₁ := by
          simpa [d₀, dist_comm] using dist_triangle p₀ s.val p₁
        linarith
    · rcases hmem with ⟨_, hx'⟩ | ⟨hyK, hle⟩ | ⟨hx', _⟩
      · exact hxK hx'
      · have hbd := hε y hyK x hxy.symm
        have htri : d₀ ≤ dist s.val p₀ + dist s.val p₁ := by
          simpa [d₀, dist_comm] using dist_triangle p₀ s.val p₁
        linarith
      · exact hxK hx'
  · refine ⟨Kᶜ, hK.isOpen_compl, hx, subset_rfl, fun u hu v hv _ _ hmem ↦ ?_⟩
    rcases hmem with ⟨huK, _⟩ | ⟨huK, _⟩ | ⟨hvK, _⟩
    · exact hu huK
    · exact hu huK
    · exact hv hvK

/-- A closed subset of `OpenB` staying bounded away from `p₀` and `p₁` embeds as a closed subset
of `CompleteBernsteinSpace X` whenever `X` is T₁. -/
theorem isClosed_edgePt_image_of_away [T1Space X] (e : Edge X) {C : Set OpenB} (hC : IsClosed C)
    {a : ℝ} (ha : 0 < a) (haway : ∀ s ∈ C, a ≤ dist s.val p₀ ∧ a ≤ dist s.val p₁) :
    IsClosed (edgePt e '' C) := by
  rw [← isOpen_compl_iff]
  refine ⟨?_, fun e' ↦ ?_, fun x _ y _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hpre : vertex ⁻¹' (edgePt e '' C)ᶜ = univ := by
      ext u
      simp only [mem_preimage, mem_compl_iff, mem_image, mem_univ, iff_true]
      rintro ⟨s, _, hs⟩
      exact vertex_ne_edgePt u e s hs.symm
    rw [hpre]
    exact isOpen_univ
  · by_cases he : e' = e
    · subst he
      have hpre : edgePt e' ⁻¹' (edgePt e' '' C)ᶜ = Cᶜ := by
        ext s
        simp [(edgePt_injective e').mem_set_image]
      rw [hpre]
      exact hC.isOpen_compl
    · have hpre : edgePt e' ⁻¹' (edgePt e '' C)ᶜ = univ := by
        ext s
        simp only [mem_preimage, mem_compl_iff, mem_image, mem_univ, iff_true]
        rintro ⟨t, _, ht⟩
        exact he (edgePt_eq_iff.1 ht).1.symm
      rw [hpre]
      exact isOpen_univ
  · refine ⟨⟨a, ha, fun s hs hmem ↦ ?_⟩, ⟨a, ha, fun s hs hmem ↦ ?_⟩⟩
    · rcases hmem with ⟨t, htC, ht⟩
      obtain ⟨_, rfl⟩ := edgePt_eq_iff.1 ht
      linarith [(haway t htC).1]
    · rcases hmem with ⟨t, htC, ht⟩
      obtain ⟨_, rfl⟩ := edgePt_eq_iff.1 ht
      linarith [(haway t htC).2]
  · by_cases hx1 : x = e.val.1
    · refine ⟨{e.val.2}ᶜ, isClosed_singleton.isOpen_compl, ?_, fun u _ hmem ↦ ?_,
        fun u _ v hv huv s hmem ↦ ?_⟩
      · rw [hx1]; exact e.property
      · rcases hmem with ⟨t, _, ht⟩
        exact vertex_ne_edgePt u e t ht.symm
      · rcases hmem with ⟨t, _, ht⟩
        obtain ⟨he', _⟩ := edgePt_eq_iff.1 ht
        exact hv (congrArg (fun p : Edge X ↦ p.val.2) he'.symm)
    · refine ⟨{e.val.1}ᶜ, isClosed_singleton.isOpen_compl, hx1, fun u _ hmem ↦ ?_,
        fun u hu v _ huv s hmem ↦ ?_⟩
      · rcases hmem with ⟨t, _, ht⟩
        exact vertex_ne_edgePt u e t ht.symm
      · rcases hmem with ⟨t, _, ht⟩
        obtain ⟨he', _⟩ := edgePt_eq_iff.1 ht
        exact hu (congrArg (fun p : Edge X ↦ p.val.1) he'.symm)

private theorem t25Separation_vertex_edgePt [T25Space X] (x : X) (e : Edge X) (s : OpenB) :
    ∃ U ∈ 𝓝 (vertex x), ∃ V ∈ 𝓝 (edgePt e s), Disjoint (closure U) (closure V) := by
  have hx1 : ∃ U₁ : Set X, IsOpen U₁ ∧ x ∈ U₁ ∧ (e.val.1 ∈ closure U₁ → e.val.1 = x) := by
    by_cases h : e.val.1 = x
    · exact ⟨univ, isOpen_univ, trivial, fun _ ↦ h⟩
    · obtain ⟨S₁, hS₁, T₁, hT₁, hdisj⟩ := exists_nhds_disjoint_closure (Ne.symm h)
      obtain ⟨U₁, hU₁S, hU₁, hxU₁⟩ := mem_nhds_iff.1 hS₁
      exact ⟨U₁, hU₁, hxU₁, fun heU₁ ↦
        (disjoint_left.1 hdisj (closure_mono hU₁S heU₁)
          (subset_closure (mem_of_mem_nhds hT₁))).elim⟩
  have hx2 : ∃ U₂ : Set X, IsOpen U₂ ∧ x ∈ U₂ ∧ (e.val.2 ∈ closure U₂ → e.val.2 = x) := by
    by_cases h : e.val.2 = x
    · exact ⟨univ, isOpen_univ, trivial, fun _ ↦ h⟩
    · obtain ⟨S₂, hS₂, T₂, hT₂, hdisj⟩ := exists_nhds_disjoint_closure (Ne.symm h)
      obtain ⟨U₂, hU₂S, hU₂, hxU₂⟩ := mem_nhds_iff.1 hS₂
      exact ⟨U₂, hU₂, hxU₂, fun heU₂ ↦
        (disjoint_left.1 hdisj (closure_mono hU₂S heU₂)
          (subset_closure (mem_of_mem_nhds hT₂))).elim⟩
  obtain ⟨U₁, hU₁, hxU₁, h1⟩ := hx1
  obtain ⟨U₂, hU₂, hxU₂, h2⟩ := hx2
  let U : Set X := U₁ ∩ U₂
  have hU : IsOpen U := hU₁.inter hU₂
  have hxU : x ∈ U := ⟨hxU₁, hxU₂⟩
  have hnotBoth : ¬(e.val.1 ∈ closure U ∧ e.val.2 ∈ closure U) := by
    rintro ⟨he1, he2⟩
    exact e.property
      ((h1 (closure_mono inter_subset_left he1)).trans
        (h2 (closure_mono inter_subset_right he2)).symm)
  let r : ℝ := min (min (dist s.val p₀) (dist s.val p₁)) d₀ / 4
  have hs0 : 0 < dist s.val p₀ := dist_pos.2 s.property.1
  have hs1 : 0 < dist s.val p₁ := dist_pos.2 s.property.2
  have hr_pos : 0 < r := by
    have hm : 0 < min (min (dist s.val p₀) (dist s.val p₁)) d₀ := lt_min (lt_min hs0 hs1) d₀_pos
    change 0 < min (min (dist s.val p₀) (dist s.val p₁)) d₀ / 4
    linarith
  have hr_le : r ≤ d₀ / 2 := by
    have hm : min (min (dist s.val p₀) (dist s.val p₁)) d₀ ≤ d₀ := min_le_right _ _
    change min (min (dist s.val p₀) (dist s.val p₁)) d₀ / 4 ≤ d₀ / 2
    linarith [d₀_pos]
  have h2r_lt0 : 2 * r < dist s.val p₀ := by
    have hm : min (min (dist s.val p₀) (dist s.val p₁)) d₀ ≤ dist s.val p₀ :=
      (min_le_left _ _).trans (min_le_left _ _)
    change 2 * (min (min (dist s.val p₀) (dist s.val p₁)) d₀ / 4) < dist s.val p₀
    linarith
  have h2r_lt1 : 2 * r < dist s.val p₁ := by
    have hm : min (min (dist s.val p₀) (dist s.val p₁)) d₀ ≤ dist s.val p₁ :=
      (min_le_left _ _).trans (min_le_right _ _)
    change 2 * (min (min (dist s.val p₀) (dist s.val p₁)) d₀ / 4) < dist s.val p₁
    linarith
  let P : Set OpenB := { t : OpenB | 2 * r < dist t.val p₀ ∧ 2 * r < dist t.val p₁ }
  let C : Set OpenB := { t : OpenB | 2 * r ≤ dist t.val p₀ ∧ 2 * r ≤ dist t.val p₁ }
  have hP_open : IsOpen P :=
    (isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const)).inter
      (isOpen_lt continuous_const (continuous_subtype_val.dist continuous_const))
  have hC_closed : IsClosed C :=
    (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const))
  have hcl_U : closure (openLiftWith U r) ⊆ closedHalfEdgeNbhd (closure U) (fun _ _ ↦ r) := by
    refine closure_minimal ?_ (isClosed_closedHalfEdgeNbhd isClosed_closure fun _ _ _ _ ↦ hr_le)
    intro z hz
    rcases z with u | ⟨e', t⟩
    · exact subset_closure hz
    · rcases hz with ⟨_, _, hu, hv⟩ | ⟨hu, hlt⟩ | ⟨hv, hlt⟩
      · exact Or.inl ⟨subset_closure hu, subset_closure hv⟩
      · exact Or.inr (Or.inl ⟨subset_closure hu, hlt.le⟩)
      · exact Or.inr (Or.inr ⟨subset_closure hv, hlt.le⟩)
  have hcl_V : closure (edgePt e '' P) ⊆ edgePt e '' C := by
    refine closure_minimal (image_mono fun t ht ↦ ⟨ht.1.le, ht.2.le⟩) ?_
    exact isClosed_edgePt_image_of_away e hC_closed (by linarith) fun _ ht ↦ ht
  refine ⟨openLiftWith U r, (isOpen_openLiftWith hU hr_pos).mem_nhds hxU,
    edgePt e '' P, ((isOpenEmbedding_edgePt e).isOpenMap P hP_open).mem_nhds
      ⟨s, ⟨h2r_lt0, h2r_lt1⟩, rfl⟩, ?_⟩
  refine Disjoint.mono hcl_U hcl_V ?_
  rw [disjoint_left]
  rintro _ hzU ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rcases hzU with ⟨he1, he2⟩ | ⟨_, hle⟩ | ⟨_, hle⟩
  · exact hnotBoth ⟨he1, he2⟩
  · linarith
  · linarith

/-- `CompleteBernsteinSpace X` is Urysohn (T₂½) whenever `X` is Urysohn. -/
instance t25Space [T25Space X] : T25Space (CompleteBernsteinSpace X) := by
  refine t25Space_of_exists_nhds_disjoint_closure fun z₁ z₂ hne ↦ ?_
  rcases z₁ with x₁ | ⟨e₁, s₁⟩ <;> rcases z₂ with x₂ | ⟨e₂, s₂⟩
  · have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg vertex h)
    obtain ⟨S, hS, T, hT, hST⟩ := exists_nhds_disjoint_closure hx
    obtain ⟨U, hUS, hU, hx₁⟩ := mem_nhds_iff.1 hS
    obtain ⟨V, hVT, hV, hx₂⟩ := mem_nhds_iff.1 hT
    have hUV : Disjoint (closure U) (closure V) :=
      hST.mono (closure_mono hUS) (closure_mono hVT)
    let r : ℝ := d₀ / 4
    have hr_pos : 0 < r := by change 0 < d₀ / 4; linarith [d₀_pos]
    have hr_le : r ≤ d₀ / 2 := by change d₀ / 4 ≤ d₀ / 2; linarith [d₀_pos]
    have hcl_U : closure (openLiftWith U r) ⊆ closedHalfEdgeNbhd (closure U) (fun _ _ ↦ r) := by
      refine closure_minimal ?_ (isClosed_closedHalfEdgeNbhd isClosed_closure fun _ _ _ _ ↦ hr_le)
      intro z hz
      rcases z with u | ⟨e, s⟩
      · exact subset_closure hz
      · rcases hz with ⟨_, _, hu, hv⟩ | ⟨hu, hlt⟩ | ⟨hv, hlt⟩
        · exact Or.inl ⟨subset_closure hu, subset_closure hv⟩
        · exact Or.inr (Or.inl ⟨subset_closure hu, hlt.le⟩)
        · exact Or.inr (Or.inr ⟨subset_closure hv, hlt.le⟩)
    have hcl_V : closure (openLiftWith V r) ⊆ closedHalfEdgeNbhd (closure V) (fun _ _ ↦ r) := by
      refine closure_minimal ?_ (isClosed_closedHalfEdgeNbhd isClosed_closure fun _ _ _ _ ↦ hr_le)
      intro z hz
      rcases z with u | ⟨e, s⟩
      · exact subset_closure hz
      · rcases hz with ⟨_, _, hu, hv⟩ | ⟨hu, hlt⟩ | ⟨hv, hlt⟩
        · exact Or.inl ⟨subset_closure hu, subset_closure hv⟩
        · exact Or.inr (Or.inl ⟨subset_closure hu, hlt.le⟩)
        · exact Or.inr (Or.inr ⟨subset_closure hv, hlt.le⟩)
    refine ⟨openLiftWith U r, (isOpen_openLiftWith hU hr_pos).mem_nhds hx₁,
      openLiftWith V r, (isOpen_openLiftWith hV hr_pos).mem_nhds hx₂, ?_⟩
    refine Disjoint.mono hcl_U hcl_V ?_
    rw [disjoint_left]
    intro z hzU hzV
    rcases z with u | ⟨e, s⟩
    · exact disjoint_left.1 hUV hzU hzV
    · rcases hzU with ⟨huU, hvU⟩ | ⟨huU, hsU⟩ | ⟨hvU, hsU⟩
      · rcases hzV with ⟨huV, _⟩ | ⟨huV, _⟩ | ⟨hvV, _⟩
        · exact disjoint_left.1 hUV huU huV
        · exact disjoint_left.1 hUV huU huV
        · exact disjoint_left.1 hUV hvU hvV
      · rcases hzV with ⟨huV, _⟩ | ⟨huV, _⟩ | ⟨_, hsV⟩
        · exact disjoint_left.1 hUV huU huV
        · exact disjoint_left.1 hUV huU huV
        · have htri : d₀ ≤ dist s.val p₀ + dist s.val p₁ := by
            simpa [d₀, dist_comm] using dist_triangle p₀ s.val p₁
          change dist s.val p₀ ≤ d₀ / 4 at hsU
          change dist s.val p₁ ≤ d₀ / 4 at hsV
          linarith [d₀_pos]
      · rcases hzV with ⟨_, hvV⟩ | ⟨_, hsV⟩ | ⟨hvV, _⟩
        · exact disjoint_left.1 hUV hvU hvV
        · have htri : d₀ ≤ dist s.val p₀ + dist s.val p₁ := by
            simpa [d₀, dist_comm] using dist_triangle p₀ s.val p₁
          change dist s.val p₁ ≤ d₀ / 4 at hsU
          change dist s.val p₀ ≤ d₀ / 4 at hsV
          linarith [d₀_pos]
        · exact disjoint_left.1 hUV hvU hvV
  · exact t25Separation_vertex_edgePt x₁ e₂ s₂
  · obtain ⟨U, hU, V, hV, hUV⟩ := t25Separation_vertex_edgePt x₂ e₁ s₁
    exact ⟨V, hV, U, hU, hUV.symm⟩
  · let r₁ : ℝ := min (dist s₁.val p₀) (dist s₁.val p₁) / 2
    let r₂ : ℝ := min (dist s₂.val p₀) (dist s₂.val p₁) / 2
    have hr₁_pos : 0 < r₁ := half_pos (lt_min (dist_pos.2 s₁.property.1) (dist_pos.2 s₁.property.2))
    have hr₂_pos : 0 < r₂ := half_pos (lt_min (dist_pos.2 s₂.property.1) (dist_pos.2 s₂.property.2))
    by_cases he : e₁ = e₂
    · subst he
      have hs : s₁ ≠ s₂ := fun h ↦ hne (congrArg (edgePt e₁) h)
      let r : ℝ := min (min r₁ r₂) (dist s₁ s₂ / 3)
      have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr₂_pos) (by linarith [dist_pos.2 hs])
      have haway₁ : ∀ t ∈ Metric.closedBall s₁ r, r₁ ≤ dist t.val p₀ ∧ r₁ ≤ dist t.val p₁ := by
        intro t ht
        have htr : dist t.val s₁.val ≤ r := ht
        have hr_le₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
        have h1 : 2 * r₁ ≤ dist s₁.val p₀ := by
          have : min (dist s₁.val p₀) (dist s₁.val p₁) ≤ dist s₁.val p₀ := min_le_left _ _
          change 2 * (min (dist s₁.val p₀) (dist s₁.val p₁) / 2) ≤ dist s₁.val p₀
          linarith
        have h2 : 2 * r₁ ≤ dist s₁.val p₁ := by
          have : min (dist s₁.val p₀) (dist s₁.val p₁) ≤ dist s₁.val p₁ := min_le_right _ _
          change 2 * (min (dist s₁.val p₀) (dist s₁.val p₁) / 2) ≤ dist s₁.val p₁
          linarith
        have ht0 : dist s₁.val p₀ ≤ dist s₁.val t.val + dist t.val p₀ := dist_triangle _ _ _
        have ht1 : dist s₁.val p₁ ≤ dist s₁.val t.val + dist t.val p₁ := dist_triangle _ _ _
        rw [dist_comm s₁.val t.val] at ht0 ht1
        constructor <;> linarith
      have haway₂ : ∀ t ∈ Metric.closedBall s₂ r, r₂ ≤ dist t.val p₀ ∧ r₂ ≤ dist t.val p₁ := by
        intro t ht
        have htr : dist t.val s₂.val ≤ r := ht
        have hr_le₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
        have h1 : 2 * r₂ ≤ dist s₂.val p₀ := by
          have : min (dist s₂.val p₀) (dist s₂.val p₁) ≤ dist s₂.val p₀ := min_le_left _ _
          change 2 * (min (dist s₂.val p₀) (dist s₂.val p₁) / 2) ≤ dist s₂.val p₀
          linarith
        have h2 : 2 * r₂ ≤ dist s₂.val p₁ := by
          have : min (dist s₂.val p₀) (dist s₂.val p₁) ≤ dist s₂.val p₁ := min_le_right _ _
          change 2 * (min (dist s₂.val p₀) (dist s₂.val p₁) / 2) ≤ dist s₂.val p₁
          linarith
        have ht0 : dist s₂.val p₀ ≤ dist s₂.val t.val + dist t.val p₀ := dist_triangle _ _ _
        have ht1 : dist s₂.val p₁ ≤ dist s₂.val t.val + dist t.val p₁ := dist_triangle _ _ _
        rw [dist_comm s₂.val t.val] at ht0 ht1
        constructor <;> linarith
      have hcl₁ : closure (edgePt e₁ '' Metric.ball s₁ r) ⊆
          edgePt e₁ '' Metric.closedBall s₁ r :=
        closure_minimal (image_mono Metric.ball_subset_closedBall)
          (isClosed_edgePt_image_of_away e₁ Metric.isClosed_closedBall hr₁_pos haway₁)
      have hcl₂ : closure (edgePt e₁ '' Metric.ball s₂ r) ⊆
          edgePt e₁ '' Metric.closedBall s₂ r :=
        closure_minimal (image_mono Metric.ball_subset_closedBall)
          (isClosed_edgePt_image_of_away e₁ Metric.isClosed_closedBall hr₂_pos haway₂)
      refine ⟨edgePt e₁ '' Metric.ball s₁ r,
        ((isOpenEmbedding_edgePt e₁).isOpenMap _ Metric.isOpen_ball).mem_nhds
          ⟨s₁, Metric.mem_ball_self hr_pos, rfl⟩,
        edgePt e₁ '' Metric.ball s₂ r,
        ((isOpenEmbedding_edgePt e₁).isOpenMap _ Metric.isOpen_ball).mem_nhds
          ⟨s₂, Metric.mem_ball_self hr_pos, rfl⟩,
        Disjoint.mono hcl₁ hcl₂ ?_⟩
      rw [disjoint_left]
      rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      obtain ⟨_, rfl⟩ := edgePt_eq_iff.1 heq
      have h1 : dist t₂ s₁ ≤ r := ht₁
      have h2 : dist t₂ s₂ ≤ r := ht₂
      have h3 : r ≤ dist s₁ s₂ / 3 := min_le_right _ _
      have htri : dist s₁ s₂ ≤ dist s₁ t₂ + dist t₂ s₂ := dist_triangle _ _ _
      rw [dist_comm s₁ t₂] at htri
      linarith [dist_pos.2 hs]
    · have haway₁ : ∀ t ∈ Metric.closedBall s₁ r₁, r₁ ≤ dist t.val p₀ ∧ r₁ ≤ dist t.val p₁ := by
        intro t ht
        have htr : dist t.val s₁.val ≤ r₁ := ht
        have h1 : 2 * r₁ ≤ dist s₁.val p₀ := by
          have : min (dist s₁.val p₀) (dist s₁.val p₁) ≤ dist s₁.val p₀ := min_le_left _ _
          change 2 * (min (dist s₁.val p₀) (dist s₁.val p₁) / 2) ≤ dist s₁.val p₀
          linarith
        have h2 : 2 * r₁ ≤ dist s₁.val p₁ := by
          have : min (dist s₁.val p₀) (dist s₁.val p₁) ≤ dist s₁.val p₁ := min_le_right _ _
          change 2 * (min (dist s₁.val p₀) (dist s₁.val p₁) / 2) ≤ dist s₁.val p₁
          linarith
        have ht0 : dist s₁.val p₀ ≤ dist s₁.val t.val + dist t.val p₀ := dist_triangle _ _ _
        have ht1 : dist s₁.val p₁ ≤ dist s₁.val t.val + dist t.val p₁ := dist_triangle _ _ _
        rw [dist_comm s₁.val t.val] at ht0 ht1
        constructor <;> linarith
      have haway₂ : ∀ t ∈ Metric.closedBall s₂ r₂, r₂ ≤ dist t.val p₀ ∧ r₂ ≤ dist t.val p₁ := by
        intro t ht
        have htr : dist t.val s₂.val ≤ r₂ := ht
        have h1 : 2 * r₂ ≤ dist s₂.val p₀ := by
          have : min (dist s₂.val p₀) (dist s₂.val p₁) ≤ dist s₂.val p₀ := min_le_left _ _
          change 2 * (min (dist s₂.val p₀) (dist s₂.val p₁) / 2) ≤ dist s₂.val p₀
          linarith
        have h2 : 2 * r₂ ≤ dist s₂.val p₁ := by
          have : min (dist s₂.val p₀) (dist s₂.val p₁) ≤ dist s₂.val p₁ := min_le_right _ _
          change 2 * (min (dist s₂.val p₀) (dist s₂.val p₁) / 2) ≤ dist s₂.val p₁
          linarith
        have ht0 : dist s₂.val p₀ ≤ dist s₂.val t.val + dist t.val p₀ := dist_triangle _ _ _
        have ht1 : dist s₂.val p₁ ≤ dist s₂.val t.val + dist t.val p₁ := dist_triangle _ _ _
        rw [dist_comm s₂.val t.val] at ht0 ht1
        constructor <;> linarith
      have hcl₁ : closure (edgePt e₁ '' Metric.ball s₁ r₁) ⊆
          edgePt e₁ '' Metric.closedBall s₁ r₁ :=
        closure_minimal (image_mono Metric.ball_subset_closedBall)
          (isClosed_edgePt_image_of_away e₁ Metric.isClosed_closedBall hr₁_pos haway₁)
      have hcl₂ : closure (edgePt e₂ '' Metric.ball s₂ r₂) ⊆
          edgePt e₂ '' Metric.closedBall s₂ r₂ :=
        closure_minimal (image_mono Metric.ball_subset_closedBall)
          (isClosed_edgePt_image_of_away e₂ Metric.isClosed_closedBall hr₂_pos haway₂)
      refine ⟨edgePt e₁ '' Metric.ball s₁ r₁,
        ((isOpenEmbedding_edgePt e₁).isOpenMap _ Metric.isOpen_ball).mem_nhds
          ⟨s₁, Metric.mem_ball_self hr₁_pos, rfl⟩,
        edgePt e₂ '' Metric.ball s₂ r₂,
        ((isOpenEmbedding_edgePt e₂).isOpenMap _ Metric.isOpen_ball).mem_nhds
          ⟨s₂, Metric.mem_ball_self hr₂_pos, rfl⟩,
        Disjoint.mono hcl₁ hcl₂ ?_⟩
      rw [disjoint_left]
      rintro _ ⟨t₁, _, rfl⟩ ⟨t₂, _, heq⟩
      exact he (edgePt_eq_iff.1 heq).1.symm

/-- `CompleteBernsteinSpace X` is regular whenever `X` is regular and T₁.
(The T₁ assumption is necessary: inseparable vertices force every neighbourhood of a vertex to
contain the whole connecting edge, destroying regularity at interior edge points.) -/
instance regularSpace [RegularSpace X] [T1Space X] : RegularSpace (CompleteBernsteinSpace X) := by
  classical
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun z S hS ↦ ?_
  obtain ⟨W, hWS, hW, hzW⟩ := mem_nhds_iff.1 hS
  rcases z with x | ⟨e, s⟩
  · obtain ⟨U₀, hU₀, hxU₀, hU₀W, hU₀edge⟩ := hW.2.2.2 x hzW
    obtain ⟨K, hK_nhds, hK_closed, hKU₀⟩ := exists_mem_nhds_isClosed_subset (hU₀.mem_nhds hxU₀)
    obtain ⟨U, hUK, hU_open, hxU⟩ := mem_nhds_iff.1 hK_nhds
    have hKW : ∀ u ∈ K, vertex u ∈ W := fun u hu ↦ hU₀W (hKU₀ hu)
    obtain ⟨ε, hε_bd, hε_out, hε_in⟩ :=
      exists_collar_avoiding_closed hW.isClosed_compl (fun u hu hnot ↦ hnot (hKW u hu))
    let V : Set (CompleteBernsteinSpace X) := halfEdgeNbhd U (fun _ ↦ U) ε
    let C : Set (CompleteBernsteinSpace X) := closedHalfEdgeNbhd K ε
    have hV_open : IsOpen V :=
      isOpen_halfEdgeNbhd hU_open (fun _ _ ↦ hU_open) (fun _ hu ↦ hu) (fun _ _ ↦ subset_rfl)
        (fun u hu v huv ↦ (hε_bd u (hUK hu) v huv).1)
    have hC_closed : IsClosed C :=
      isClosed_closedHalfEdgeNbhd hK_closed fun u hu v huv ↦
        (hε_bd u hu v huv).2.trans (by linarith [d₀_pos])
    have hVC : V ⊆ C := by
      intro w hw
      rcases w with u | ⟨e', t⟩
      · exact hUK hw
      · rcases hw with ⟨_, _, huU, hvU⟩ | ⟨huU, hlt⟩ | ⟨hvU, hlt⟩
        · exact Or.inl ⟨hUK huU, hUK hvU⟩
        · exact Or.inr (Or.inl ⟨hUK huU, hlt.le⟩)
        · exact Or.inr (Or.inr ⟨hUK hvU, hlt.le⟩)
    have hCW : C ⊆ W := by
      intro w hw
      rcases w with u | ⟨e', t⟩
      · exact hKW u hw
      · rcases hw with ⟨huK, hvK⟩ | ⟨huK, hle⟩ | ⟨hvK, hle⟩
        · exact hU₀edge e'.val.1 (hKU₀ huK) e'.val.2 (hKU₀ hvK) e'.property t
        · exact of_not_not (hε_out e'.val.1 huK e'.val.2 e'.property t hle)
        · exact of_not_not (hε_in e'.val.2 hvK e'.val.1 e'.property.symm t hle)
    exact ⟨C, Filter.mem_of_superset (hV_open.mem_nhds hxU) hVC, hC_closed, hCW.trans hWS⟩
  · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 (hW.2.1 e) s hzW
    let r₀ : ℝ := min (dist s.val p₀) (dist s.val p₁) / 2
    have hr₀_pos : 0 < r₀ := half_pos (lt_min (dist_pos.2 s.property.1) (dist_pos.2 s.property.2))
    let r : ℝ := min (δ / 2) r₀
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) hr₀_pos
    have haway : ∀ t ∈ Metric.closedBall s r, r₀ ≤ dist t.val p₀ ∧ r₀ ≤ dist t.val p₁ := by
      intro t ht
      have htr : dist t.val s.val ≤ r := ht
      have hr_le : r ≤ r₀ := min_le_right _ _
      have h1 : 2 * r₀ ≤ dist s.val p₀ := by
        have : min (dist s.val p₀) (dist s.val p₁) ≤ dist s.val p₀ := min_le_left _ _
        change 2 * (min (dist s.val p₀) (dist s.val p₁) / 2) ≤ dist s.val p₀
        linarith
      have h2 : 2 * r₀ ≤ dist s.val p₁ := by
        have : min (dist s.val p₀) (dist s.val p₁) ≤ dist s.val p₁ := min_le_right _ _
        change 2 * (min (dist s.val p₀) (dist s.val p₁) / 2) ≤ dist s.val p₁
        linarith
      have ht0 : dist s.val p₀ ≤ dist s.val t.val + dist t.val p₀ := dist_triangle _ _ _
      have ht1 : dist s.val p₁ ≤ dist s.val t.val + dist t.val p₁ := dist_triangle _ _ _
      rw [dist_comm s.val t.val] at ht0 ht1
      constructor <;> linarith
    refine ⟨edgePt e '' Metric.closedBall s r,
      Filter.mem_of_superset
        (((isOpenEmbedding_edgePt e).isOpenMap _ Metric.isOpen_ball).mem_nhds
          ⟨s, Metric.mem_ball_self hr_pos, rfl⟩)
        (image_mono Metric.ball_subset_closedBall),
      isClosed_edgePt_image_of_away e Metric.isClosed_closedBall hr₀_pos haway, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hlt : dist t s < δ :=
      lt_of_le_of_lt ht (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos))
    exact hWS (hδ_sub hlt)

/-- Continuous interpolation weight on `Bernstein`, equal to `0` near `p₀` and `1` near `p₁`. -/
def edgeWeight (w : Bernstein) : ℝ :=
  min 1 (max 0 ((dist w p₀ - d₀ / 4) / (d₀ / 4)))

private theorem continuous_edgeWeight : Continuous edgeWeight :=
  continuous_const.min
    (continuous_const.max
      (((continuous_id.dist continuous_const).sub continuous_const).div_const _))

private theorem edgeWeight_mem_Icc (w : Bernstein) : 0 ≤ edgeWeight w ∧ edgeWeight w ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem edgeWeight_eq_zero {w : Bernstein} (hw : dist w p₀ ≤ d₀ / 4) :
    edgeWeight w = 0 := by
  have h1 : (dist w p₀ - d₀ / 4) / (d₀ / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [d₀_pos])
  rw [edgeWeight, max_eq_left h1, min_eq_right zero_le_one]

private theorem edgeWeight_eq_one {w : Bernstein} (hw : dist w p₁ ≤ d₀ / 4) :
    edgeWeight w = 1 := by
  have htri : d₀ ≤ dist w p₀ + dist w p₁ := by
    simpa [d₀, dist_comm] using dist_triangle p₀ w p₁
  have hdiv : 1 ≤ (dist w p₀ - d₀ / 4) / (d₀ / 4) := by
    rw [le_div_iff₀ (by linarith [d₀_pos])]
    linarith [d₀_pos]
  rw [edgeWeight, max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]

/-- Extension of a real-valued function on `X` to `CompleteBernsteinSpace X` by linear
interpolation along `edgeWeight` on each Bernstein edge. -/
def liftReal (g : X → ℝ) : CompleteBernsteinSpace X → ℝ := fun z ↦
  match z with
  | Sum.inl x => g x
  | Sum.inr (e, s) => (1 - edgeWeight s.val) * g e.val.1 + edgeWeight s.val * g e.val.2

omit [TopologicalSpace X] in
theorem liftReal_vertex (g : X → ℝ) (x : X) : liftReal g (vertex x) = g x := rfl

/-- Any continuous real-valued function on `X` extends continuously to
`CompleteBernsteinSpace X`. -/
theorem continuous_liftReal {g : X → ℝ} (hg : Continuous g) : Continuous (liftReal g) := by
  rw [continuous_def]
  intro W hW
  refine ⟨hW.preimage hg, fun e ↦ ?_, fun x hx y hxy ↦ ?_, fun x hx ↦ ?_⟩
  · have hcont : Continuous (fun s : OpenB ↦ liftReal g (edgePt e s)) :=
      ((continuous_const.sub (continuous_edgeWeight.comp continuous_subtype_val)).mul
        continuous_const).add
        ((continuous_edgeWeight.comp continuous_subtype_val).mul continuous_const)
    exact hW.preimage hcont
  · have hxW : g x ∈ W := hx
    refine ⟨⟨d₀ / 4, by linarith [d₀_pos], fun s hs ↦ ?_⟩,
      ⟨d₀ / 4, by linarith [d₀_pos], fun s hs ↦ ?_⟩⟩
    · change (1 - edgeWeight s.val) * g x + edgeWeight s.val * g y ∈ W
      rw [edgeWeight_eq_zero hs.le]
      simpa using hxW
    · change (1 - edgeWeight s.val) * g y + edgeWeight s.val * g x ∈ W
      rw [edgeWeight_eq_one hs.le]
      simpa using hxW
  · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hW (g x) hx
    let U : Set X := g ⁻¹' Metric.ball (g x) δ
    refine ⟨U, Metric.isOpen_ball.preimage hg, Metric.mem_ball_self hδ_pos,
      fun u hu ↦ hδ_sub hu, fun u hu v hv _ s ↦ ?_⟩
    change (1 - edgeWeight s.val) * g u + edgeWeight s.val * g v ∈ W
    have hw := edgeWeight_mem_Icc s.val
    have hconv := (convex_ball (g x) δ) hu hv (sub_nonneg.2 hw.2) hw.1 (by ring)
    exact hδ_sub (by simpa [smul_eq_mul] using hconv)

/-- A continuous bump function supported inside a ball of radius `r` around `s` on a single edge
`e` of `CompleteBernsteinSpace X`. -/
private def edgeBump (e : Edge X) (s : OpenB) (r : ℝ) : CompleteBernsteinSpace X → ℝ :=
  letI := Classical.decEq (Edge X)
  fun z ↦
    match z with
    | Sum.inl _ => 0
    | Sum.inr (e', t) => if e' = e then max 0 (r - dist t.val s.val) else 0

private theorem continuous_edgeBump [T1Space X] (e : Edge X) (s : OpenB) {r : ℝ}
    (hr0 : r < dist s.val p₀) (hr1 : r < dist s.val p₁) :
    Continuous (edgeBump e s r) := by
  classical
  let g : OpenB → ℝ := fun t ↦ max 0 (r - dist t.val s.val)
  have hg_cont : Continuous g :=
    continuous_const.max (continuous_const.sub (continuous_subtype_val.dist continuous_const))
  rw [continuous_def]
  intro U hU
  by_cases h0U : (0 : ℝ) ∈ U
  · refine ⟨?_, fun e' ↦ ?_, fun z _ w hzw ↦ ?_, fun z _ ↦ ?_⟩
    · have hpre : vertex ⁻¹' (edgeBump e s r ⁻¹' U) = univ := by
        ext u; exact iff_of_true h0U trivial
      rw [hpre]
      exact isOpen_univ
    · by_cases he' : e' = e
      · rw [he']
        have hpre : edgePt e ⁻¹' (edgeBump e s r ⁻¹' U) = g ⁻¹' U := by
          ext t
          change edgeBump e s r (edgePt e t) ∈ U ↔ g t ∈ U
          simp [edgeBump, edgePt, g]
        rw [hpre]
        exact hU.preimage hg_cont
      · have hpre : edgePt e' ⁻¹' (edgeBump e s r ⁻¹' U) = univ := by
          ext t
          change edgeBump e s r (edgePt e' t) ∈ U ↔ True
          simp [edgeBump, edgePt, he', h0U]
        rw [hpre]
        exact isOpen_univ
    · refine ⟨⟨dist s.val p₀ - r, by linarith, fun t ht ↦ ?_⟩,
        ⟨dist s.val p₁ - r, by linarith, fun t ht ↦ ?_⟩⟩
      · change edgeBump e s r (edgePt ⟨(z, w), hzw⟩ t) ∈ U
        dsimp only [edgeBump, edgePt]
        split_ifs
        · have htri : dist s.val p₀ ≤ dist s.val t.val + dist t.val p₀ := dist_triangle _ _ _
          rw [dist_comm s.val t.val] at htri
          have hg0 : max 0 (r - dist t.val s.val) = 0 := max_eq_left (by linarith)
          rwa [hg0]
        · exact h0U
      · change edgeBump e s r (edgePt ⟨(w, z), hzw.symm⟩ t) ∈ U
        dsimp only [edgeBump, edgePt]
        split_ifs
        · have htri : dist s.val p₁ ≤ dist s.val t.val + dist t.val p₁ := dist_triangle _ _ _
          rw [dist_comm s.val t.val] at htri
          have hg0 : max 0 (r - dist t.val s.val) = 0 := max_eq_left (by linarith)
          rwa [hg0]
        · exact h0U
    · by_cases hzx : z = e.val.1
      · refine ⟨{e.val.2}ᶜ, isClosed_singleton.isOpen_compl, ?_, fun _ _ ↦ h0U,
          fun u _ v hv huv t ↦ ?_⟩
        · rw [hzx]; exact e.property
        · change edgeBump e s r (edgePt ⟨(u, v), huv⟩ t) ∈ U
          have hne : (⟨(u, v), huv⟩ : Edge X) ≠ e := fun heq ↦
            hv (congrArg (fun p : Edge X ↦ p.val.2) heq)
          simp [edgeBump, edgePt, hne, h0U]
      · refine ⟨{e.val.1}ᶜ, isClosed_singleton.isOpen_compl, hzx, fun _ _ ↦ h0U,
          fun u hu v _ huv t ↦ ?_⟩
        change edgeBump e s r (edgePt ⟨(u, v), huv⟩ t) ∈ U
        have hne : (⟨(u, v), huv⟩ : Edge X) ≠ e := fun heq ↦
          hu (congrArg (fun p : Edge X ↦ p.val.1) heq)
        simp [edgeBump, edgePt, hne, h0U]
  · refine isOpen_of_disjoint_range_vertex (fun u hu ↦ h0U hu) fun e' ↦ ?_
    by_cases he' : e' = e
    · rw [he']
      have hpre : edgePt e ⁻¹' (edgeBump e s r ⁻¹' U) = g ⁻¹' U := by
        ext t
        change edgeBump e s r (edgePt e t) ∈ U ↔ g t ∈ U
        simp [edgeBump, edgePt, g]
      rw [hpre]
      exact hU.preimage hg_cont
    · have hpre : edgePt e' ⁻¹' (edgeBump e s r ⁻¹' U) = ∅ := by
        ext t
        change edgeBump e s r (edgePt e' t) ∈ U ↔ False
        simp [edgeBump, edgePt, he', h0U]
      rw [hpre]
      exact isOpen_empty

/-- `CompleteBernsteinSpace X` is functionally Hausdorff whenever `X` is functionally Hausdorff. -/
instance functionallyHausdorffSpace [FunctionallyHausdorffSpace X] :
    FunctionallyHausdorffSpace (CompleteBernsteinSpace X) := by
  rw [functionallyHausdorffSpace_iff_real]
  intro z₁ z₂ hne
  have sepEdge : ∀ (e : Edge X) (s : OpenB) (z : CompleteBernsteinSpace X),
      edgePt e s ≠ z → ∃ f : C(CompleteBernsteinSpace X, ℝ), f (edgePt e s) ≠ f z := by
    intro e s z hz
    let r₀ : ℝ := min (dist s.val p₀) (dist s.val p₁) / 2
    have hr₀_pos : 0 < r₀ := half_pos (lt_min (dist_pos.2 s.property.1) (dist_pos.2 s.property.2))
    have hr₀_0 : r₀ < dist s.val p₀ := by
      have : min (dist s.val p₀) (dist s.val p₁) ≤ dist s.val p₀ := min_le_left _ _
      change min (dist s.val p₀) (dist s.val p₁) / 2 < dist s.val p₀
      linarith [dist_pos.2 s.property.1]
    have hr₀_1 : r₀ < dist s.val p₁ := by
      have : min (dist s.val p₀) (dist s.val p₁) ≤ dist s.val p₁ := min_le_right _ _
      change min (dist s.val p₀) (dist s.val p₁) / 2 < dist s.val p₁
      linarith [dist_pos.2 s.property.2]
    rcases z with x | ⟨e', t⟩
    · refine ⟨⟨edgeBump e s r₀, continuous_edgeBump e s hr₀_0 hr₀_1⟩, ?_⟩
      change edgeBump e s r₀ (edgePt e s) ≠ 0
      simp only [edgeBump, edgePt, ↓reduceIte, dist_self, sub_zero, max_eq_right hr₀_pos.le]
      exact hr₀_pos.ne'
    · by_cases he : e' = e
      · subst he
        have hst : s ≠ t := fun h ↦ hz (congrArg (edgePt e') h)
        let r : ℝ := min r₀ (dist t.val s.val / 2)
        have hd_pos : 0 < dist t.val s.val := dist_pos.2 (fun h ↦ hst (Subtype.ext h.symm))
        have hr_pos : 0 < r := lt_min hr₀_pos (half_pos hd_pos)
        have hr_0 : r < dist s.val p₀ := lt_of_le_of_lt (min_le_left _ _) hr₀_0
        have hr_1 : r < dist s.val p₁ := lt_of_le_of_lt (min_le_left _ _) hr₀_1
        refine ⟨⟨edgeBump e' s r, continuous_edgeBump e' s hr_0 hr_1⟩, ?_⟩
        change edgeBump e' s r (edgePt e' s) ≠ edgeBump e' s r (edgePt e' t)
        have hval1 : edgeBump e' s r (edgePt e' s) = r := by
          simp [edgeBump, edgePt, hr_pos.le]
        have hval2 : edgeBump e' s r (edgePt e' t) = 0 := by
          have hle : r ≤ dist t.val s.val := (min_le_right _ _).trans (by linarith)
          simp [edgeBump, edgePt, sub_nonpos.2 hle]
        rw [hval1, hval2]
        exact hr_pos.ne'
      · refine ⟨⟨edgeBump e s r₀, continuous_edgeBump e s hr₀_0 hr₀_1⟩, ?_⟩
        change edgeBump e s r₀ (edgePt e s) ≠ edgeBump e s r₀ (edgePt e' t)
        have hval1 : edgeBump e s r₀ (edgePt e s) = r₀ := by
          simp [edgeBump, edgePt, hr₀_pos.le]
        have hval2 : edgeBump e s r₀ (edgePt e' t) = 0 := by
          simp [edgeBump, edgePt, he]
        rw [hval1, hval2]
        exact hr₀_pos.ne'
  rcases z₁ with x₁ | ⟨e₁, s₁⟩
  · rcases z₂ with x₂ | ⟨e₂, s₂⟩
    · have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg vertex h)
      obtain ⟨g, hg⟩ := functionallyHausdorffSpace_iff_real.1 ‹_› x₁ x₂ hx
      exact ⟨⟨liftReal g, continuous_liftReal g.continuous⟩, hg⟩
    · obtain ⟨f, hf⟩ := sepEdge e₂ s₂ (vertex x₁) hne.symm
      exact ⟨f, hf.symm⟩
  · exact sepEdge e₁ s₁ z₂ hne

private def collarRamp (t r : ℝ) : ℝ :=
  min 1 (max 0 ((t - r / 2) / (r / 2)))

private theorem continuous_collarRamp (r : ℝ) : Continuous (fun t : ℝ ↦ collarRamp t r) :=
  continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

private theorem collarRamp_Icc (t r : ℝ) : 0 ≤ collarRamp t r ∧ collarRamp t r ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem collarRamp_zero {t r : ℝ} (hr : 0 < r) (hle : t ≤ r / 2) :
    collarRamp t r = 0 := by
  have h1 : (t - r / 2) / (r / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hr).le
  rw [collarRamp, max_eq_left h1, min_eq_right zero_le_one]

private theorem collarRamp_one {t r : ℝ} (hr : 0 < r) (hle : r ≤ t) :
    collarRamp t r = 1 := by
  have h1 : 1 ≤ (t - r / 2) / (r / 2) := by
    rw [le_div_iff₀ (half_pos hr)]
    linarith
  rw [collarRamp, max_eq_right (zero_le_one.trans h1), min_eq_left h1]

private theorem completelyRegular_vertex [CompletelyRegularSpace X] (x : X)
    {F : Set (CompleteBernsteinSpace X)} (hF : IsClosed F) (hzF : vertex x ∉ F) :
    ∃ f : CompleteBernsteinSpace X → unitInterval, Continuous f ∧ f (vertex x) = 0 ∧
      EqOn f 1 F := by
  classical
  obtain ⟨U₀, hU₀, hxU₀, hU₀F, hU₀edge⟩ := hF.isOpen_compl.2.2.2 x hzF
  obtain ⟨g, hg_cont, hgx, hgU₀⟩ :=
    CompletelyRegularSpace.completely_regular x U₀ᶜ hU₀.isClosed_compl (fun h ↦ h hxU₀)
  let g₁ : X → ℝ := fun u ↦ min 1 (2 * (g u : ℝ))
  have hg₁_cont : Continuous g₁ :=
    continuous_const.min (continuous_const.mul (continuous_subtype_val.comp hg_cont))
  have hg₁_Icc : ∀ u, 0 ≤ g₁ u ∧ g₁ u ≤ 1 := fun u ↦
    ⟨le_min zero_le_one (by linarith [(g u).property.1]), min_le_left _ _⟩
  let K : Set X := { u : X | (g u : ℝ) ≤ 1 / 2 }
  have hKU₀ : K ⊆ U₀ := fun u hu ↦ by
    by_contra hnot
    have h1 : (g u : ℝ) = 1 := congrArg Subtype.val (hgU₀ hnot)
    change (g u : ℝ) ≤ 1 / 2 at hu
    linarith
  have hKF : ∀ u ∈ K, vertex u ∉ F := fun u hu ↦ hU₀F (hKU₀ hu)
  have hg₁_eq_one_of_notMem : ∀ u, u ∉ K → g₁ u = 1 := fun u hu ↦ by
    have hgt : 1 / 2 < (g u : ℝ) := lt_of_not_ge hu
    exact min_eq_left (by linarith)
  obtain ⟨ε, hε_bd, hε_out, hε_in⟩ := exists_collar_avoiding_closed hF hKF
  let fR : CompleteBernsteinSpace X → ℝ := fun z ↦
    match z with
    | Sum.inl u => g₁ u
    | Sum.inr (e', t) =>
      if e'.val.1 ∈ K ∧ e'.val.2 ∈ K then
        (1 - edgeWeight t.val) * g₁ e'.val.1 + edgeWeight t.val * g₁ e'.val.2
      else if e'.val.1 ∈ K then
        (1 - collarRamp (dist t.val p₀) (ε e'.val.1 e'.val.2)) * g₁ e'.val.1 +
          collarRamp (dist t.val p₀) (ε e'.val.1 e'.val.2)
      else if e'.val.2 ∈ K then
        (1 - collarRamp (dist t.val p₁) (ε e'.val.2 e'.val.1)) * g₁ e'.val.2 +
          collarRamp (dist t.val p₁) (ε e'.val.2 e'.val.1)
      else 1
  have hfR_Icc : ∀ z, 0 ≤ fR z ∧ fR z ≤ 1 := fun z ↦ by
    rcases z with u | ⟨e', t⟩
    · exact hg₁_Icc u
    · dsimp only [fR]
      split_ifs
      · have hw := edgeWeight_mem_Icc t.val
        have h1 := hg₁_Icc e'.val.1
        have h2 := hg₁_Icc e'.val.2
        constructor <;> nlinarith
      · have hr := collarRamp_Icc (dist t.val p₀) (ε e'.val.1 e'.val.2)
        have h1 := hg₁_Icc e'.val.1
        constructor <;> nlinarith
      · have hr := collarRamp_Icc (dist t.val p₁) (ε e'.val.2 e'.val.1)
        have h2 := hg₁_Icc e'.val.2
        constructor <;> nlinarith
      · exact ⟨zero_le_one, le_rfl⟩
  have hfR_cont : Continuous fR := by
    rw [continuous_def]
    intro W hW
    refine ⟨hW.preimage hg₁_cont, fun e' ↦ ?_, fun u hu w huw ↦ ?_, fun u hu ↦ ?_⟩
    · have hcont : Continuous (fun t : OpenB ↦ fR (edgePt e' t)) := by
        dsimp only [fR, edgePt]
        split_ifs
        · exact ((continuous_const.sub (continuous_edgeWeight.comp continuous_subtype_val)).mul
            continuous_const).add
            ((continuous_edgeWeight.comp continuous_subtype_val).mul continuous_const)
        · exact ((continuous_const.sub ((continuous_collarRamp _).comp
            (continuous_subtype_val.dist continuous_const))).mul continuous_const).add
            ((continuous_collarRamp _).comp (continuous_subtype_val.dist continuous_const))
        · exact ((continuous_const.sub ((continuous_collarRamp _).comp
            (continuous_subtype_val.dist continuous_const))).mul continuous_const).add
            ((continuous_collarRamp _).comp (continuous_subtype_val.dist continuous_const))
        · exact continuous_const
      exact hW.preimage hcont
    · have huW : g₁ u ∈ W := hu
      by_cases huK : u ∈ K
      · have hε_pos := (hε_bd u huK w huw).1
        refine ⟨⟨min (d₀ / 4) (ε u w / 2), lt_min (by linarith [d₀_pos]) (half_pos hε_pos),
          fun t ht ↦ ?_⟩,
          ⟨min (d₀ / 4) (ε u w / 2), lt_min (by linarith [d₀_pos]) (half_pos hε_pos),
            fun t ht ↦ ?_⟩⟩
        · change fR (edgePt ⟨(u, w), huw⟩ t) ∈ W
          dsimp only [fR, edgePt]
          by_cases hwK : w ∈ K
          · simp only [huK, hwK, and_self, ↓reduceIte]
            rw [edgeWeight_eq_zero (lt_of_lt_of_le ht (min_le_left _ _)).le]
            simpa using huW
          · simp only [huK, hwK, and_false, ↓reduceIte]
            rw [collarRamp_zero hε_pos (lt_of_lt_of_le ht (min_le_right _ _)).le]
            simpa using huW
        · change fR (edgePt ⟨(w, u), huw.symm⟩ t) ∈ W
          dsimp only [fR, edgePt]
          by_cases hwK : w ∈ K
          · simp only [hwK, huK, and_self, ↓reduceIte]
            rw [edgeWeight_eq_one (lt_of_lt_of_le ht (min_le_left _ _)).le]
            simpa using huW
          · simp only [hwK, huK, false_and, ↓reduceIte]
            rw [collarRamp_zero hε_pos (lt_of_lt_of_le ht (min_le_right _ _)).le]
            simpa using huW
      · have h1W : (1 : ℝ) ∈ W := hg₁_eq_one_of_notMem u huK ▸ huW
        refine ⟨⟨d₀ / 2, half_pos d₀_pos, fun t ht ↦ ?_⟩,
          ⟨d₀ / 2, half_pos d₀_pos, fun t ht ↦ ?_⟩⟩
        · change fR (edgePt ⟨(u, w), huw⟩ t) ∈ W
          dsimp only [fR, edgePt]
          by_cases hwK : w ∈ K
          · simp only [huK, hwK, false_and, ↓reduceIte]
            have htri : d₀ ≤ dist t.val p₀ + dist t.val p₁ := by
              simpa [d₀, dist_comm] using dist_triangle p₀ t.val p₁
            have hbd := hε_bd w hwK u huw.symm
            rw [collarRamp_one hbd.1 (by linarith [d₀_pos])]
            simpa using h1W
          · simp only [huK, hwK, false_and, ↓reduceIte]
            exact h1W
        · change fR (edgePt ⟨(w, u), huw.symm⟩ t) ∈ W
          dsimp only [fR, edgePt]
          by_cases hwK : w ∈ K
          · simp only [hwK, huK, and_false, ↓reduceIte]
            have htri : d₀ ≤ dist t.val p₀ + dist t.val p₁ := by
              simpa [d₀, dist_comm] using dist_triangle p₀ t.val p₁
            have hbd := hε_bd w hwK u huw.symm
            rw [collarRamp_one hbd.1 (by linarith [d₀_pos])]
            simpa using h1W
          · simp only [hwK, huK, false_and, ↓reduceIte]
            exact h1W
    · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hW (g₁ u) hu
      by_cases hu1 : g₁ u = 1
      · refine ⟨g₁ ⁻¹' Metric.ball (g₁ u) δ, Metric.isOpen_ball.preimage hg₁_cont,
          Metric.mem_ball_self hδ_pos, fun v hv ↦ hδ_sub hv, fun a ha b hb hab t ↦ ?_⟩
        have h1ball : (1 : ℝ) ∈ Metric.ball (g₁ u) δ := by
          rw [hu1]; exact Metric.mem_ball_self hδ_pos
        change fR (edgePt ⟨(a, b), hab⟩ t) ∈ W
        dsimp only [fR, edgePt]
        split_ifs
        · have hw := edgeWeight_mem_Icc t.val
          exact hδ_sub (by simpa [smul_eq_mul] using
            (convex_ball (g₁ u) δ) ha hb (sub_nonneg.2 hw.2) hw.1 (by ring))
        · have hr := collarRamp_Icc (dist t.val p₀) (ε a b)
          exact hδ_sub (by simpa [smul_eq_mul] using
            (convex_ball (g₁ u) δ) ha h1ball (sub_nonneg.2 hr.2) hr.1 (by ring))
        · have hr := collarRamp_Icc (dist t.val p₁) (ε b a)
          exact hδ_sub (by simpa [smul_eq_mul] using
            (convex_ball (g₁ u) δ) hb h1ball (sub_nonneg.2 hr.2) hr.1 (by ring))
        · exact hδ_sub h1ball
      · have hgu_lt : (g u : ℝ) < 1 / 2 := by
          by_contra hge
          exact hu1 (min_eq_left (by linarith [not_lt.1 hge]))
        let U₁ : Set X := { v : X | (g v : ℝ) < 1 / 2 }
        have hU₁_open : IsOpen U₁ :=
          isOpen_lt (continuous_subtype_val.comp hg_cont) continuous_const
        refine ⟨U₁ ∩ (g₁ ⁻¹' Metric.ball (g₁ u) δ),
          hU₁_open.inter (Metric.isOpen_ball.preimage hg₁_cont),
          ⟨hgu_lt, Metric.mem_ball_self hδ_pos⟩,
          fun v hv ↦ hδ_sub hv.2, fun a ha b hb hab t ↦ ?_⟩
        have haK : a ∈ K := show (g a : ℝ) ≤ 1 / 2 from le_of_lt ha.1
        have hbK : b ∈ K := show (g b : ℝ) ≤ 1 / 2 from le_of_lt hb.1
        change fR (edgePt ⟨(a, b), hab⟩ t) ∈ W
        dsimp only [fR, edgePt]
        simp only [haK, hbK, and_self, ↓reduceIte]
        have hw := edgeWeight_mem_Icc t.val
        exact hδ_sub (by simpa [smul_eq_mul] using
          (convex_ball (g₁ u) δ) ha.2 hb.2 (sub_nonneg.2 hw.2) hw.1 (by ring))
  refine ⟨fun z ↦ ⟨fR z, hfR_Icc z⟩, hfR_cont.subtype_mk _, ?_, fun y hyF ↦ ?_⟩
  · apply Subtype.ext
    change min 1 (2 * (g x : ℝ)) = 0
    rw [congrArg Subtype.val hgx]
    norm_num
  · apply Subtype.ext
    change fR y = 1
    rcases y with u | ⟨e', t⟩
    · exact hg₁_eq_one_of_notMem u (fun hu ↦ hKF u hu hyF)
    · dsimp only [fR]
      by_cases h1 : e'.val.1 ∈ K
      · by_cases h2 : e'.val.2 ∈ K
        · exact (hU₀edge e'.val.1 (hKU₀ h1) e'.val.2 (hKU₀ h2) e'.property t hyF).elim
        · simp only [h1, h2, and_false, ↓reduceIte]
          have hgt : ε e'.val.1 e'.val.2 < dist t.val p₀ := by
            by_contra hle
            exact hε_out e'.val.1 h1 e'.val.2 e'.property t (not_lt.1 hle) hyF
          rw [collarRamp_one (hε_bd e'.val.1 h1 e'.val.2 e'.property).1 hgt.le]
          ring
      · by_cases h2 : e'.val.2 ∈ K
        · simp only [h1, h2, false_and, ↓reduceIte]
          have hgt : ε e'.val.2 e'.val.1 < dist t.val p₁ := by
            by_contra hle
            exact hε_in e'.val.2 h2 e'.val.1 e'.property.symm t (not_lt.1 hle) hyF
          rw [collarRamp_one (hε_bd e'.val.2 h2 e'.val.1 e'.property.symm).1 hgt.le]
          ring
        · simp only [h1, h2, false_and, ↓reduceIte]

private theorem completelyRegular_edgePt [T1Space X] (e : Edge X) (s : OpenB)
    {F : Set (CompleteBernsteinSpace X)} (hF : IsClosed F) (hzF : edgePt e s ∉ F) :
    ∃ f : CompleteBernsteinSpace X → unitInterval, Continuous f ∧ f (edgePt e s) = 0 ∧
      EqOn f 1 F := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 (hF.isOpen_compl.2.1 e) s hzF
  let r₀ : ℝ := min (dist s.val p₀) (dist s.val p₁) / 2
  have hr₀_pos : 0 < r₀ := half_pos (lt_min (dist_pos.2 s.property.1) (dist_pos.2 s.property.2))
  let r : ℝ := min δ r₀
  have hr_pos : 0 < r := lt_min hδ_pos hr₀_pos
  have hr0 : r < dist s.val p₀ := by
    have h1 : r ≤ min (dist s.val p₀) (dist s.val p₁) / 2 := min_le_right _ _
    have h2 : min (dist s.val p₀) (dist s.val p₁) ≤ dist s.val p₀ := min_le_left _ _
    linarith [dist_pos.2 s.property.1]
  have hr1 : r < dist s.val p₁ := by
    have h1 : r ≤ min (dist s.val p₀) (dist s.val p₁) / 2 := min_le_right _ _
    have h2 : min (dist s.val p₀) (dist s.val p₁) ≤ dist s.val p₁ := min_le_right _ _
    linarith [dist_pos.2 s.property.2]
  let fR : CompleteBernsteinSpace X → ℝ := fun z ↦ 1 - min 1 (edgeBump e s r z / r)
  have hfR_cont : Continuous fR :=
    continuous_const.sub
      (continuous_const.min ((continuous_edgeBump e s hr0 hr1).div_const r))
  have hfR_Icc : ∀ z, 0 ≤ fR z ∧ fR z ≤ 1 := fun z ↦ by
    have hnn : 0 ≤ edgeBump e s r z := by
      rcases z with _ | ⟨e', t⟩
      · exact le_rfl
      · dsimp only [edgeBump]
        split_ifs
        · exact le_max_left _ _
        · exact le_rfl
    have hdiv : 0 ≤ edgeBump e s r z / r := div_nonneg hnn hr_pos.le
    exact ⟨sub_nonneg.2 (min_le_left _ _), sub_le_self _ (le_min zero_le_one hdiv)⟩
  refine ⟨fun z ↦ ⟨fR z, hfR_Icc z⟩, hfR_cont.subtype_mk _, ?_, fun y hyF ↦ ?_⟩
  · apply Subtype.ext
    change 1 - min 1 (edgeBump e s r (edgePt e s) / r) = 0
    have hb : edgeBump e s r (edgePt e s) = r := by
      simp [edgeBump, edgePt, hr_pos.le]
    rw [hb, div_self hr_pos.ne', min_self, sub_self]
  · apply Subtype.ext
    change 1 - min 1 (edgeBump e s r y / r) = 1
    have hb : edgeBump e s r y = 0 := by
      rcases y with _ | ⟨e', t⟩
      · rfl
      · dsimp only [edgeBump]
        split_ifs with he'
        · subst he'
          have hge : r ≤ dist t.val s.val := by
            by_contra hlt
            have hltδ : dist t s < δ := lt_of_lt_of_le (not_le.1 hlt) (min_le_left _ _)
            exact hδ_sub hltδ hyF
          exact max_eq_left (sub_nonpos.2 hge)
        · rfl
    rw [hb, zero_div, min_eq_right zero_le_one, sub_zero]

/-- `CompleteBernsteinSpace X` is completely regular whenever `X` is completely regular and T₁. -/
instance completelyRegularSpace [CompletelyRegularSpace X] [T1Space X] :
    CompletelyRegularSpace (CompleteBernsteinSpace X) :=
  ⟨fun z _ hF hzF ↦
    match z with
    | Sum.inl x => completelyRegular_vertex x hF hzF
    | Sum.inr (e, s) => completelyRegular_edgePt e s hF hzF⟩

/-! ### Countable metacompactness transfer -/

/-- `CompleteBernsteinSpace X` is countably metacompact whenever `X` is countably metacompact. -/
instance countablyMetacompactSpace [CountablyMetacompactSpace X] :
    CountablyMetacompactSpace (CompleteBernsteinSpace X) := by
  classical
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  let UX : Set (Set X) := (fun u ↦ vertex ⁻¹' u) '' U
  have hUX_count : UX.Countable := hUc.image _
  have hUX_open : ∀ u ∈ UX, IsOpen u := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hUo u hu).1
  have hUX_cover : ⋃₀ UX = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨u, hu, hxu⟩ := mem_sUnion.1 (hU ▸ mem_univ (vertex x) : vertex x ∈ ⋃₀ U)
    exact mem_sUnion.2 ⟨vertex ⁻¹' u, ⟨u, hu, rfl⟩, hxu⟩
  obtain ⟨W, hWo, hWcov, hWpf, hWref⟩ :=
    CountablyMetacompactSpace.pointFinite_refinement UX hUX_count hUX_open hUX_cover
  have hu_of : ∀ w : W, ∃ u ∈ U, (w : Set X) ⊆ vertex ⁻¹' u := fun w ↦ by
    obtain ⟨v, ⟨u, hu, rfl⟩, hwv⟩ := hWref w w.property
    exact ⟨u, hu, hwv⟩
  choose uOf huOf_mem huOf_sub using hu_of
  have hthick : ∀ w : W, ∃ G : Set (CompleteBernsteinSpace X),
      IsOpen G ∧ G ⊆ uOf w ∧
      (∀ x, vertex x ∈ G ↔ x ∈ (w : Set X)) ∧
      (∀ e s, edgePt e s ∈ G → e.val.1 ∈ (w : Set X) ∨ e.val.2 ∈ (w : Set X)) := by
    intro w
    have hN_ex : ∀ x : X, ∃ N : Set X,
        x ∈ (w : Set X) → IsOpen N ∧ x ∈ N ∧ N ⊆ (w : Set X) ∧
          ∀ a ∈ N, ∀ b ∈ N, ∀ hab : a ≠ b, ∀ s : OpenB, edgePt ⟨(a, b), hab⟩ s ∈ uOf w := by
      intro x
      by_cases hx : x ∈ (w : Set X)
      · obtain ⟨V, hV, hxV, _, hedge⟩ :=
          (hUo (uOf w) (huOf_mem w)).2.2.2 x (huOf_sub w hx)
        exact ⟨V ∩ (w : Set X), fun _ ↦ ⟨hV.inter (hWo w w.property), ⟨hxV, hx⟩,
          inter_subset_right, fun a ha b hb hab s ↦ hedge a ha.1 b hb.1 hab s⟩⟩
      · exact ⟨∅, fun h ↦ (hx h).elim⟩
    choose N hN using hN_ex
    have hε_ex : ∀ a b : X, ∃ r : ℝ, 0 < r ∧
        (a ∈ (w : Set X) → ∀ hab : a ≠ b,
          (∀ s : OpenB, dist s.val p₀ < r → edgePt ⟨(a, b), hab⟩ s ∈ uOf w) ∧
          (∀ s : OpenB, dist s.val p₁ < r → edgePt ⟨(b, a), hab.symm⟩ s ∈ uOf w)) := by
      intro a b
      by_cases h : a ∈ (w : Set X) ∧ a ≠ b
      · obtain ⟨ha, hab⟩ := h
        obtain ⟨⟨δ₁, hδ₁, hout⟩, ⟨δ₂, hδ₂, hin⟩⟩ :=
          (hUo (uOf w) (huOf_mem w)).2.2.1 a (huOf_sub w ha) b hab
        exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun _ _ ↦
          ⟨fun s hs ↦ hout s (lt_of_lt_of_le hs (min_le_left _ _)),
           fun s hs ↦ hin s (lt_of_lt_of_le hs (min_le_right _ _))⟩⟩
      · exact ⟨1, one_pos, fun ha hab ↦ (h ⟨ha, hab⟩).elim⟩
    choose ε hε_pos hε_mem using hε_ex
    let G : Set (CompleteBernsteinSpace X) := halfEdgeNbhd (w : Set X) N ε
    refine ⟨G, isOpen_halfEdgeNbhd (hWo w w.property)
        (fun x hx ↦ (hN x hx).1) (fun x hx ↦ (hN x hx).2.1) (fun x hx ↦ (hN x hx).2.2.1)
        (fun a _ b _ ↦ hε_pos a b),
      ?_, fun _ ↦ Iff.rfl, fun e s hs ↦ ?_⟩
    · intro z hz
      rcases z with x | ⟨e, s⟩
      · exact huOf_sub w hz
      · rcases hz with ⟨x, hx, ha, hb⟩ | ⟨ha, hlt⟩ | ⟨hb, hlt⟩
        · exact (hN x hx).2.2.2 e.val.1 ha e.val.2 hb e.property s
        · exact (hε_mem e.val.1 e.val.2 ha e.property).1 s hlt
        · exact (hε_mem e.val.2 e.val.1 hb e.property.symm).2 s hlt
    · rcases hs with ⟨x, hx, ha, _⟩ | ⟨ha, _⟩ | ⟨hb, _⟩
      · exact Or.inl ((hN x hx).2.2.1 ha)
      · exact Or.inl ha
      · exact Or.inr hb
  choose G hG_open hG_sub hG_vert hG_edge using hthick
  have hedge_ref : ∀ e : Edge X, ∃ V : Set (Set OpenB),
      (∀ v ∈ V, IsOpen v) ∧ ⋃₀ V = univ ∧
      (∀ s : OpenB, { v : V | s ∈ (v : Set OpenB) }.Finite) ∧
      (∀ v ∈ V, ∃ u ∈ U, edgePt e '' v ⊆ u) := by
    intro e
    let Ue : Set (Set OpenB) := (fun u ↦ edgePt e ⁻¹' u) '' U
    have hUe_open : ∀ v ∈ Ue, IsOpen v := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hUo u hu).2.1 e
    have hUe_cov : ⋃₀ Ue = univ := by
      refine eq_univ_of_forall fun s ↦ ?_
      obtain ⟨u, hu, hsu⟩ := mem_sUnion.1 (hU ▸ mem_univ (edgePt e s) : edgePt e s ∈ ⋃₀ U)
      exact mem_sUnion.2 ⟨edgePt e ⁻¹' u, ⟨u, hu, rfl⟩, hsu⟩
    obtain ⟨V, hVo, hVcov, hVpf, hVref⟩ :=
      MetacompactSpace.pointFinite_refinement Ue hUe_open hUe_cov
    refine ⟨V, hVo, hVcov, hVpf, fun v hv ↦ ?_⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVref v hv
    exact ⟨u, hu, image_subset_iff.2 hvu⟩
  choose Ve hVe_open hVe_cov hVe_pf hVe_ref using hedge_ref
  let V₁ : Set (Set (CompleteBernsteinSpace X)) := range G
  let V₂ : Set (Set (CompleteBernsteinSpace X)) :=
    ⋃ e : Edge X, (fun v : Set OpenB ↦ edgePt e '' v) '' Ve e
  refine ⟨V₁ ∪ V₂, ?_, ?_, ?_, ?_⟩
  · rintro v (⟨w, rfl⟩ | hv)
    · exact hG_open w
    · obtain ⟨e, v', hv', rfl⟩ := mem_iUnion.1 hv
      exact (isOpenEmbedding_edgePt e).isOpenMap v' (hVe_open e v' hv')
  · refine eq_univ_of_forall fun z ↦ ?_
    rcases z with x | ⟨e, s⟩
    · obtain ⟨w, hw, hxw⟩ := mem_sUnion.1 (hWcov ▸ mem_univ x : x ∈ ⋃₀ W)
      exact mem_sUnion.2 ⟨G ⟨w, hw⟩, Or.inl (mem_range_self _), (hG_vert ⟨w, hw⟩ x).2 hxw⟩
    · obtain ⟨v, hv, hsv⟩ := mem_sUnion.1 (hVe_cov e ▸ mem_univ s : s ∈ ⋃₀ Ve e)
      exact mem_sUnion.2 ⟨edgePt e '' v, Or.inr (mem_iUnion.2 ⟨e, v, hv, rfl⟩), ⟨s, hsv, rfl⟩⟩
  · intro z
    have hV₁_fin : { v ∈ V₁ | z ∈ v }.Finite := by
      have hW_fin : { w : W | z ∈ G w }.Finite := by
        rcases z with x | ⟨e, s⟩
        · convert hWpf x using 1
          ext w
          exact hG_vert w x
        · exact ((hWpf e.val.1).union (hWpf e.val.2)).subset fun w hw ↦ hG_edge w e s hw
      refine (hW_fin.image G).subset ?_
      rintro v ⟨⟨w, rfl⟩, hzv⟩
      exact ⟨w, hzv, rfl⟩
    have hV₂_fin : { v ∈ V₂ | z ∈ v }.Finite := by
      rcases z with x | ⟨e, s⟩
      · change { v ∈ V₂ | vertex x ∈ v }.Finite
        have hempty : { v ∈ V₂ | vertex x ∈ v } = ∅ := by
          ext v
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro hv hxv
          obtain ⟨e, v', _, rfl⟩ := mem_iUnion.1 hv
          rcases hxv with ⟨s, _, hs⟩
          exact vertex_ne_edgePt x e s hs.symm
        rw [hempty]
        exact finite_empty
      · change { v ∈ V₂ | edgePt e s ∈ v }.Finite
        refine ((hVe_pf e s).image (fun v : Ve e ↦ edgePt e '' (v : Set OpenB))).subset ?_
        rintro v ⟨hv, hzv⟩
        obtain ⟨e', v', hv', rfl⟩ := mem_iUnion.1 hv
        obtain ⟨s', hs', heq⟩ := hzv
        obtain ⟨rfl, rfl⟩ := edgePt_eq_iff.1 heq
        exact ⟨⟨v', hv'⟩, hs', rfl⟩
    have hsub : { v : ↥(V₁ ∪ V₂) | z ∈ (v : Set (CompleteBernsteinSpace X)) } ⊆
        Subtype.val ⁻¹' ({ v ∈ V₁ | z ∈ v } ∪ { v ∈ V₂ | z ∈ v }) := by
      rintro ⟨v, hv | hv⟩ hzv
      · exact Or.inl ⟨hv, hzv⟩
      · exact Or.inr ⟨hv, hzv⟩
    exact ((hV₁_fin.union hV₂_fin).preimage Subtype.val_injective.injOn).subset hsub
  · rintro v (⟨w, rfl⟩ | hv)
    · exact ⟨uOf w, huOf_mem w, hG_sub w⟩
    · obtain ⟨e, v', hv', rfl⟩ := mem_iUnion.1 hv
      exact hVe_ref e v' hv'

/-! ### Subspace and closed-hereditary negative transfers -/

/-- If `X` is not Urysohn (T₂½), neither is `CompleteBernsteinSpace X`. -/
theorem not_t25Space_of_not (h : ¬T25Space X) : ¬T25Space (CompleteBernsteinSpace X) := fun _ ↦
  h (t25Space_of_exists_nhds_disjoint_closure fun x y hxy ↦ by
    obtain ⟨U, hU, V, hV, hUV⟩ := exists_nhds_disjoint_closure (vertex_injective.ne hxy)
    refine ⟨vertex ⁻¹' U, continuous_vertex.continuousAt.preimage_mem_nhds hU,
      vertex ⁻¹' V, continuous_vertex.continuousAt.preimage_mem_nhds hV, ?_⟩
    exact (hUV.preimage vertex).mono (continuous_vertex.closure_preimage_subset U)
      (continuous_vertex.closure_preimage_subset V))

/-- If `X` is not functionally Hausdorff, neither is `CompleteBernsteinSpace X`. -/
theorem not_functionallyHausdorffSpace_of_not (h : ¬FunctionallyHausdorffSpace X) :
    ¬FunctionallyHausdorffSpace (CompleteBernsteinSpace X) := fun _ ↦
  h (FunctionallyHausdorffSpace.of_injective_continuous vertex_injective continuous_vertex)

/-- If `X` is not regular, neither is `CompleteBernsteinSpace X`. -/
theorem not_regularSpace_of_not (h : ¬RegularSpace X) :
    ¬RegularSpace (CompleteBernsteinSpace X) := fun _ ↦
  h isClosedEmbedding_vertex.isInducing.regularSpace

/-- If `X` is not completely regular, neither is `CompleteBernsteinSpace X`. -/
theorem not_completelyRegularSpace_of_not (h : ¬CompletelyRegularSpace X) :
    ¬CompletelyRegularSpace (CompleteBernsteinSpace X) := fun _ ↦
  h isClosedEmbedding_vertex.isInducing.completelyRegularSpace

/-- If `X` is not countably metacompact, neither is `CompleteBernsteinSpace X`. -/
theorem not_countablyMetacompactSpace_of_not (h : ¬CountablyMetacompactSpace X) :
    ¬CountablyMetacompactSpace (CompleteBernsteinSpace X) := fun _ ↦
  h isClosedEmbedding_vertex.countablyMetacompactSpace

/-- If `X` is not completely normal, neither is `CompleteBernsteinSpace X`. -/
theorem not_completelyNormalSpace_of_not (h : ¬CompletelyNormalSpace X) :
    ¬CompletelyNormalSpace (CompleteBernsteinSpace X) := fun _ ↦
  h isClosedEmbedding_vertex.isInducing.completelyNormalSpace

/-- If `X` is not perfectly normal, neither is `CompleteBernsteinSpace X`. -/
theorem not_perfectlyNormalSpace_of_not (h : ¬PerfectlyNormalSpace X) :
    ¬PerfectlyNormalSpace (CompleteBernsteinSpace X) := fun _ ↦
  h isClosedEmbedding_vertex.isInducing.perfectlyNormalSpace

end CompleteBernsteinSpace

end TopologyByExample
