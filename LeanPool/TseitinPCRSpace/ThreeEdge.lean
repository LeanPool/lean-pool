/-
Copyright (c) 2026 Yuki Obuchi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi
-/
module

-- Upstream code is MIT-licensed. The entry module includes the license text.
-- Modified for Lean Pool.

public import LeanPool.TseitinPCRSpace.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Layer 3: 3-edge-connected graphs have `K = 3`

Paper: Lemma 9.3. If `G − B` is disconnected, every component has at least
3 edges of `B` on its boundary, and every edge of `B` lies on at most two boundaries,
so `3 c(G − B) ≤ 2|B|`, whence `|B| ≤ 3 r(B)`. The degree bound is not used.
-/

@[expose] public section

namespace TseitinPCRSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

variable [Finite V] in
omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- Every component of a disconnected `G − B` has at least 3 boundary edges. -/
theorem three_le_boundary_of_component (h3 : G.IsEdgeConnected 3) (B : Set (Edge G))
    (hdis : ¬ (G.deleteEdges (Subtype.val '' B)).Connected)
    (C : (G.deleteEdges (Subtype.val '' B)).ConnectedComponent) :
    3 ≤ (edgeBoundary G C.supp).ncard := by
  let _ := Fintype.ofFinite V
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha⟩ := C.nonempty_supp
  have hb : ∃ b, b ∉ C.supp := by
    by_contra hall
    push Not at hall
    apply hdis
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => SimpleGraph.ConnectedComponent.exact ((hall u).trans (hall v).symm), ⟨a⟩⟩
  obtain ⟨b, hb⟩ := hb
  have hs : (Subtype.val '' edgeBoundary G C.supp).encard < 3 := by
    rw [Subtype.val_injective.encard_image, ← (Set.toFinite _).cast_ncard_eq]
    exact_mod_cast hlt
  have hclosed : ∀ x y, (G.deleteEdges (Subtype.val '' edgeBoundary G C.supp)).Adj x y →
      x ∈ C.supp → y ∈ C.supp := by
    intro x y hxy hx
    by_contra hy
    rw [SimpleGraph.deleteEdges_adj] at hxy
    exact hxy.2 ⟨⟨s(x, y), hxy.1⟩, ⟨x, y, rfl, hx, hy⟩, rfl⟩
  have key : ∀ {x y : V} (w : (G.deleteEdges (Subtype.val '' edgeBoundary G C.supp)).Walk x y),
      x ∈ C.supp → y ∈ C.supp := by
    intro x y w
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hx => ih (hclosed _ _ hadj hx)
  obtain ⟨w⟩ := h3 a b hs
  exact hb (key w ha)

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- The boundary of a component of `G − B` consists of edges of `B`. -/
theorem edgeBoundary_component_subset (B : Set (Edge G))
    (C : (G.deleteEdges (Subtype.val '' B)).ConnectedComponent) :
    edgeBoundary G C.supp ⊆ B := by
  intro e he
  obtain ⟨a, b, hab, ha, hb⟩ := he
  by_contra heB
  have hadj : (G.deleteEdges (Subtype.val '' B)).Adj a b := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨?_, ?_⟩
    · have := e.property
      rw [hab, SimpleGraph.mem_edgeSet] at this
      exact this
    · rintro ⟨e', he', he'eq⟩
      have : e' = e := Subtype.ext (he'eq.trans hab.symm)
      exact heB (this ▸ he')
  apply hb
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha ⊢
  rw [← ha]
  exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm

variable [Finite V] in
omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- Double counting: `∑_C |δ(C)| ≤ 2|B|` over the components of `G − B`. -/
theorem sum_boundary_le (B : Set (Edge G)) :
    ∑ᶠ C : (G.deleteEdges (Subtype.val '' B)).ConnectedComponent,
      (edgeBoundary G C.supp).ncard ≤ 2 * B.ncard := by
  let _ := Fintype.ofFinite V
  classical
  let : Fintype (G.deleteEdges (Subtype.val '' B)).ConnectedComponent := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hcount : ∀ T : Set (Edge G), T.ncard = ∑ e : Edge G, if e ∈ T then 1 else 0 := by
    intro T
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp
  simp_rw [hcount]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← Finset.card_filter]
  have hrep : ∀ z : Sym2 V, ∃ a b, z = s(a, b) := fun z => Sym2.ind (fun a b => ⟨a, b, rfl⟩) z
  split_ifs with heB
  · obtain ⟨a, b, hab⟩ := hrep (e : Sym2 V)
    have hsub : (Finset.univ.filter fun C : (G.deleteEdges (Subtype.val '' B)).ConnectedComponent =>
        e ∈ edgeBoundary G C.supp) ⊆
        {(G.deleteEdges (Subtype.val '' B)).connectedComponentMk a,
          (G.deleteEdges (Subtype.val '' B)).connectedComponentMk b} := by
      intro C hC
      obtain ⟨a', b', h', ha', _⟩ := (Finset.mem_filter.mp hC).2
      rw [hab, Sym2.eq_iff] at h'
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha'
      rcases h' with ⟨h1, _⟩ | ⟨_, h1⟩
      · rw [Finset.mem_insert]
        left
        rw [← ha', h1]
      · rw [Finset.mem_insert, Finset.mem_singleton]
        right
        rw [← ha', h1]
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_insert_le _ _
      _ = 2 * 1 := by simp
  · have hempty : (Finset.univ.filter fun C : (G.deleteEdges
    (Subtype.val '' B)).ConnectedComponent =>
        e ∈ edgeBoundary G C.supp) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro C _ hC
      exact heB (edgeBoundary_component_subset G B C hC)
    rw [hempty]
    simp

variable [Finite V] in
omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- `|B| ≤ 3 r(B)` for 3-edge-connected connected `G`. -/
theorem card_le_three_cycleRank (_hconn : G.Connected) (h3 : G.IsEdgeConnected 3)
    (B : Set (Edge G)) : (B.ncard : ℤ) ≤ 3 * cycleRank G B := by
  let _ := Fintype.ofFinite V
  classical
  unfold cycleRank numComponentsDel
  let : Fintype (G.deleteEdges (Subtype.val '' B)).ConnectedComponent := Fintype.ofFinite _
  by_cases hc : (G.deleteEdges (Subtype.val '' B)).Connected
  · have h1 : Nat.card (G.deleteEdges (Subtype.val '' B)).ConnectedComponent ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr hc.preconnected.subsingleton_connectedComponent
    omega
  · have h2 := sum_boundary_le G B
    rw [finsum_eq_sum_of_fintype] at h2
    have h1 := Finset.card_nsmul_le_sum Finset.univ
      (fun C : (G.deleteEdges (Subtype.val '' B)).ConnectedComponent =>
        (edgeBoundary G C.supp).ncard) 3
      (fun C _ => three_le_boundary_of_component G h3 B hc C)
    rw [smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
    omega

section PCR

variable (F : Type*) [Field F] [DecidableEq F]

/-- Layer 3 (main form) from layer 2 and `K = 3`. -/
theorem threeEdge_of_main (hmain : PCRMainStatement G F) :
    PCRThreeEdgeConnectedStatement G F := by
  intro χ h s hconn _hdeg h3 hodd hh hexp R
  have key := hmain χ h 3 s hconn hodd hh hexp
    (fun B => by exact_mod_cast card_le_three_cycleRank G hconn h3 B) R
  have e : (4 * ((3 : ℕ) : ℝ) / h + 2) = 12 / h + 2 := by
    push_cast
    ring
  rw [e] at key
  exact key

/-- Layer 3 (strong form, no degree bound) from layer 2 and `K = 3`. -/
theorem threeEdgeStrong_of_main (hmain : PCRMainStatement G F) :
    PCRThreeEdgeConnectedStrongStatement G F := by
  intro χ h s hconn h3 hodd hh hexp R
  have key := hmain χ h 3 s hconn hodd hh hexp
    (fun B => by exact_mod_cast card_le_three_cycleRank G hconn h3 B) R
  have e : (4 * ((3 : ℕ) : ℝ) / h + 2) = 12 / h + 2 := by
    push_cast
    ring
  rw [e] at key
  exact key

end PCR

end TseitinPCRSpace
