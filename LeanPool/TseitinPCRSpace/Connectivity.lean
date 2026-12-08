/-
Copyright (c) 2026 Yuki Obuchi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi
-/
module

-- Upstream code is MIT-licensed. The entry module includes the license text.
-- Modified for Lean Pool.

public import LeanPool.TseitinPCRSpace.Terminal
public import LeanPool.TseitinPCRSpace.ThreeEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Bridgeless graphs: `e(G) ≤ 8 s ≤ 12 s`

Paper: Proposition 8.3 and Proposition E (a smallest small subset of a balanced cut, double
counting of the boundaries, at least two boundary edges per component of a bridgeless graph).

* `connExpansion G`: Bonacina's connectivity expansion `e(G)` (Definition 7.3): the least edge
  boundary of a vertex set `U` with `N ≤ 3|U| ≤ 2N`; `0` if there is no such `U` (only `N = 1`).
* Bridgeless = `G.IsEdgeConnected 2`; `isEdgeConnected_two_iff_no_bridge` for connected `G`.
* `exists_third_split_le_two_cycleRank`: for connected bridgeless `G`, `N ≥ 2`, and `Y` whose
  removal leaves only components of at most `2N/3` vertices, some component `C` of `G − Z`
  (`Z ⊆ Y` of least size with the same property) has `N ≤ 3|C| ≤ 2N` and
  `|δ(C)| ≤ 2 r(Y)`, `δ(C) ⊆ Y`.
* `conn_expansion_le_eight`, `conn_expansion_le`: `e(G) ≤ 8 s ≤ 12 s` for every PCR refutation
  of `Ts(G, χ)` over every field in monomial space `s`.
* `cubic_bridgeless_conn_expansion`: the 3-regular case (bridgeless part of Question 7.3).
-/

@[expose] public section

namespace TseitinPCRSpace

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## The connectivity expansion -/

/-- `N ≤ 3|U| ≤ 2N`, i.e. `|U|/N ∈ [1/3, 2/3]`. -/
def IsThirdSplit (U : Finset V) : Prop :=
  Fintype.card V ≤ 3 * U.card ∧ 3 * U.card ≤ 2 * Fintype.card V

/-- Bonacina's connectivity expansion `e(G)`: the least `|δ(U)|` over `U` with
`|U|/N ∈ [1/3, 2/3]` (`sInf ∅ = 0` when there is no such `U`). -/
noncomputable def connExpansion : ℕ :=
  sInf {k | ∃ U : Finset V, IsThirdSplit (V := V) U ∧ (edgeBoundary G (U : Set V)).ncard = k}

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connExpansion_le (U : Finset V) (hU : IsThirdSplit (V := V) U) :
    connExpansion G ≤ (edgeBoundary G (U : Set V)).ncard :=
  Nat.sInf_le ⟨U, hU, rfl⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem exists_connExpansion_eq (h : ∃ U : Finset V, IsThirdSplit (V := V) U) :
    ∃ U : Finset V, IsThirdSplit (V := V) U ∧
      (edgeBoundary G (U : Set V)).ncard = connExpansion G := by
  obtain ⟨U, hU⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ U : Finset V, IsThirdSplit (V := V) U ∧
    (edgeBoundary G (U : Set V)).ncard = k}) ⟨_, U, hU, rfl⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connExpansion_eq_zero_of_forall (h : ∀ U : Finset V, ¬ IsThirdSplit (V := V) U) :
    connExpansion G = 0 := by
  have empty : {k | ∃ U : Finset V, IsThirdSplit (V := V) U ∧
      (edgeBoundary G (U : Set V)).ncard = k} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro k ⟨U, hU, _⟩
    exact h U hU
  rw [connExpansion, empty, Nat.sInf_empty]

omit [DecidableEq V] in
/-- The only `N` without a set of relative size in `[1/3, 2/3]` is `N = 1`. -/
theorem not_isThirdSplit_of_card_eq_one (h : Fintype.card V = 1) (U : Finset V) :
    ¬ IsThirdSplit (V := V) U := by
  rintro ⟨h1, h2⟩
  omega

omit [DecidableEq V] in
theorem exists_isThirdSplit (hN : 2 ≤ Fintype.card V) :
    ∃ U : Finset V, IsThirdSplit (V := V) U := by
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset V)) (n := (Fintype.card V + 2) / 3)
    (by rw [Finset.card_univ]; omega)
  exact ⟨U, by rw [hU]; omega, by rw [hU]; omega⟩

/-! ## Bridgeless graphs -/

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- For connected `G`, `G.IsEdgeConnected 2` iff no edge is a bridge. -/
theorem isEdgeConnected_two_iff_no_bridge (hconn : G.Connected) :
    G.IsEdgeConnected 2 ↔ ∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v) := by
  constructor
  · intro h2 u v _ hb
    exact hb.not_isEdgeReachable_two (h2 u v)
  · intro hnb
    rw [SimpleGraph.isEdgeConnected_two_iff_forall_preconnected]
    intro e x y
    obtain ⟨p⟩ := hconn.preconnected x y
    induction p with
    | nil => rfl
    | @cons u v w hadj _ ih =>
      have hr : G.IsEdgeReachable 2 u v := by
        by_contra hc
        exact hnb _ _ hadj ((SimpleGraph.isBridge_iff_not_isEdgeReachable_two hadj).mpr hc)
      exact (SimpleGraph.isEdgeReachable_two.mp hr e).trans ih

variable [Finite V] in
omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- Every component of a disconnected `G − B` has at least 2 boundary edges (bridgeless). -/
theorem two_le_boundary_of_component (h2 : G.IsEdgeConnected 2) (B : Set (Edge G))
    (hdis : ¬ (G.deleteEdges (Subtype.val '' B)).Connected)
    (C : (G.deleteEdges (Subtype.val '' B)).ConnectedComponent) :
    2 ≤ (edgeBoundary G C.supp).ncard := by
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
  have hs : (Subtype.val '' edgeBoundary G C.supp).encard < 2 := by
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
  obtain ⟨w⟩ := h2 a b hs
  exact hb (key w ha)

/-! ## From a balanced cut to a split of relative size `[1/3, 2/3]` -/

/-- Every component of `G − Z` has at most `2N/3` vertices. -/
def SmallComps (Z : Finset (Edge G)) : Prop :=
  ∀ C : (G.deleteEdges (Subtype.val '' (Z : Set (Edge G)))).ConnectedComponent,
    3 * C.supp.ncard ≤ 2 * Fintype.card V

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem smallComps_of_balanced (hN : 2 ≤ Fintype.card V) (Y : Finset (Edge G))
    (hY : IsBalancedCut G Finset.univ Y) : SmallComps G Y := by
  classical
  intro C
  obtain ⟨v, hv⟩ := C.nonempty_supp
  set A := Finset.univ.filter (fun w => w ∈ C.supp) with hA
  have hAC : (A : Set V) = C.supp := by ext w; simp [hA]
  have hAcard : A.card = C.supp.ncard := by rw [← Set.ncard_coe_finset, hAC]
  have h := hY v A (Finset.subset_univ _) (fun w hw => by
    have hw' : w ∈ C.supp := by rw [← hAC]; exact hw
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw' hv
    exact SimpleGraph.ConnectedComponent.exact (hv.trans hw'.symm))
  rw [Finset.card_univ] at h
  omega

omit [DecidableEq V] [Fintype V] in
theorem mem_of_reachable_of_closed {H : SimpleGraph V} (T : Set V)
    (hT : ∀ x y, H.Adj x y → x ∈ T → y ∈ T) {x y : V} (h : H.Reachable x y) (hx : x ∈ T) :
    y ∈ T := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hT _ _ hadj hx)

omit [DecidableRel G.Adj] in
/-- If `Z` is a least `SmallComps` set (no `Z − e` is), some component of `G − Z` has at
least `N/3` vertices: otherwise deleting one edge from `Z` merges at most two components of
fewer than `N/3` vertices each. -/
theorem exists_large_component (hconn : G.Connected) (hN : 2 ≤ Fintype.card V)
    (Z : Finset (Edge G)) (hmin : ∀ e ∈ Z, ¬ SmallComps G (Z.erase e)) :
    ∃ C : (G.deleteEdges (Subtype.val '' (Z : Set (Edge G)))).ConnectedComponent,
      Fintype.card V ≤ 3 * C.supp.ncard := by
  classical
  by_contra hno
  push Not at hno
  rcases Z.eq_empty_or_nonempty with hZ | ⟨e, he⟩
  · obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hH : G.deleteEdges (Subtype.val '' (Z : Set (Edge G))) = G := by simp [hZ]
    set H := G.deleteEdges (Subtype.val '' (Z : Set (Edge G))) with hHdef
    have hsupp : (H.connectedComponentMk v).supp = Set.univ :=
      Set.eq_univ_of_forall fun w => by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        apply SimpleGraph.ConnectedComponent.sound
        rw [hH]
        exact hconn.preconnected w v
    have := hno (H.connectedComponentMk v)
    rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card] at this
    omega
  · apply hmin e he
    set H := G.deleteEdges (Subtype.val '' (Z : Set (Edge G))) with hHdef
    set H' := G.deleteEdges (Subtype.val '' ((Z.erase e : Finset (Edge G)) : Set (Edge G)))
      with hH'def
    obtain ⟨a, b, hab⟩ : ∃ a b, (e : Sym2 V) = s(a, b) :=
      Sym2.ind (fun a b => ⟨a, b, rfl⟩) (e : Sym2 V)
    have hadj' : ∀ x y, H'.Adj x y → H.Adj x y ∨ s(x, y) = s(a, b) := by
      intro x y hxy
      rw [hH'def, SimpleGraph.deleteEdges_adj] at hxy
      by_cases hx : s(x, y) = s(a, b)
      · exact Or.inr hx
      · left
        rw [hHdef, SimpleGraph.deleteEdges_adj]
        refine ⟨hxy.1, ?_⟩
        rintro ⟨e', he', heq⟩
        apply hxy.2
        refine ⟨e', ?_, heq⟩
        rw [Finset.mem_coe, Finset.mem_erase]
        refine ⟨?_, Finset.mem_coe.mp he'⟩
        intro hee
        rw [hee] at heq
        exact hx (heq.symm.trans hab)
    have hcompH : ∀ x y, H.Adj x y → H.connectedComponentMk y = H.connectedComponentMk x :=
      fun x y h => SimpleGraph.ConnectedComponent.sound h.reachable.symm
    intro C'
    obtain ⟨v, hv⟩ := C'.nonempty_supp
    have hreach : ∀ x ∈ C'.supp, H'.Reachable v x := by
      intro x hx
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx hv
      exact SimpleGraph.ConnectedComponent.exact (hv.trans hx.symm)
    have ha := hno (H.connectedComponentMk a)
    have hb := hno (H.connectedComponentMk b)
    by_cases hvab : H.connectedComponentMk v = H.connectedComponentMk a ∨
        H.connectedComponentMk v = H.connectedComponentMk b
    · set T : Set V := (H.connectedComponentMk a).supp ∪ (H.connectedComponentMk b).supp
        with hT
      have hclosed : ∀ x y, H'.Adj x y → x ∈ T → y ∈ T := by
        intro x y hxy hx
        rcases hadj' x y hxy with h | h
        · rw [hT, Set.mem_union, SimpleGraph.ConnectedComponent.mem_supp_iff,
            SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
          rw [hcompH x y h]
          exact hx
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
      have hvT : v ∈ T := by
        rw [hT, Set.mem_union, SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact hvab
      have hsub : C'.supp ⊆ T := fun x hx => mem_of_reachable_of_closed T hclosed (hreach x hx) hvT
      have h1 := Set.ncard_le_ncard hsub
      have h2 : T.ncard ≤ (H.connectedComponentMk a).supp.ncard +
          (H.connectedComponentMk b).supp.ncard := Set.ncard_union_le _ _
      omega
    · set T : Set V := (H.connectedComponentMk v).supp with hT
      have hclosed : ∀ x y, H'.Adj x y → x ∈ T → y ∈ T := by
        intro x y hxy hx
        rw [hT, SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
        rcases hadj' x y hxy with h | h
        · rw [hcompH x y h]
          exact hx
        · exfalso
          rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hvab (Or.inl hx.symm)
          · exact hvab (Or.inr hx.symm)
      have hvT : v ∈ T := by
        rw [hT, SimpleGraph.ConnectedComponent.mem_supp_iff]
      have hsub : C'.supp ⊆ T := fun x hx => mem_of_reachable_of_closed T hclosed (hreach x hx) hvT
      have h1 := Set.ncard_le_ncard hsub
      have h2 : 3 * T.ncard < Fintype.card V := hno (H.connectedComponentMk v)
      omega

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Connected, bridgeless, `N ≥ 2`, `Y` with all components of `G − Y` of at most `2N/3`
vertices: a vertex set `U` with `N ≤ 3|U| ≤ 2N`, `δ(U) ⊆ Y` and `|δ(U)| ≤ 2 r(Y)`. -/
theorem exists_third_split_le_two_cycleRank (hconn : G.Connected) (h2 : G.IsEdgeConnected 2)
    (hN : 2 ≤ Fintype.card V) (Y : Finset (Edge G)) (hY : SmallComps G Y) :
    ∃ U : Finset V, IsThirdSplit (V := V) U ∧ edgeBoundary G (U : Set V) ⊆ (Y : Set (Edge G)) ∧
      ((edgeBoundary G (U : Set V)).ncard : ℤ) ≤ 2 * cycleRank G (Y : Set (Edge G)) := by
  classical
  obtain ⟨Z, hZmem, hZmin⟩ := Finset.exists_min_image (Y.powerset.filter (SmallComps G))
    Finset.card ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self Y, hY⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hZmem
  obtain ⟨hZY, hZ⟩ := hZmem
  have hmin : ∀ e ∈ Z, ¬ SmallComps G (Z.erase e) := by
    intro e he hs
    have h1 := hZmin (Z.erase e) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hZY), hs⟩)
    have h2 := Finset.card_erase_lt_of_mem he
    omega
  obtain ⟨C, hC⟩ := exists_large_component G hconn hN Z hmin
  have hCs := hZ C
  have hdis : ¬ (G.deleteEdges (Subtype.val '' (Z : Set (Edge G)))).Connected := by
    intro hc
    have hsupp : C.supp = Set.univ := Set.eq_univ_of_forall fun w => by
      obtain ⟨v, hv⟩ := C.nonempty_supp
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
      rw [← hv]
      exact SimpleGraph.ConnectedComponent.sound (hc.preconnected w v)
    rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card] at hCs
    omega
  set U := Finset.univ.filter (fun w => w ∈ C.supp) with hU
  have hUC : (U : Set V) = C.supp := by ext w; simp [hU]
  have hUcard : U.card = C.supp.ncard := by rw [← Set.ncard_coe_finset, hUC]
  let _ : Fintype (G.deleteEdges (Subtype.val '' (Z : Set (Edge G)))).ConnectedComponent :=
    Fintype.ofFinite _
  have hsum := sum_boundary_le G (Z : Set (Edge G))
  rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ C)] at hsum
  have hrest : ∑ _C' ∈ Finset.univ.erase C, 2 ≤
      ∑ C' ∈ Finset.univ.erase C, (edgeBoundary G C'.supp).ncard :=
    Finset.sum_le_sum fun C' _ => two_le_boundary_of_component G h2 _ hdis C'
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    smul_eq_mul] at hrest
  have hq1 : 1 ≤ Fintype.card (G.deleteEdges (Subtype.val '' (Z : Set
    (Edge G)))).ConnectedComponent :=
    Fintype.card_pos_iff.mpr ⟨C⟩
  have hZc : (Z : Set (Edge G)).ncard = Z.card := Set.ncard_coe_finset Z
  have hrZ : ((edgeBoundary G C.supp).ncard : ℤ) ≤ 2 * cycleRank G (Z : Set (Edge G)) := by
    unfold cycleRank numComponentsDel
    rw [Nat.card_eq_fintype_card]
    omega
  have hrY : cycleRank G (Z : Set (Edge G)) ≤ cycleRank G (Y : Set (Edge G)) := by
    rw [← linRank_eq_cycleRank G hconn Z, ← linRank_eq_cycleRank G hconn Y]
    have h := (linRankFn G).mono Z Y hZY
    simp only [linRankFn_r] at h
    exact_mod_cast h
  refine ⟨U, ⟨by omega, by omega⟩, ?_, ?_⟩
  · rw [hUC]
    exact (edgeBoundary_component_subset G _ C).trans (Finset.coe_subset.mpr hZY)
  · rw [hUC]
    omega

/-! ## Main theorem -/

/-- Layer 1: `e(G) ≤ 8 s` for semantic refutations (connected, bridgeless, `N ≥ 2`). -/
theorem conn_expansion_le_eight_semantic (hconn : G.Connected) (h2 : G.IsEdgeConnected 2)
    (hN : 2 ≤ Fintype.card V) (χ : V → ZMod 2) (s : ℕ) (R : SemanticRefutation G χ s) :
    (connExpansion G : ℝ) ≤ 8 * s := by
  have hW : 2 ≤ (Finset.univ : Finset V).card := by rwa [Finset.card_univ]
  obtain ⟨Y, hY, hrk⟩ := terminal_semantic_exists G hconn χ Finset.univ hW s R
  obtain ⟨U, hU, -, hle⟩ :=
    exists_third_split_le_two_cycleRank G hconn h2 hN Y (smallComps_of_balanced G hN Y hY)
  have h1 := connExpansion_le G U hU
  have h3 : (connExpansion G : ℤ) ≤ 8 * (s : ℤ) := by omega
  exact_mod_cast h3

/-- `e(G) ≤ 8 s` for PCR refutations of `Ts(G, χ)` over any field. -/
theorem conn_expansion_le_eight (F : Type*) [Field F] [DecidableEq F] (hconn : G.Connected)
    (h2 : G.IsEdgeConnected 2) (hN : 2 ≤ Fintype.card V) (χ : V → ZMod 2) (s : ℕ)
    (R : PCRRefutation G F (tseitinAxioms G F χ) s) :
    (connExpansion G : ℝ) ≤ 8 * s :=
  conn_expansion_le_eight_semantic G hconn h2 hN χ s (toSemantic G F χ s R)

/-- Weaker form: `e(G) ≤ 12 s` for connected bridgeless `G` with `N ≥ 2`,
any charge, any field, any PCR refutation in monomial space `s`. -/
theorem conn_expansion_le (F : Type*) [Field F] [DecidableEq F] (hconn : G.Connected)
    (h2 : G.IsEdgeConnected 2) (hN : 2 ≤ Fintype.card V) (χ : V → ZMod 2) (s : ℕ)
    (R : PCRRefutation G F (tseitinAxioms G F χ) s) :
    (connExpansion G : ℝ) ≤ 12 * s := by
  have h := conn_expansion_le_eight G F hconn h2 hN χ s R
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  linarith

/-- 3-regular bridgeless connected graphs (the bridgeless part of Question 7.3):
`s ≥ e(G)/12` (indeed `≥ e(G)/8`). `N ≥ 2` follows from 3-regularity. -/
theorem cubic_bridgeless_conn_expansion (F : Type*) [Field F] [DecidableEq F]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3) (h2 : G.IsEdgeConnected 2)
    (χ : V → ZMod 2) (s : ℕ) (R : PCRRefutation G F (tseitinAxioms G F χ) s) :
    (connExpansion G : ℝ) / 12 ≤ s ∧ (connExpansion G : ℝ) / 8 ≤ s := by
  obtain ⟨v⟩ := hconn.nonempty
  have hlt := G.degree_lt_card_verts v
  rw [hreg v] at hlt
  have hN : 2 ≤ Fintype.card V := by omega
  have h8 := conn_expansion_le_eight G F hconn h2 hN χ s R
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  constructor <;>
  · rw [div_le_iff₀ (by norm_num)]
    linarith

end TseitinPCRSpace
