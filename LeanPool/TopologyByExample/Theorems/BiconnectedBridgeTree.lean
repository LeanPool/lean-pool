/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTreeBasic

/-!
# Connected sets in the ultrafilter bridge tree

When the seed is totally disconnected, each nontrivial connected subset contains
an ultrafilter-large set of apexes.
Complements of finite ancestor chains are connected.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology
open TopologyByExample.BiconnectedBridge TopologyByExample.UltrafilterCorkscrew

namespace TopologyByExample.BiconnectedBridgeTree

variable {B : Type} [TopologicalSpace B]

/-- The finite ancestor chain of a node `p` in `BiconnectedBridgeTree B`. -/
def ancestors : BiconnectedBridgeTree B → Set (BiconnectedBridgeTree B)
  | .apex n => {.apex n}
  | .base b => {.base b}
  | .child w q => insert (.child w q) (ancestors w)

omit [TopologicalSpace B] in
/-- Every node belongs to its own ancestor chain. -/
theorem self_mem_ancestors (p : BiconnectedBridgeTree B) : p ∈ ancestors p := by
  cases p <;> simp [ancestors]

omit [TopologicalSpace B] in
/-- The ancestor chain of any node is finite. -/
theorem finite_ancestors (p : BiconnectedBridgeTree B) : (ancestors p).Finite := by
  induction p with
  | apex n => exact Set.finite_singleton _
  | base b => exact Set.finite_singleton _
  | child w q ih => exact ih.insert _

omit [TopologicalSpace B] in
/-- The ancestor chain is upward-closed: if `.child w q ∈ ancestors p`, then `w ∈ ancestors p`. -/
theorem parent_mem_ancestors_of_child {p w : BiconnectedBridgeTree B}
    {q : BiconnectedBridge.Ord} (h : .child w q ∈ ancestors p) : w ∈ ancestors p := by
  induction p with
  | apex n => cases h
  | base b => cases h
  | child u r ih =>
    rcases h with heq | hmem
    · cases heq
      exact Or.inr (self_mem_ancestors w)
    · exact Or.inr (ih hmem)

/-- A subspace containing the children of each of its vertices and an ultrafilter-large
set of apexes is preconnected. -/
private theorem preconnected_descendants {S : Set (BiconnectedBridgeTree B)}
    (hchild : ∀ {w : BiconnectedBridgeTree B}, w ∈ S → ∀ p, child w p ∈ S)
    (hD : {n : ℕ | apex n ∈ S} ∈ freeU) : PreconnectedSpace S := by
  classical
  let D := {n : ℕ | (apex n : BiconnectedBridgeTree B) ∈ S}
  have visit {V : Set S} (hV : IsClopen V) (w : S) (hw : w ∈ V) :
      {n | ∃ hn : n ∈ D, (⟨apex n, hn⟩ : S) ∈ V} ∈ freeU := by
    let φ (z : keep D) : S := ⟨copy w.val z.val, by
      rcases bridge_cases z.val with hz | ⟨n, hz⟩ | ⟨r, hz⟩
      · rw [hz, copy_neg]; exact w.property
      · rw [hz, copy_topPt]
        exact (show topPt n ∈ keep D by simpa only [← hz] using z.property)
      · rw [hz, copy_ord]; exact hchild w.property r⟩
    have hφ : Continuous φ := ((continuous_copy w.val).comp continuous_subtype_val).subtype_mk _
    have h0 : φ ⟨neg, neg_mem_keep D⟩ = w := Subtype.ext (copy_neg _)
    have h := mem_freeU_of_isClopen (D := D) hD (hV.preimage hφ)
      (show φ ⟨neg, neg_mem_keep D⟩ ∈ V by rwa [h0])
    refine mem_of_superset h ?_
    rintro n ⟨hn, hv⟩
    exact ⟨hn, (show φ ⟨topPt n, hn⟩ = ⟨apex n, hn⟩ from Subtype.ext (copy_topPt _ _)) ▸ hv⟩
  apply preconnectedSpace_iff_clopen.mpr
  intro V hV
  by_contra! hn
  obtain ⟨x, hx⟩ := hn.1
  obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hn.2
  obtain ⟨n, ⟨_, h⟩, ⟨_, h'⟩⟩ := freeU.nonempty_of_mem
    (freeU.inter_mem (visit hV x hx) (visit hV.compl y hy))
  exact h' h

/-- The whole bridge tree is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace (BiconnectedBridgeTree B) := by
  constructor
  rw [isPreconnected_iff_preconnectedSpace]
  apply preconnected_descendants (fun _ _ ↦ trivial)
  exact univ_mem

/-- Every vertex can be avoided by an infinite connected set. -/
theorem not_hasDispersionPoint : ¬HasDispersionPoint (BiconnectedBridgeTree B) := by
  intro hdp
  obtain ⟨p, hp⟩ := hdp.exists_point
  let S : Set (BiconnectedBridgeTree B) := (ancestors p)ᶜ
  have hSsub : S ⊆ ({p}ᶜ : Set (BiconnectedBridgeTree B)) :=
    fun _ hx h ↦ hx (h ▸ self_mem_ancestors p)
  let D := {n : ℕ | (apex n : BiconnectedBridgeTree B) ∈ S}
  have hDfin : Dᶜ.Finite := by
    have he : Dᶜ = apex ⁻¹' ancestors p := by ext n; simp [D, S]
    rw [he]; exact (finite_ancestors p).preimage apex_injective.injOn
  have hSconn : IsPreconnected S := isPreconnected_iff_preconnectedSpace.mpr
    (preconnected_descendants (fun hw _ hx ↦ hw (parent_mem_ancestors_of_child hx))
      (mem_freeU_of_cofinite hDfin))
  have hinf : D.Infinite := Set.infinite_of_finite_compl hDfin
  obtain ⟨n, hn⟩ := hinf.nonempty
  obtain ⟨m, hm, hmn⟩ := (hinf.sdiff (Set.finite_singleton n)).nonempty
  exact hmn (apex_injective (hp S hSsub hSconn hm hn))

/-- The finite row containing an ordinary point. -/
private def rowIndex (v : BiconnectedBridge.Ord) : ℕ :=
  ((eq_neg_or_slice v.val).resolve_left v.property.1).choose

private theorem eq_index_slice (v : BiconnectedBridge.Ord) :
    v.val = slice (rowIndex v) v.val.val.1 := by
  obtain ⟨z, h⟩ := ((eq_neg_or_slice v.val).resolve_left v.property.1).choose_spec
  have hz : v.val.val.1 = z := congrArg (fun x : BiconnectedBridge.Space ↦ x.val.1) h
  rwa [hz]

private theorem ordinary_mem_row (v : BiconnectedBridge.Ord) (i : ℕ) :
    v.val ∈ row i ↔ rowIndex v = i := by
  nth_rw 1 [eq_index_slice v]
  exact UltrafilterNat.ofNat_injective.eq_iff

private theorem ordinary_mem_keep (v : BiconnectedBridge.Ord) (D : Set ℕ) :
    v.val ∈ keep D ↔ rowIndex v ∈ D := by
  nth_rw 1 [eq_index_slice v]
  rfl

private theorem ordinary_coord_ne (v : BiconnectedBridge.Ord) : v.val.val.1 ≠ q := by
  intro he
  exact v.property.2 (rowIndex v) (by rw [topPt, ← he]; exact eq_index_slice v)

/-- On the surviving rows each copy may carry its own continuous map, sharing the prescribed
value at the apex. On the ultrafilter-large set of rows whose ports were deleted, children
inherit the value of their parent. -/
private noncomputable def readNode {T : Type} (D : Set ℕ) (a : ℕ → T) (b : B → T)
    (g : BiconnectedBridgeTree B → ℕ → Z → T) : BiconnectedBridgeTree B → T := by
  classical
  exact fun x ↦ x.rec a b (fun w u t ↦ if rowIndex u ∈ D then t else g w (rowIndex u) u.val.val.1)

private theorem readNode_continuousOn {T : Type} [TopologicalSpace T] {D : Set ℕ}
    (hD : D ∈ freeU) (a : ℕ → T) (b : B → T) (hb : Continuous b)
    (g : BiconnectedBridgeTree B → ℕ → Z → T) (hg : ∀ w n, Continuous (g w n))
    (hq : ∀ w n, g w n q = a n) :
    ContinuousOn (readNode D a b g) (apex '' D)ᶜ := by
  classical
  let f := readNode D a b g
  let S : Set (BiconnectedBridgeTree B) := (apex '' D)ᶜ
  have hopen : IsOpen S := (isClosed_apex_image D).isOpen_compl
  apply (continuousOn_open_iff hopen).mpr
  intro V hV
  apply isOpen_iff.mpr
  refine ⟨(hopen.1.inter (hV.preimage hb) : _), fun w ↦ ?_⟩
  apply ContinuousOn.isOpen_inter_preimage _ (hopen.2 w) hV
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hx' : x ∈ (topPt '' D)ᶜ := by
    rintro ⟨n, hn, rfl⟩
    exact hx ⟨n, hn, (copy_topPt w n).symm⟩
  rw [← lower_union_rows] at hx'
  rcases hx' with hl | hr
  · apply (continuousAt_const (y := f w)).congr_of_eventuallyEq
    filter_upwards [(isOpen_lower hD).mem_nhds hl] with z hz
    rcases bridge_cases z with rfl | ⟨i, rfl⟩ | ⟨u, rfl⟩
    · exact congrArg f (copy_neg w)
    · exact (topPt_notMem_lower D i hz).elim
    · change f (copy w u.val) = f w
      rw [copy_ord]
      simp only [f, readNode, ite_eq_left ((ordinary_mem_keep u D).mp hz.1)]
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hr
    let proj (z : BiconnectedBridge.Space) := z.val.1
    have hpg : Continuous (fun z ↦ g w i (proj z)) :=
      (hg w i).comp (continuous_fst.comp continuous_subtype_val)
    apply hpg.continuousAt.congr_of_eventuallyEq
    filter_upwards [(isClopen_row i).isOpen.mem_nhds hxi] with z hz
    rcases bridge_cases z with rfl | ⟨k, rfl⟩ | ⟨u, rfl⟩
    · exact (neg_notMem_row i hz).elim
    · obtain rfl := (topPt_mem_row k i).mp hz
      change f (copy w (topPt k)) = g w k q
      rw [copy_topPt]
      exact (hq w k).symm
    · change f (copy w u.val) = g w i u.val.val.1
      rw [copy_ord]
      simp only [f, readNode, (ordinary_mem_row u i).mp hz, ite_eq_right hi]

/-- A chosen row of a chosen copy distinguishes each of its ordinary children from all
other vertices of at most the same depth, by a map into the totally disconnected fan. -/
private theorem child_contradiction {D : Set ℕ} (hD : D ∈ freeU)
    {C : Set (BiconnectedBridgeTree B)} (hsub : C ⊆ (apex '' D)ᶜ) (hc : IsPreconnected C)
    {w₀ v : BiconnectedBridgeTree B} {u₀ : BiconnectedBridge.Ord}
    (hu : child w₀ u₀ ∈ C) (hv : v ∈ C) (hd : v.depth ≤ (child w₀ u₀).depth)
    (hne : child w₀ u₀ ≠ v) : False := by
  classical
  let i := rowIndex u₀
  let D' : Set ℕ := D \ {i}
  have hD' : D' ∈ freeU :=
    freeU.inter_mem hD (mem_freeU_of_cofinite (s := ({i} : Set ℕ)ᶜ) (by simp))
  let g (w : BiconnectedBridgeTree B) (n : ℕ) (z : Z) := if w = w₀ ∧ n = i then z else q
  let f := readNode D' (fun _ ↦ q) (fun _ : B ↦ q) g
  have hcont : ContinuousOn f (apex '' D')ᶜ :=
    readNode_continuousOn hD' _ _ continuous_const g
      (fun w n ↦ by
        by_cases h : w = w₀ ∧ n = i
        · simp only [g, ite_eq_left h]
          exact ⟨fun _ hV ↦ hV⟩
        · simpa only [g, ite_eq_right h] using (continuous_const : Continuous (fun _ : Z ↦ q)))
      (fun _ _ ↦ by simp [g])
  have step (w : BiconnectedBridgeTree B) (r : BiconnectedBridge.Ord) :
      f (child w r) = if rowIndex r ∈ D' then f w else g w (rowIndex r) r.val.val.1 := by
    by_cases h : rowIndex r ∈ D' <;> simp [f, readNode, h]
  have hsmall (u : BiconnectedBridgeTree B) (hd' : u.depth ≤ w₀.depth) : f u = q := by
    induction u with
    | base _ | apex _ => rfl
    | child w r ih =>
      have hlt : w.depth < w₀.depth := hd'
      have hne' : w ≠ w₀ := fun h ↦ (Nat.lt_irrefl _) (h ▸ hlt)
      rw [step]
      simp [g, hne', ih hlt.le]
  have hval : f (child w₀ u₀) = u₀.val.val.1 := by simp [f, readNode, D', i, g]
  have hs : C ⊆ (apex '' D')ᶜ := hsub.trans (compl_subset_compl.mpr (image_mono sdiff_subset))
  have he : f v = u₀.val.val.1 :=
    ((hc.image f (hcont.mono hs)).subsingleton (mem_image_of_mem f hv)
      (mem_image_of_mem f hu)).trans hval
  cases v with
  | base _ | apex _ => exact ordinary_coord_ne u₀ he.symm
  | child w r =>
    have hle : w.depth ≤ w₀.depth := Nat.le_of_succ_le_succ hd
    rw [step] at he
    rw [hsmall _ hle] at he
    by_cases h : rowIndex r ∈ D'
    · exact ordinary_coord_ne u₀ (by simpa only [ite_eq_left h] using he.symm)
    rw [ite_eq_right h] at he
    by_cases heq : w = w₀ ∧ rowIndex r = i
    · obtain ⟨rfl, hr⟩ := heq
      have hz : r.val.val.1 = u₀.val.val.1 := by simpa only [g, hr, and_self, ite_true] using he
      have hru : r = u₀ := Subtype.ext ((eq_index_slice r).trans
        (by rw [hr, hz]; exact (eq_index_slice u₀).symm))
      exact hne (congrArg (child w) hru.symm)
    · exact ordinary_coord_ne u₀ (by simpa only [g, ite_eq_right heq] using he.symm)

/-- Removing an ultrafilter-large set of apexes leaves a totally disconnected space. -/
theorem isTotallyDisconnected_compl_apex [TotallyDisconnectedSpace B]
    {D : Set ℕ} (hD : D ∈ freeU) :
    IsTotallyDisconnected (apex '' D : Set (BiconnectedBridgeTree B))ᶜ := by
  classical
  intro C hsub hc x hx y hy
  by_contra hne
  have nonbase {u v : BiconnectedBridgeTree B} (hu : u ∈ C) (hv : v ∈ C)
      (hne' : u ≠ v) (hd : v.depth ≤ u.depth) (hn : ∀ b, u ≠ base b) : False := by
    cases u with
    | base b => exact hn b rfl
    | child w r => exact child_contradiction hD hsub hc hu hv hd hne'
    | apex m =>
      let a (n : ℕ) := decide (m = n)
      let f := readNode D a (fun _ : B ↦ false) (fun _ n _ ↦ a n)
      have hf : ContinuousOn f (apex '' D)ᶜ :=
        readNode_continuousOn hD _ _ continuous_const _ (fun _ _ ↦ continuous_const) (fun _ _ ↦ rfl)
      have he : f (apex m) = f v :=
        (hc.image f (hf.mono hsub)).subsingleton (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)
      cases v with
      | base _ => simp [f, readNode, a] at he
      | apex k =>
        have hmk : m = k := by simpa [f, readNode, a] using he
        exact hne' (congrArg apex hmk)
      | child w r => simp [depth] at hd
  have hC_base : C ⊆ range (base (B := B)) := by
    intro z hzC
    by_contra hznot
    have hnonb : ∀ b : B, z ≠ .base b := fun b hb ↦ hznot ⟨b, hb.symm⟩
    have ⟨w, hwC, hzw⟩ : ∃ w ∈ C, z ≠ w := by
      by_cases hzx : z = x
      · exact ⟨y, hy, hzx ▸ hne⟩
      · exact ⟨x, hx, hzx⟩
    by_cases hle : w.depth ≤ z.depth
    · exact nonbase hzC hwC hzw hle hnonb
    · have hwnonb : ∀ b : B, w ≠ .base b := by
        rintro b rfl; simp [depth] at hle
      exact nonbase hwC hzC hzw.symm (Nat.le_of_not_ge hle) hwnonb
  obtain ⟨bx, rfl⟩ := hC_base hx
  obtain ⟨by_, rfl⟩ := hC_base hy
  have hpre : IsPreconnected (base ⁻¹' C) := by
    rw [← isClosedEmbedding_base.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset hC_base]
    exact hc
  have hbxby : bx = by_ :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hpre hx hy
  exact hne (congrArg base hbxby)

/-- `BiconnectedBridgeTree B` is biconnected whenever `B` is totally disconnected. -/
theorem biconnectedSpace [TotallyDisconnectedSpace B] :
    BiconnectedSpace (BiconnectedBridgeTree B) := by
  let : PreconnectedSpace (BiconnectedBridgeTree B) := preconnectedSpace
  refine ⟨fun S T hS hT hdisj _ ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hSn, hTn⟩
  have hmemU {P : Set (BiconnectedBridgeTree B)} (hP : IsPreconnected P)
      (hPn : ¬P.Subsingleton) : {n : ℕ | .apex n ∈ P} ∈ freeU := by
    by_contra hnotmem
    have hcompl : {n : ℕ | .apex n ∉ P} ∈ freeU := by
      have := (Ultrafilter.mem_or_compl_mem freeU {n : ℕ | .apex n ∈ P}).resolve_left hnotmem
      exact this
    have hPsub : P ⊆ (apex '' {n : ℕ | .apex n ∉ P} : Set (BiconnectedBridgeTree B))ᶜ := by
      rintro z hz ⟨n, hn, rfl⟩
      exact hn hz
    exact hPn (isTotallyDisconnected_compl_apex hcompl P hPsub hP)
  have hSU : {n : ℕ | .apex n ∈ S} ∈ freeU := hmemU hS hSn.not_subsingleton
  have hTU : {n : ℕ | .apex n ∈ T} ∈ freeU := hmemU hT hTn.not_subsingleton
  obtain ⟨n, hnS, hnT⟩ := freeU.nonempty_of_mem (freeU.inter_mem hSU hTU)
  exact disjoint_left.mp hdisj hnS hnT

end TopologyByExample.BiconnectedBridgeTree
