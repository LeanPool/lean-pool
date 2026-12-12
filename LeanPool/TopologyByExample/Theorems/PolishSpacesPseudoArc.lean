/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.IntermediateValue
public import LeanPool.TopologyByExample.Spaces.PseudoArc
public import LeanPool.TopologyByExample.Theorems.Composants
public import LeanPool.TopologyByExample.Theorems.CountableDispersionSet
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# Polish study properties of the pseudo-arc

This file establishes the remaining Polish-space invariants for the constructed pseudo-arc
`TopologyByExample.PseudoArcConstruction.Space`:

* `pseudoArc_indecomposable`: the pseudo-arc is an indecomposable continuum.
* `pseudoArc_not_hasCountableDispersionSet`: the pseudo-arc has no countable dispersion set
  (every countable union of composants is meagre, leaving an intact dense composant in the
  complement of any countable set).
* `pseudoArc_homeomorph_of_not_mem_composant`: any two pairs of points in distinct composants of
  the pseudo-arc are equivalent under an autohomeomorphism (which in particular swaps any two
  points in distinct composants).
* `pseudoArc_homogeneous`: Bing's homogeneity theorem (1948/1951) proved via unfolding of taut
  chains, automatic crookedness of fine chains, universal N-fold decomposition of finite chain
  patterns, and a zero-error back-and-forth Cantor intersection construction.
* `pseudoArc_not_rigid`: the pseudo-arc is not rigid (as a nontrivial homogeneous space).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace Function
open TopologyByExample.PseudoArcChains

namespace TopologyByExample.PolishSpaces

/-! ### 1. Indecomposability and failure of countable dispersion sets -/

/-- The constructed pseudo-arc is an indecomposable continuum. -/
theorem pseudoArc_indecomposable :
    IndecomposableSpace PseudoArcConstruction.Space := by
  intro A B hAc hA hBc hB hcov
  have hS : IsPreconnected PseudoArcConstruction.carrier :=
    PseudoArcConstruction.isConnected_carrier.isPreconnected
  have himg : PseudoArcConstruction.carrier =
      (Subtype.val '' A) ∪ (Subtype.val '' B) := by
    rw [← image_union, hcov, image_univ, Subtype.range_coe]
  have h := PseudoArcConstruction.hereditarily_indecomposable hS Subset.rfl
    (hAc.image continuous_subtype_val) (hA.image _ continuous_subtype_val.continuousOn)
    (hBc.image continuous_subtype_val) (hB.image _ continuous_subtype_val.continuousOn) himg
  rcases h with hAeq | hBeq
  · left
    ext x
    simp only [mem_univ, iff_true]
    have hx : x.val ∈ Subtype.val '' A := hAeq ▸ x.property
    obtain ⟨y, hyA, hyx⟩ := hx
    exact (Subtype.val_injective hyx) ▸ hyA
  · right
    ext x
    simp only [mem_univ, iff_true]
    have hx : x.val ∈ Subtype.val '' B := hBeq ▸ x.property
    obtain ⟨y, hyB, hyx⟩ := hx
    exact (Subtype.val_injective hyx) ▸ hyB

/-- The pseudo-arc has no countable dispersion set: deleting a countable set leaves a dense
composant intact, which contains nondegenerate proper subcontinua. -/
theorem pseudoArc_not_hasCountableDispersionSet :
    ¬HasCountableDispersionSet PseudoArcConstruction.Space := by
  rintro ⟨D, hDc, hDtd⟩
  have hInd : IndecomposableSpace PseudoArcConstruction.Space := pseudoArc_indecomposable
  have hmeagre : IsMeagre (⋃ d ∈ D, composant d) := by
    have _ : Countable D := hDc.to_subtype
    have heq : (⋃ d ∈ D, composant d) = ⋃ d : D, composant d.val := by
      ext z; simp
    rw [heq]
    refine isMeagre_iUnion fun d ↦ ?_
    rw [composant_eq_iUnion]
    refine isMeagre_iUnion fun U ↦ IsNowhereDense.isMeagre ?_
    exact hInd.isNowhereDense (isCompact_composantPiece d.val U)
      isPreconnected_connectedComponentIn (composantPiece_ne_univ d.val U)
  have hnot_univ : (⋃ d ∈ D, composant d) ≠ univ := fun huniv ↦
    not_isMeagre_of_isOpen isOpen_univ univ_nonempty (huniv ▸ hmeagre)
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 hnot_univ
  have hdisj : Disjoint (composant x) D := by
    refine Set.disjoint_left.2 fun z hzx hzD ↦ hx ?_
    exact mem_iUnion₂.2 ⟨z, hzD, mem_composant_symm hzx⟩
  have hdense : Dense (composant x) := dense_composant x
  obtain ⟨w, hwx⟩ := exists_ne x
  obtain ⟨y, hyU, hyc⟩ := hdense.inter_open_nonempty ({x}ᶜ : Set PseudoArcConstruction.Space)
    isClosed_singleton.isOpen_compl ⟨w, hwx⟩
  have hyx : y ≠ x := hyU
  obtain ⟨K, hKc, hKconn, hKp, hxK, hyK⟩ := hyc
  have hKsub : K ⊆ Dᶜ := fun z hzK hzD ↦
    Set.disjoint_left.1 hdisj ⟨K, hKc, hKconn, hKp, hxK, hzK⟩ hzD
  exact hyx (hDtd K hKsub hKconn hyK hxK)

/-! ### 2. Taut covering chains and topological helpers -/

/-- A taut open chain covering a topological space `X`: non-adjacent links have disjoint
closures. -/
private structure TautCoverChain (X : Type*) [TopologicalSpace X] extends OpenChain X where
  /-- The chain covers the whole space. -/
  cover : (univ : Set X) ⊆ toOpenChain.support
  /-- Non-adjacent links have disjoint closures. -/
  taut : ∀ i j : Fin length, (closure (link i) ∩ closure (link j)).Nonempty →
    i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1

/-- Every point lies in some link of a taut covering chain. -/
private theorem TautCoverChain.exists_mem {X : Type*} [TopologicalSpace X]
    (C : TautCoverChain X) (x : X) : ∃ i : Fin C.length, x ∈ C.link i :=
  mem_iUnion.mp (C.cover (mem_univ x))

/-- Reversing the indexing of a taut covering chain preserves tautness and mesh. -/
private def TautCoverChain.rev {X : Type*} [TopologicalSpace X]
    (C : TautCoverChain X) : TautCoverChain X where
  length := C.length
  length_pos := C.length_pos
  link i := C.link ⟨C.length - 1 - i.val, by omega⟩
  isOpen_link i := C.isOpen_link _
  inter_nonempty i j := by
    rw [C.inter_nonempty]
    dsimp only
    have hi := i.isLt
    have hj := j.isLt
    omega
  cover x _ := by
    obtain ⟨i, hi⟩ := C.exists_mem x
    have hiLt : i.val < C.length := i.isLt
    have hpos : 0 < C.length := C.length_pos
    refine mem_iUnion.mpr ⟨⟨C.length - 1 - i.val, by dsimp only; omega⟩, ?_⟩
    have hidx : C.length - 1 - (C.length - 1 - i.val) = i.val := by omega
    simpa [hidx] using hi
  taut i j hij := by
    have h := C.taut ⟨C.length - 1 - i.val, by omega⟩ ⟨C.length - 1 - j.val, by omega⟩ hij
    dsimp only at h
    have hi := i.isLt
    have hj := j.isLt
    omega

/-- Reversing preserves the mesh bound. -/
private theorem TautCoverChain.rev_hasMesh {X : Type*} [MetricSpace X]
    {C : TautCoverChain X} {ε : ℝ} (h : C.HasMesh ε) : C.rev.HasMesh ε := by
  intro i
  have hi : i.val < C.length := i.isLt
  exact h ⟨C.length - 1 - i.val, by omega⟩

/-- Restricting `(stage n).chain` to `PseudoArcConstruction.Space` yields a taut covering chain. -/
private def stageChain (n : ℕ) : TautCoverChain PseudoArcConstruction.Space := by
  let S := PseudoArcConstruction.stage n
  let P := PseudoArcConstruction.Space
  have hcov : PseudoArcConstruction.carrier ⊆ S.chain.support := iInter_subset _ n
  have h0 : (0, 0) ∈ S.chain.link ⟨0, S.chain.length_pos⟩ := by
    have hδ : 0 < 1 / (S.intervals : ℝ) := by have := S.intervals_pos; positivity
    refine ⟨(0, 0), ?_, S.chart_zero⟩
    simpa [PseudoArcConstruction.ChartChain.chain, rectangleChain] using
      center_mem_rectangleLink hδ S.height_pos 0
  have h1 : (1, 0) ∈ S.chain.link ⟨S.intervals, Nat.lt_succ_self _⟩ := by
    have hN : (S.intervals : ℝ) ≠ 0 := by exact_mod_cast S.intervals_pos.ne'
    refine ⟨(1, 0), ?_, S.chart_one⟩
    have hc := center_mem_rectangleLink
      (show 0 < 1 / (S.intervals : ℝ) by have := S.intervals_pos; positivity)
      S.height_pos S.intervals
    rw [one_div_mul_cancel hN] at hc
    exact hc
  have hlen : S.chain.length = S.intervals + 1 := rfl
  refine
    { length := S.chain.length
      length_pos := S.chain.length_pos
      link := fun i ↦ Subtype.val ⁻¹' S.chain.link i
      isOpen_link := fun i ↦ (S.chain.isOpen_link i).preimage continuous_subtype_val
      inter_nonempty := fun i j ↦ ?_
      cover := fun x _ ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov x.property)
        exact mem_iUnion.mpr ⟨i, hi⟩
      taut := fun i j hij ↦ ?_ }
  · constructor
    · rintro ⟨x, hxi, hxj⟩
      exact (S.chain.inter_nonempty i j).mp ⟨x.val, hxi, hxj⟩
    · rintro ⟨hij, hji⟩
      by_cases heq : i = j
      · subst heq
        have hmeet := S.chain.inter_nonempty_of_between
          PseudoArcConstruction.isConnected_carrier.isPreconnected hcov
          (i := ⟨0, S.chain.length_pos⟩) (k := i) (j := ⟨S.intervals, by rw [hlen]; omega⟩)
          (Nat.zero_le _) (by change i.val ≤ S.intervals; have := i.isLt; omega)
          ⟨(0, 0), PseudoArcConstruction.zero_mem_carrier, h0⟩
          ⟨(1, 0), PseudoArcConstruction.one_mem_carrier, h1⟩
        obtain ⟨z, hzC, hzi⟩ := hmeet
        exact ⟨⟨z, hzC⟩, hzi, hzi⟩
      · -- Adjacent distinct links: connectedness of the carrier forces an overlap on the carrier.
        suffices hstep : ∀ k : ℕ, (hk : k + 1 < S.chain.length) →
            ((Subtype.val ⁻¹' S.chain.link ⟨k, by omega⟩ : Set P) ∩
              Subtype.val ⁻¹' S.chain.link ⟨k + 1, hk⟩).Nonempty by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
          · have hj' : j = ⟨i.val + 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
            rw [hj']
            exact hstep i.val (by omega)
          · have hi' : i = ⟨j.val + 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
            rw [hi', inter_comm]
            exact hstep j.val (by omega)
        intro k hk
        by_contra hempty
        let L : Set (ℝ × ℝ) := ⋃ a : Fin S.chain.length, ⋃ (_ : a.val ≤ k), S.chain.link a
        let R : Set (ℝ × ℝ) := ⋃ a : Fin S.chain.length, ⋃ (_ : k + 1 ≤ a.val), S.chain.link a
        have hL : IsOpen L := isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ S.chain.isOpen_link a
        have hR : IsOpen R := isOpen_iUnion fun a ↦ isOpen_iUnion fun _ ↦ S.chain.isOpen_link a
        have hcov' : PseudoArcConstruction.carrier ⊆ L ∪ R := fun z hz ↦ by
          obtain ⟨a, ha⟩ := mem_iUnion.mp (hcov hz)
          by_cases hak : a.val ≤ k
          · exact Or.inl (mem_iUnion₂.mpr ⟨a, hak, ha⟩)
          · exact Or.inr (mem_iUnion₂.mpr ⟨a, by omega, ha⟩)
        have hLne : (PseudoArcConstruction.carrier ∩ L).Nonempty :=
          ⟨(0, 0), PseudoArcConstruction.zero_mem_carrier,
            mem_iUnion₂.mpr ⟨⟨0, S.chain.length_pos⟩, Nat.zero_le k, h0⟩⟩
        have hRne : (PseudoArcConstruction.carrier ∩ R).Nonempty :=
          ⟨(1, 0), PseudoArcConstruction.one_mem_carrier,
            mem_iUnion₂.mpr ⟨⟨S.intervals, by rw [hlen]; omega⟩,
              show k + 1 ≤ S.intervals by rw [hlen] at hk; omega, h1⟩⟩
        obtain ⟨z, hzC, hzL, hzR⟩ :=
          PseudoArcConstruction.isConnected_carrier.isPreconnected L R hL hR hcov' hLne hRne
        obtain ⟨a, hak, hza⟩ := mem_iUnion₂.mp hzL
        obtain ⟨b, hkb, hzb⟩ := mem_iUnion₂.mp hzR
        have hab := (S.chain.inter_nonempty a b).mp ⟨z, hza, hzb⟩
        have ha : a = ⟨k, by omega⟩ := by apply Fin.ext; dsimp only; omega
        have hb : b = ⟨k + 1, hk⟩ := by apply Fin.ext; dsimp only; omega
        exact hempty ⟨⟨z, hzC⟩, ha ▸ hza, hb ▸ hzb⟩
  · rcases hij with ⟨x, hxi, hxj⟩
    have hxi' : x.val ∈ closure (S.chain.link i) :=
      (continuous_subtype_val.closure_preimage_subset _) hxi
    have hxj' : x.val ∈ closure (S.chain.link j) :=
      (continuous_subtype_val.closure_preimage_subset _) hxj
    have hδ : 0 < 1 / (S.intervals : ℝ) := by have := S.intervals_pos; positivity
    change x.val ∈ closure (S.chart '' rectangleLink (1 / (S.intervals : ℝ)) S.height i.val) at hxi'
    change x.val ∈ closure (S.chart '' rectangleLink (1 / (S.intervals : ℝ)) S.height j.val) at hxj'
    rw [← S.chart.image_closure, closure_rectangleLink hδ S.height_pos] at hxi' hxj'
    obtain ⟨u, hu, hux⟩ := hxi'
    obtain ⟨v, hv, hvx⟩ := hxj'
    have huv : u = v := S.chart.injective (hux.trans hvx.symm)
    subst huv
    constructor
    · by_contra! h
      have hle : (j.val : ℝ) + 2 ≤ i.val := by exact_mod_cast h
      have hmul := mul_le_mul_of_nonneg_left hle hδ.le
      nlinarith [hu.1.1, hv.1.2]
    · by_contra! h
      have hle : (i.val : ℝ) + 2 ≤ j.val := by exact_mod_cast h
      have hmul := mul_le_mul_of_nonneg_left hle hδ.le
      nlinarith [hv.1.1, hu.1.2]

/-- Arbitrarily fine taut covering chains exist on the pseudo-arc. -/
private theorem exists_stageChain_hasMesh {ε : ℝ} (hε : 0 < ε) :
    ∃ C : TautCoverChain PseudoArcConstruction.Space, C.HasMesh ε := by
  obtain ⟨n, hn⟩ := PseudoArcConstruction.exists_metricCrooked hε
  refine ⟨stageChain n, fun i x hx y hy ↦ hn.hasMesh i x.val hx y.val hy⟩

/-- Šura-Bura separation in a compact Hausdorff space: if a connected component of a closed set `F`
lies inside an open set `U`, then `F` splits into disjoint closed sets `H₁ ∪ H₂` with the component
inside `H₁ ⊆ U`. -/
private theorem exists_clopen_separation_of_component_subset {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {F U : Set X} (hFc : IsClosed F) (hUo : IsOpen U)
    {x : X} (hxF : x ∈ F) (hsub : connectedComponentIn F x ⊆ U) :
    ∃ H₁ H₂ : Set X, IsClosed H₁ ∧ IsClosed H₂ ∧ Disjoint H₁ H₂ ∧
      H₁ ∪ H₂ = F ∧ connectedComponentIn F x ⊆ H₁ ∧ H₁ ⊆ U := by
  have _ : CompactSpace F := isCompact_iff_compactSpace.mp hFc.isCompact
  let T : Set F := (↑) ⁻¹' Uᶜ
  have hTc : IsClosed T := hUo.isClosed_compl.preimage continuous_subtype_val
  let ι := {s : Set F // IsClopen s ∧ (⟨x, hxF⟩ : F) ∈ s}
  have hdisj : Disjoint T (⋂ s : ι, s.val) := by
    rw [← connectedComponent_eq_iInter_isClopen, Set.disjoint_left]
    intro z hzT hzK
    have hz : (z : X) ∈ connectedComponentIn F x := by
      rw [connectedComponentIn_eq_image hxF]
      exact mem_image_of_mem _ hzK
    exact hzT (hsub hz)
  obtain ⟨u, hu⟩ := hTc.isCompact.elim_finite_subfamily_closed (fun s : ι ↦ s.val)
    (fun s ↦ s.property.1.isClosed) hdisj
  let W : Set F := ⋂ s ∈ u, s.val
  have hWcl : IsClopen W := isClopen_biInter_finset fun s _ ↦ s.property.1
  have hxW : (⟨x, hxF⟩ : F) ∈ W := mem_iInter₂.mpr fun s _ ↦ s.property.2
  refine ⟨Subtype.val '' W, Subtype.val '' Wᶜ,
    (hWcl.isClosed.isCompact.image continuous_subtype_val).isClosed,
    (hWcl.compl.isClosed.isCompact.image continuous_subtype_val).isClosed,
    disjoint_image_of_injective Subtype.val_injective disjoint_compl_right, ?_, ?_, ?_⟩
  · rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
  · intro y hy
    rw [connectedComponentIn_eq_image hxF] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨z, mem_iInter₂.mpr fun s _ ↦ ?_, rfl⟩
    exact (s.property.1.connectedComponent_subset s.property.2) hz
  · rintro _ ⟨z, hzW, rfl⟩
    by_contra hzU
    exact hu.notMem_of_mem_left hzU hzW

/-- In a compact metric space, if `x, y ∈ F` (with `F` closed) can be joined by `δ`-chains in `F`
for every `δ > 0`, then `y` belongs to the connected component of `x` in `F`. -/
private theorem mem_connectedComponentIn_of_chains {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : Set X} (hFc : IsClosed F) {x y : X} (hxF : x ∈ F) (hyF : y ∈ F)
    (hchain : ∀ δ > 0, ∃ (m : ℕ) (f : Fin (m + 1) → X),
      (∀ i, f i ∈ F) ∧ f 0 = x ∧ f ⟨m, Nat.lt_succ_self m⟩ = y ∧
      ∀ (i : ℕ) (hi : i < m), dist (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩) < δ) :
    y ∈ connectedComponentIn F x := by
  by_contra hnot
  have hsub : connectedComponentIn F x ⊆ ({y}ᶜ : Set X) := fun z hz hzy ↦ hnot (hzy ▸ hz)
  obtain ⟨H₁, H₂, hH₁c, hH₂c, hdisj, hunion, hcomp, hH₁sub⟩ :=
    exists_clopen_separation_of_component_subset hFc isClosed_singleton.isOpen_compl hxF hsub
  have hxH₁ : x ∈ H₁ := hcomp (mem_connectedComponentIn hxF)
  have hyH₂ : y ∈ H₂ := by
    have hy : y ∈ H₁ ∪ H₂ := hunion.symm ▸ hyF
    exact hy.resolve_left fun hyH₁ ↦ hH₁sub hyH₁ rfl
  obtain ⟨δ, hδ, hthick⟩ := hdisj.exists_thickenings hH₁c.isCompact hH₂c
  obtain ⟨m, f, hfF, hf0, hfm, hstep⟩ := hchain δ hδ
  have hall : ∀ k : ℕ, (hk : k ≤ m) → f ⟨k, by omega⟩ ∈ H₁ := by
    intro k hk
    induction k with
    | zero => simpa [hf0] using hxH₁
    | succ k ih =>
      have hk' : k < m := by omega
      have hfk : f ⟨k, by omega⟩ ∈ H₁ := ih (by omega)
      have hfk1 : f ⟨k + 1, by omega⟩ ∈ H₁ ∪ H₂ := hunion.symm ▸ hfF _
      refine hfk1.resolve_right fun hH₂ ↦ ?_
      have hmem : f ⟨k + 1, by omega⟩ ∈ Metric.thickening δ H₁ :=
        Metric.mem_thickening_iff.mpr ⟨f ⟨k, by omega⟩, hfk, by
          rw [dist_comm]; exact hstep k hk'⟩
      exact hthick.notMem_of_mem_left hmem (Metric.self_subset_thickening hδ H₂ hH₂)
  exact hdisj.notMem_of_mem_left (hfm ▸ hall m le_rfl) hyH₂

/-- A finite 1-Lipschitz walk between `Fin` types. -/
private def IsWalk {M N : ℕ} (f : Fin M → Fin N) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < M),
    (f ⟨i, by omega⟩).val ≤ (f ⟨i + 1, hi⟩).val + 1 ∧
    (f ⟨i + 1, hi⟩).val ≤ (f ⟨i, by omega⟩).val + 1

/-- Any two adjacent indices under a walk differ by at most `1`. -/
private theorem IsWalk.adj {M N : ℕ} {f : Fin M → Fin N} (hf : IsWalk f)
    {i j : Fin M} (hij : i.val ≤ j.val + 1) (hji : j.val ≤ i.val + 1) :
    (f i).val ≤ (f j).val + 1 ∧ (f j).val ≤ (f i).val + 1 := by
  by_cases heq : i = j
  · subst heq; omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
  · have hj : j = ⟨i.val + 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
    rw [hj]
    exact hf i.val (by omega)
  · have hi : i = ⟨j.val + 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
    rw [hi]
    have h := hf j.val (by omega)
    exact ⟨h.2, h.1⟩

/-- Discrete intermediate value theorem for 1-Lipschitz walks (upward). -/
private theorem IsWalk.intermediate_up {M N : ℕ} {f : Fin M → Fin N} (hf : IsWalk f)
    {a b : Fin M} (hab : a ≤ b) {z : ℕ} (ha : (f a).val ≤ z) (hb : z ≤ (f b).val) :
    ∃ c : Fin M, a ≤ c ∧ c ≤ b ∧ (f c).val = z := by
  suffices ∀ (k : ℕ) (hk : k < M), a.val ≤ k → z ≤ (f ⟨k, hk⟩).val →
      ∃ c : Fin M, a ≤ c ∧ c ≤ ⟨k, hk⟩ ∧ (f c).val = z by
    exact this b.val b.isLt hab hb
  intro k hk hak hzk
  induction k, hak using Nat.le_induction with
  | base =>
    refine ⟨a, le_rfl, le_rfl, ?_⟩
    have hfa : (f ⟨a.val, hk⟩).val = (f a).val := rfl
    omega
  | succ k hak ih =>
    have hk' : k < M := by omega
    by_cases hzk' : z ≤ (f ⟨k, hk'⟩).val
    · obtain ⟨c, hac, hck, hcz⟩ := ih hk' hzk'
      exact ⟨c, hac, le_trans hck (show (⟨k, hk'⟩ : Fin M) ≤ ⟨k + 1, hk⟩ from Nat.le_succ k), hcz⟩
    · have hs := (hf k hk).2
      exact ⟨⟨k + 1, hk⟩, show a.val ≤ k + 1 by omega, le_rfl, by omega⟩

/-- Discrete intermediate value theorem for 1-Lipschitz walks (downward). -/
private theorem IsWalk.intermediate_down {M N : ℕ} {f : Fin M → Fin N} (hf : IsWalk f)
    {a b : Fin M} (hab : a ≤ b) {z : ℕ} (ha : z ≤ (f a).val) (hb : (f b).val ≤ z) :
    ∃ c : Fin M, a ≤ c ∧ c ≤ b ∧ (f c).val = z := by
  suffices ∀ (k : ℕ) (hk : k < M), a.val ≤ k → (f ⟨k, hk⟩).val ≤ z →
      ∃ c : Fin M, a ≤ c ∧ c ≤ ⟨k, hk⟩ ∧ (f c).val = z by
    exact this b.val b.isLt hab hb
  intro k hk hak hzk
  induction k, hak using Nat.le_induction with
  | base =>
    refine ⟨a, le_rfl, le_rfl, ?_⟩
    have hfa : (f ⟨a.val, hk⟩).val = (f a).val := rfl
    omega
  | succ k hak ih =>
    have hk' : k < M := by omega
    by_cases hzk' : (f ⟨k, hk'⟩).val ≤ z
    · obtain ⟨c, hac, hck, hcz⟩ := ih hk' hzk'
      exact ⟨c, hac, le_trans hck (show (⟨k, hk'⟩ : Fin M) ≤ ⟨k + 1, hk⟩ from Nat.le_succ k), hcz⟩
    · have hs := (hf k hk).1
      exact ⟨⟨k + 1, hk⟩, show a.val ≤ k + 1 by omega, le_rfl, by omega⟩

/-- Composition of 1-Lipschitz walks is a 1-Lipschitz walk. -/
private theorem IsWalk.comp {L M N : ℕ} {g : Fin M → Fin N} {f : Fin L → Fin M}
    (hg : IsWalk g) (hf : IsWalk f) : IsWalk (g ∘ f) := fun i hi ↦ by
  have h := hf i hi
  exact hg.adj h.1 h.2

/-- Consolidating a taut covering chain along a surjective 1-Lipschitz walk yields a taut covering
chain. -/
private def TautCoverChain.consolidate {X : Type*} [TopologicalSpace X]
    (E : TautCoverChain X) {M : ℕ} (hM : 0 < M)
    (ψ : Fin E.length → Fin M) (hwalk : IsWalk ψ) (hsurj : Surjective ψ) :
    TautCoverChain X where
  length := M
  length_pos := hM
  link j := ⋃ (t : Fin E.length), ⋃ (_ : ψ t = j), E.link t
  isOpen_link j := isOpen_iUnion fun t ↦ isOpen_iUnion fun _ ↦ E.isOpen_link t
  inter_nonempty i j := by
    constructor
    · rintro ⟨x, hxi, hxj⟩
      obtain ⟨t₁, ht₁, hx₁⟩ := mem_iUnion₂.mp hxi
      obtain ⟨t₂, ht₂, hx₂⟩ := mem_iUnion₂.mp hxj
      have h12 := (E.inter_nonempty t₁ t₂).mp ⟨x, hx₁, hx₂⟩
      simpa [ht₁, ht₂] using hwalk.adj h12.1 h12.2
    · rintro ⟨hij, hji⟩
      by_cases heq : i = j
      · subst heq
        obtain ⟨t, ht⟩ := hsurj i
        obtain ⟨x, hx⟩ := E.nonempty_link t
        exact ⟨x, mem_iUnion₂.mpr ⟨t, ht, hx⟩, mem_iUnion₂.mpr ⟨t, ht, hx⟩⟩
      · obtain ⟨t₁, ht₁⟩ := hsurj i
        obtain ⟨t₂, ht₂⟩ := hsurj j
        suffices ∃ t : ℕ, ∃ ht : t + 1 < E.length,
            (ψ ⟨t, by omega⟩ = i ∧ ψ ⟨t + 1, ht⟩ = j) ∨
            (ψ ⟨t, by omega⟩ = j ∧ ψ ⟨t + 1, ht⟩ = i) by
          obtain ⟨t, ht, hcase⟩ := this
          obtain ⟨x, hx1, hx2⟩ := (E.inter_nonempty ⟨t, by omega⟩ ⟨t + 1, ht⟩).mpr
            ⟨by simp; omega, by simp⟩
          rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨x, mem_iUnion₂.mpr ⟨⟨t, by omega⟩, h1, hx1⟩,
              mem_iUnion₂.mpr ⟨⟨t + 1, ht⟩, h2, hx2⟩⟩
          · exact ⟨x, mem_iUnion₂.mpr ⟨⟨t + 1, ht⟩, h2, hx2⟩,
              mem_iUnion₂.mpr ⟨⟨t, by omega⟩, h1, hx1⟩⟩
        have hstep : ∀ (a b : Fin E.length) (hab : a ≤ b) (p q : Fin M),
            ψ a = p → ψ b = q → (p = i ∧ q = j ∨ p = j ∧ q = i) →
            ∃ t : ℕ, ∃ ht : t + 1 < E.length,
              (ψ ⟨t, by omega⟩ = i ∧ ψ ⟨t + 1, ht⟩ = j) ∨
              (ψ ⟨t, by omega⟩ = j ∧ ψ ⟨t + 1, ht⟩ = i) := by
          intro a b hab p q hpa hqb hpq
          -- Take the last index in [a, b] where ψ takes value p, then the next must take value q.
          let S : Finset (Fin E.length) := Finset.univ.filter (fun t ↦ a ≤ t ∧ t ≤ b ∧ ψ t = p)
          have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab, hpa⟩
          let t₀ := S.max' ⟨a, haS⟩
          have ht₀S := Finset.max'_mem S ⟨a, haS⟩
          obtain ⟨_, hat₀, ht₀b, hψt₀⟩ := Finset.mem_filter.mp ht₀S
          have ht₀ne : t₀ ≠ b := fun he ↦ by
            have h1 : p = q := hψt₀.symm.trans (by rw [show S.max' ⟨a, haS⟩ = b from he]; exact hqb)
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact heq h1
            · exact heq h1.symm
          have ht₀lt_b : t₀.val < b.val := lt_of_le_of_ne ht₀b (Fin.val_ne_of_ne ht₀ne)
          have ht₀lt : t₀.val + 1 < E.length := by have := b.isLt; omega
          let t₁ : Fin E.length := ⟨t₀.val + 1, ht₀lt⟩
          have hnotp : ψ t₁ ≠ p := fun he ↦ by
            have ht₁S : t₁ ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, le_trans hat₀ (show t₀ ≤ t₁ from Nat.le_succ _),
                show t₀.val + 1 ≤ b.val by omega, he⟩
            have hle := Finset.le_max' S t₁ ht₁S
            change t₀.val + 1 ≤ t₀.val at hle
            omega
          -- On [t₁, b], ψ starts at ψ t₁ ≠ p and ends at q. If ψ t₁ ≠ q, discrete IVT would hit p.
          have hψt₁ : ψ t₁ = q := by
            by_contra hnotq
            have hadj : (ψ t₀).val ≤ (ψ t₁).val + 1 ∧ (ψ t₁).val ≤ (ψ t₀).val + 1 :=
              hwalk t₀.val ht₀lt
            rw [hψt₀] at hadj
            have hval_ne_p : (ψ t₁).val ≠ p.val := Fin.val_ne_of_ne hnotp
            have hval_ne_q : (ψ t₁).val ≠ q.val := Fin.val_ne_of_ne hnotq
            have hpq_diff : (p.val + 1 = q.val) ∨ (q.val + 1 = p.val) := by
              rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              · have := Fin.val_ne_of_ne heq; omega
            have ht₁b : t₁ ≤ b := show t₀.val + 1 ≤ b.val by omega
            rcases hpq_diff with hpq' | hqp'
            · have hle : (ψ t₁).val ≤ p.val := by omega
              obtain ⟨c, ht₁c, hcb, hcp⟩ := hwalk.intermediate_up ht₁b hle (by omega)
              have hcS : c ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, le_trans (le_trans hat₀ (Nat.le_succ _)) ht₁c, hcb, Fin.ext hcp⟩
              have hcle := Finset.le_max' S c hcS
              have : t₀.val + 1 ≤ c.val := ht₁c
              have : c.val ≤ t₀.val := hcle
              omega
            · have hge : p.val ≤ (ψ t₁).val := by omega
              obtain ⟨c, ht₁c, hcb, hcp⟩ := hwalk.intermediate_down ht₁b hge (by omega)
              have hcS : c ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, le_trans (le_trans hat₀ (Nat.le_succ _)) ht₁c, hcb, Fin.ext hcp⟩
              have hcle := Finset.le_max' S c hcS
              have : t₀.val + 1 ≤ c.val := ht₁c
              have : c.val ≤ t₀.val := hcle
              omega
          refine ⟨t₀.val, ht₀lt, ?_⟩
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hψt₀, hψt₁⟩
          · exact Or.inr ⟨hψt₀, hψt₁⟩
        rcases le_total t₁ t₂ with h12 | h21
        · exact hstep t₁ t₂ h12 i j ht₁ ht₂ (Or.inl ⟨rfl, rfl⟩)
        · exact hstep t₂ t₁ h21 j i ht₂ ht₁ (Or.inr ⟨rfl, rfl⟩)
  cover x _ := by
    obtain ⟨t, ht⟩ := E.exists_mem x
    exact mem_iUnion.mpr ⟨ψ t, mem_iUnion₂.mpr ⟨t, rfl, ht⟩⟩
  taut i j hij := by
    rcases hij with ⟨x, hxi, hxj⟩
    rw [closure_iUnion_of_finite] at hxi hxj
    obtain ⟨t₁, hx₁⟩ := mem_iUnion.mp hxi
    obtain ⟨t₂, hx₂⟩ := mem_iUnion.mp hxj
    by_cases h1 : ψ t₁ = i
    · by_cases h2 : ψ t₂ = j
      · simp only [h1, iUnion_true] at hx₁
        simp only [h2, iUnion_true] at hx₂
        have h12 := E.taut t₁ t₂ ⟨x, hx₁, hx₂⟩
        simpa [h1, h2] using hwalk.adj h12.1 h12.2
      · simp [h2] at hx₂
    · simp [h1] at hx₁

/-- Urysohn interval coordinate of a taut covering chain on a metric space `X`.
For every `r : Fin D.length`, `D.urysohnMap ⁻¹' Ioo (r - 1) (r + 1) = D.link r`. -/
private def TautCoverChain.urysohnMap {X : Type*} [MetricSpace X]
    (D : TautCoverChain X) (x : X) : ℝ :=
  ∑ r : Fin (D.length - 1),
    let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
    let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
    Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)

/-- Each Urysohn summand is continuous and takes values in `[0, 1]`, given points exclusively in
the first and last links. -/
private theorem TautCoverChain.urysohnTerm_props {X : Type*} [MetricSpace X]
    (D : TautCoverChain X) {x₀ x₁ : X}
    (hx₀ : ∀ s : Fin D.length, x₀ ∈ D.link s → s.val = 0)
    (hx₁ : ∀ s : Fin D.length, x₁ ∈ D.link s → s.val = D.length - 1)
    (r : Fin (D.length - 1)) :
    let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
    let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
    let g : X → ℝ := fun x ↦ Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)
    Continuous g ∧ (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x, g x = 0 ↔ x ∈ A) ∧ (∀ x, g x = 1 ↔ x ∈ B) := by
  intro A B g
  have hAc : IsClosed A :=
    (isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦ D.isOpen_link s).isClosed_compl
  have hBc : IsClosed B :=
    (isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦ D.isOpen_link s).isClosed_compl
  have hAne : A.Nonempty := ⟨x₀, fun hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    have := hx₀ s hxs; omega⟩
  have hBne : B.Nonempty := ⟨x₁, fun hx ↦ by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    have := hx₁ s hxs; have := r.isLt; omega⟩
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
    obtain ⟨s, hxs⟩ := D.exists_mem x
    by_cases hrs : s.val ≤ r.val
    · exact hxB (mem_iUnion₂.mpr ⟨s, hrs, hxs⟩)
    · exact hxA (mem_iUnion₂.mpr ⟨s, by omega, hxs⟩)
  have hpos : ∀ x : X, 0 < Metric.infDist x A + Metric.infDist x B := fun x ↦ by
    by_contra hle
    have hle' : Metric.infDist x A + Metric.infDist x B ≤ 0 := not_lt.mp hle
    have hA0 : Metric.infDist x A = 0 :=
      le_antisymm (by linarith [Metric.infDist_nonneg (x := x) (s := B)]) Metric.infDist_nonneg
    have hB0 : Metric.infDist x B = 0 :=
      le_antisymm (by linarith [Metric.infDist_nonneg (x := x) (s := A)]) Metric.infDist_nonneg
    have hxA : x ∈ A := by rwa [← hAc.closure_eq, Metric.mem_closure_iff_infDist_zero hAne]
    have hxB : x ∈ B := by rwa [← hBc.closure_eq, Metric.mem_closure_iff_infDist_zero hBne]
    exact hdisj.notMem_of_mem_left hxA hxB
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Metric.continuous_infDist_pt A).div
      ((Metric.continuous_infDist_pt A).add (Metric.continuous_infDist_pt B))
      (fun x ↦ (hpos x).ne')
  · intro x
    have hA : 0 ≤ Metric.infDist x A := Metric.infDist_nonneg
    have hB : 0 ≤ Metric.infDist x B := Metric.infDist_nonneg
    exact ⟨div_nonneg hA (hpos x).le, (div_le_one (hpos x)).mpr (by linarith)⟩
  · intro x
    rw [div_eq_zero_iff]
    constructor
    · rintro (hA0 | hden)
      · rwa [← hAc.closure_eq, Metric.mem_closure_iff_infDist_zero hAne]
      · exact ((hpos x).ne' hden).elim
    · intro hxA
      exact Or.inl (Metric.infDist_zero_of_mem hxA)
  · intro x
    rw [div_eq_one_iff_eq (hpos x).ne']
    constructor
    · intro heq
      have hB0 : Metric.infDist x B = 0 := by linarith
      rwa [← hBc.closure_eq, Metric.mem_closure_iff_infDist_zero hBne]
    · intro hxB
      rw [Metric.infDist_zero_of_mem hxB, add_zero]

/-- Helper: `x ∈ D.link k` implies `D.urysohnMap x ∈ Ioo (k - 1) (k + 1)`. -/
private theorem TautCoverChain.urysohnMap_mem_Ioo_of_mem_link {X : Type*} [MetricSpace X]
    (D : TautCoverChain X) {x₀ x₁ : X}
    (hx₀ : ∀ s : Fin D.length, x₀ ∈ D.link s → s.val = 0)
    (hx₁ : ∀ s : Fin D.length, x₁ ∈ D.link s → s.val = D.length - 1)
    (hrange : ∀ x : X, D.urysohnMap x ∈ Icc (0 : ℝ) (D.length - 1 : ℕ))
    (k : Fin D.length) (x : X) (hxk : x ∈ D.link k) :
    D.urysohnMap x ∈ Ioo ((k.val : ℝ) - 1) ((k.val : ℝ) + 1) := by
  have hterm := fun r ↦ D.urysohnTerm_props hx₀ hx₁ r
  have hlt_one : ∀ r : Fin (D.length - 1), r.val + 1 < k.val →
      (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
       let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
       Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) = 1 := by
    intro r hr
    exact (hterm r).2.2.2 x |>.mpr fun hx ↦ by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      have hsk := (D.inter_nonempty s k).mp ⟨x, hxs, hxk⟩
      omega
  have hgt_zero : ∀ r : Fin (D.length - 1), k.val < r.val →
      (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
       let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
       Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) = 0 := by
    intro r hr
    exact (hterm r).2.2.1 x |>.mpr fun hx ↦ by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      have hsk := (D.inter_nonempty s k).mp ⟨x, hxs, hxk⟩
      omega
  constructor
  · by_cases hk0 : k.val = 0
    · rw [hk0]; push_cast; linarith [(hrange x).1]
    · let r₀ : Fin (D.length - 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
      have hr₀_pos : 0 <
          (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r₀.val < s.val), D.link s)ᶜ
           let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r₀.val), D.link s)ᶜ
           Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) := by
        refine lt_of_le_of_ne ((hterm r₀).2.1 x).1 fun hzero ↦ ?_
        have hxA := (hterm r₀).2.2.1 x |>.mp hzero.symm
        exact hxA (mem_iUnion₂.mpr ⟨k, by dsimp [r₀]; omega, hxk⟩)
      let S : Finset (Fin (D.length - 1)) := Finset.univ.filter (fun r ↦ r.val + 1 < k.val)
      have hr₀_notS : r₀ ∉ S := by simp [S, r₀]; omega
      have hcardS : S.card = k.val - 1 := by
        have hbij : S = (Finset.range (k.val - 1)).attach.image (fun i ↦
            (⟨i.val, by have := Finset.mem_range.mp i.property; have := k.isLt; omega⟩ :
              Fin (D.length - 1))) := by
          ext r
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hr ↦ ⟨r.val, by omega, rfl⟩, fun ⟨i, hi, h⟩ ↦ by subst h; dsimp only; omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦
          Subtype.ext (congrArg Fin.val hab)), Finset.card_attach, Finset.card_range]
      have hle : (∑ r ∈ insert r₀ S, _) ≤ D.urysohnMap x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun r _ _ ↦ ((hterm r).2.1 x).1
      rw [Finset.sum_insert hr₀_notS] at hle
      have hsumS : (∑ r ∈ S,
          (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
           let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
           Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B))) =
          (k.val - 1 : ℕ) := by
        rw [Finset.sum_congr rfl (fun r hr ↦ hlt_one r (Finset.mem_filter.mp hr).2),
          Finset.sum_const, hcardS, nsmul_eq_mul, mul_one]
      rw [hsumS] at hle
      have hcast : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k.val), Nat.cast_one]
      linarith
  · by_cases hkl : k.val = D.length - 1
    · rw [← hkl] at hrange
      linarith [(hrange x).2]
    · let r₁ : Fin (D.length - 1) := ⟨k.val, by have := k.isLt; omega⟩
      have hr₁_lt :
          (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r₁.val < s.val), D.link s)ᶜ
           let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r₁.val), D.link s)ᶜ
           Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) < 1 := by
        refine lt_of_le_of_ne ((hterm r₁).2.1 x).2 fun hone ↦ ?_
        have hxB := (hterm r₁).2.2.2 x |>.mp hone
        exact hxB (mem_iUnion₂.mpr ⟨k, by dsimp [r₁]; omega, hxk⟩)
      let S : Finset (Fin (D.length - 1)) := Finset.univ.filter (fun r ↦ r.val < k.val)
      have hr₁_notS : r₁ ∉ S := by simp [S, r₁]
      have hcardS : S.card = k.val := by
        have hbij : S = (Finset.range k.val).attach.image (fun i ↦
            (⟨i.val, by have := Finset.mem_range.mp i.property; have := k.isLt; omega⟩ :
              Fin (D.length - 1))) := by
          ext r
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hr ↦ ⟨r.val, hr, rfl⟩, fun ⟨i, hi, h⟩ ↦ by subst h; exact hi⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦
          Subtype.ext (congrArg Fin.val hab)), Finset.card_attach, Finset.card_range]
      have heq : D.urysohnMap x = ∑ r ∈ insert r₁ S,
          (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
           let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
           Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) := by
        unfold TautCoverChain.urysohnMap
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro r _ hrnot
        apply hgt_zero r
        simp only [Finset.mem_insert, S, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hrnot
        have hne : r.val ≠ k.val := fun h ↦ hrnot.1 (Fin.ext h)
        omega
      rw [heq, Finset.sum_insert hr₁_notS]
      have hsumS : (∑ r ∈ S,
          (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
           let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
           Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B))) ≤ (k.val : ℝ) := by
        calc ∑ r ∈ S, _ ≤ ∑ _r ∈ S, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ ((hterm r).2.1 x).2
          _ = (k.val : ℝ) := by simp [hcardS]
      linarith

/-- Helper: `D.urysohnMap x ∈ Ioo (k - 1) (k + 1)` implies `x ∈ D.link k`. -/
private theorem TautCoverChain.mem_link_of_urysohnMap_mem_Ioo {X : Type*} [MetricSpace X]
    (D : TautCoverChain X) {x₀ x₁ : X}
    (hx₀ : ∀ s : Fin D.length, x₀ ∈ D.link s → s.val = 0)
    (hx₁ : ∀ s : Fin D.length, x₁ ∈ D.link s → s.val = D.length - 1)
    (k : Fin D.length) (x : X)
    (hmem : D.urysohnMap x ∈ Ioo ((k.val : ℝ) - 1) ((k.val : ℝ) + 1)) :
    x ∈ D.link k := by
  have hterm := fun r ↦ D.urysohnTerm_props hx₀ hx₁ r
  by_contra hnotk
  obtain ⟨m, hxm⟩ := D.exists_mem x
  have hmk : m.val ≠ k.val := fun h ↦ hnotk (Fin.ext h ▸ hxm)
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · have hzero : ∀ r : Fin (D.length - 1), k.val - 1 ≤ r.val →
        (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
         let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
         Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) = 0 := by
      intro r hr
      exact (hterm r).2.2.1 x |>.mpr fun hx ↦ by
        obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
        have hsm := (D.inter_nonempty s m).mp ⟨x, hxs, hxm⟩
        have hs_eq : s.val = k.val := by omega
        exact hnotk (Fin.ext hs_eq ▸ hxs)
    let S : Finset (Fin (D.length - 1)) := Finset.univ.filter (fun r ↦ r.val + 1 < k.val)
    have hcardS : S.card = k.val - 1 := by
      have hbij : S = (Finset.range (k.val - 1)).attach.image (fun i ↦
          (⟨i.val, by have := Finset.mem_range.mp i.property; have := k.isLt; omega⟩ :
            Fin (D.length - 1))) := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hr ↦ ⟨r.val, by omega, rfl⟩, fun ⟨i, hi, h⟩ ↦ by subst h; dsimp only; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦
        Subtype.ext (congrArg Fin.val hab)), Finset.card_attach, Finset.card_range]
    have heq : D.urysohnMap x = ∑ r ∈ S,
        (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
         let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
         Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) := by
      unfold TautCoverChain.urysohnMap
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hrnot
      apply hzero r
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hrnot
      omega
    have hle : D.urysohnMap x ≤ (k.val - 1 : ℕ) := by
      rw [heq]
      calc ∑ r ∈ S, _ ≤ ∑ _r ∈ S, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ ((hterm r).2.1 x).2
        _ = (k.val - 1 : ℕ) := by simp [hcardS]
    have hcast : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k.val), Nat.cast_one]
    linarith [hmem.1]
  · have hone : ∀ r : Fin (D.length - 1), r.val ≤ k.val →
        (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
         let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
         Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) = 1 := by
      intro r hr
      exact (hterm r).2.2.2 x |>.mpr fun hx ↦ by
        obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
        have hsm := (D.inter_nonempty s m).mp ⟨x, hxs, hxm⟩
        have hs_eq : s.val = k.val := by omega
        exact hnotk (Fin.ext hs_eq ▸ hxs)
    let S : Finset (Fin (D.length - 1)) := Finset.univ.filter (fun r ↦ r.val ≤ k.val)
    have hcardS : S.card = k.val + 1 := by
      have hbij : S = (Finset.range (k.val + 1)).attach.image (fun i ↦
          (⟨i.val, by have := Finset.mem_range.mp i.property; have := m.isLt; omega⟩ :
            Fin (D.length - 1))) := by
        ext r
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hr ↦ ⟨r.val, by omega, rfl⟩, fun ⟨i, hi, h⟩ ↦ by subst h; dsimp only; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦
        Subtype.ext (congrArg Fin.val hab)), Finset.card_attach, Finset.card_range]
    have hge : (k.val + 1 : ℕ) ≤ D.urysohnMap x := by
      calc ((k.val + 1 : ℕ) : ℝ)
          = ∑ r ∈ S, (1 : ℝ) := by simp [hcardS]
        _ = ∑ r ∈ S,
              (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
               let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
               Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) :=
            (Finset.sum_congr rfl fun r hr ↦ hone r (Finset.mem_filter.mp hr).2).symm
        _ ≤ D.urysohnMap x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun r _ _ ↦ ((hterm r).2.1 x).1
    push_cast at hge
    linarith [hmem.2]

/-- Properties of the global Urysohn interval coordinate of a taut covering chain. -/
private theorem TautCoverChain.urysohnMap_props {X : Type*} [MetricSpace X] [ConnectedSpace X]
    (D : TautCoverChain X) {x₀ x₁ : X}
    (hx₀ : ∀ s : Fin D.length, x₀ ∈ D.link s → s.val = 0)
    (hx₁ : ∀ s : Fin D.length, x₁ ∈ D.link s → s.val = D.length - 1) :
    Continuous D.urysohnMap ∧
    D.urysohnMap x₀ = 0 ∧
    D.urysohnMap x₁ = (D.length - 1 : ℕ) ∧
    (∀ t ∈ Icc (0 : ℝ) (D.length - 1 : ℕ), ∃ x : X, D.urysohnMap x = t) ∧
    (∀ x : X, D.urysohnMap x ∈ Icc (0 : ℝ) (D.length - 1 : ℕ)) ∧
    (∀ (k : Fin D.length) (x : X),
      x ∈ D.link k ↔ D.urysohnMap x ∈ Ioo ((k.val : ℝ) - 1) ((k.val : ℝ) + 1)) := by
  have hterm := fun r ↦ D.urysohnTerm_props hx₀ hx₁ r
  have hcont : Continuous D.urysohnMap := by
    unfold TautCoverChain.urysohnMap
    classical
    suffices ∀ (s : Finset (Fin (D.length - 1))),
        Continuous fun x ↦ ∑ r ∈ s,
          (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
           let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
           Metric.infDist x A / (Metric.infDist x A + Metric.infDist x B)) from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).1.add ih
  have h0 : D.urysohnMap x₀ = 0 := by
    unfold TautCoverChain.urysohnMap
    apply Finset.sum_eq_zero
    intro r _
    exact (hterm r).2.2.1 x₀ |>.mpr fun hx ↦ by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      have := hx₀ s hxs; omega
  have h1 : D.urysohnMap x₁ = (D.length - 1 : ℕ) := by
    unfold TautCoverChain.urysohnMap
    have hones : ∀ r ∈ (Finset.univ : Finset (Fin (D.length - 1))),
        (let A : Set X := (⋃ (s : Fin D.length), ⋃ (_ : r.val < s.val), D.link s)ᶜ
         let B : Set X := (⋃ (s : Fin D.length), ⋃ (_ : s.val ≤ r.val), D.link s)ᶜ
         Metric.infDist x₁ A / (Metric.infDist x₁ A + Metric.infDist x₁ B)) = 1 := by
      intro r _
      exact (hterm r).2.2.2 x₁ |>.mpr fun hx ↦ by
        obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
        have := hx₁ s hxs; have := r.isLt; omega
    rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hrange : ∀ x : X, D.urysohnMap x ∈ Icc (0 : ℝ) (D.length - 1 : ℕ) := fun x ↦ by
    unfold TautCoverChain.urysohnMap
    constructor
    · exact Finset.sum_nonneg fun r _ ↦ ((hterm r).2.1 x).1
    · calc ∑ r : Fin (D.length - 1), _
          ≤ ∑ _r : Fin (D.length - 1), (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ ((hterm r).2.1 x).2
        _ = (D.length - 1 : ℕ) := by simp
  have hsurj : ∀ t ∈ Icc (0 : ℝ) (D.length - 1 : ℕ), ∃ x : X, D.urysohnMap x = t := fun t ht ↦
    (isPreconnected_range hcont).Icc_subset ⟨x₀, h0⟩ ⟨x₁, h1⟩ ht
  exact ⟨hcont, h0, h1, hsurj, hrange, fun k x ↦
    ⟨D.urysohnMap_mem_Ioo_of_mem_link hx₀ hx₁ hrange k x,
     D.mem_link_of_urysohnMap_mem_Ioo hx₀ hx₁ k x⟩⟩

/-- Factor-10 subdivision of a taut covering chain `D` via its Urysohn coordinate: every link `a`
within `8` of `10 * r` has closure inside `D.link r`. -/
private theorem TautCoverChain.exists_factor10_subdivision {X : Type*} [MetricSpace X]
    [ConnectedSpace X] (D : TautCoverChain X) (hD : 2 ≤ D.length) {x₀ x₁ : X}
    (hx₀ : ∀ s : Fin D.length, x₀ ∈ D.link s → s.val = 0)
    (hx₁ : ∀ s : Fin D.length, x₁ ∈ D.link s → s.val = D.length - 1) :
    ∃ G : TautCoverChain X,
      G.length = 10 * (D.length - 1) + 1 ∧
      (∀ s : Fin G.length, x₀ ∈ G.link s → s.val = 0) ∧
      (∀ s : Fin G.length, x₁ ∈ G.link s → s.val = G.length - 1) ∧
      (∀ (a : Fin G.length) (r : Fin D.length),
        10 * r.val ≤ a.val + 8 → a.val ≤ 10 * r.val + 8 →
        closure (G.link a) ⊆ D.link r) := by
  obtain ⟨hcont, h0, h1, hsurj, hrange, hpre⟩ := D.urysohnMap_props hx₀ hx₁
  let N := D.length - 1
  have hN : 1 ≤ N := by omega
  let L := 10 * N + 1
  let linkFn : Fin L → Set X := fun a ↦
    D.urysohnMap ⁻¹' Ioo (((a.val : ℝ) - 3 / 4) / 10) (((a.val : ℝ) + 3 / 4) / 10)
  let G : TautCoverChain X :=
    { length := L
      length_pos := Nat.succ_pos _
      link := linkFn
      isOpen_link := fun a ↦ isOpen_Ioo.preimage hcont
      inter_nonempty := fun a b ↦ by
        constructor
        · rintro ⟨x, hxa, hxb⟩
          dsimp [linkFn] at hxa hxb
          constructor
          · by_contra! h
            have h' : (b.val : ℝ) + 2 ≤ a.val := by exact_mod_cast h
            linarith [hxa.1, hxb.2]
          · by_contra! h
            have h' : (a.val : ℝ) + 2 ≤ b.val := by exact_mod_cast h
            linarith [hxb.1, hxa.2]
        · rintro ⟨hab, hba⟩
          let t : ℝ := ((a.val : ℝ) + (b.val : ℝ)) / 20
          have ht : t ∈ Icc (0 : ℝ) (N : ℝ) := by
            have ha : (a.val : ℝ) ≤ 10 * (N : ℝ) := by
              have := a.isLt; exact_mod_cast (show a.val ≤ 10 * N by omega)
            have hb : (b.val : ℝ) ≤ 10 * (N : ℝ) := by
              have := b.isLt; exact_mod_cast (show b.val ≤ 10 * N by omega)
            exact ⟨by positivity, by dsimp [t]; linarith⟩
          obtain ⟨x, hx⟩ := hsurj t (by simpa [N] using ht)
          have hab' : (a.val : ℝ) ≤ b.val + 1 := by exact_mod_cast hab
          have hba' : (b.val : ℝ) ≤ a.val + 1 := by exact_mod_cast hba
          refine ⟨x, ?_, ?_⟩
          · change D.urysohnMap x ∈ Ioo _ _
            rw [hx]; dsimp [t]; constructor <;> linarith
          · change D.urysohnMap x ∈ Ioo _ _
            rw [hx]; dsimp [t]; constructor <;> linarith
      cover := fun x _ ↦ by
        have hx := hrange x
        have hδ : (0 : ℝ) < 1 / 10 := by norm_num
        have hx' : D.urysohnMap x ∈ Icc (0 : ℝ) ((1 / 10 : ℝ) * (10 * N : ℕ)) := by
          refine ⟨hx.1, ?_⟩
          have hmul : (1 / 10 : ℝ) * (10 * N : ℕ) = (N : ℝ) := by push_cast; ring
          rw [hmul]; exact hx.2
        obtain ⟨a, ha⟩ := exists_nearby_rectangle_center (10 * N) hδ hx'
        have ha' := abs_le.mp ha
        refine mem_iUnion.mpr ⟨a, ?_⟩
        dsimp [linkFn]
        constructor <;> linarith [ha'.1, ha'.2]
      taut := fun a b ⟨x, hxa, hxb⟩ ↦ by
        have hcl : ∀ c : Fin L, closure (linkFn c) ⊆
            D.urysohnMap ⁻¹' Icc (((c.val : ℝ) - 3 / 4) / 10) (((c.val : ℝ) + 3 / 4) / 10) :=
          fun c ↦ closure_minimal (fun y hy ↦ ⟨hy.1.le, hy.2.le⟩) (isClosed_Icc.preimage hcont)
        have ha := hcl a hxa
        have hb := hcl b hxb
        constructor
        · by_contra! h
          have h' : (b.val : ℝ) + 2 ≤ a.val := by exact_mod_cast h
          linarith [ha.1, hb.2]
        · by_contra! h
          have h' : (a.val : ℝ) + 2 ≤ b.val := by exact_mod_cast h
          linarith [hb.1, ha.2] }
  refine ⟨G, rfl, ?_, ?_, ?_⟩
  · intro s hs
    change D.urysohnMap x₀ ∈ Ioo _ _ at hs
    rw [h0] at hs
    by_contra hne
    have h1s : (1 : ℝ) ≤ s.val := by exact_mod_cast (show 1 ≤ s.val by omega)
    linarith [hs.1]
  · intro s hs
    change D.urysohnMap x₁ ∈ Ioo _ _ at hs
    rw [h1] at hs
    by_contra hne
    change s.val ≠ 10 * N at hne
    have hs' : (s.val : ℝ) + 1 ≤ 10 * (N : ℝ) := by
      have hsLt : s.val < 10 * N + 1 := s.isLt
      exact_mod_cast (show s.val + 1 ≤ 10 * N by omega)
    have hNcast : ((D.length - 1 : ℕ) : ℝ) = (N : ℝ) := rfl
    rw [hNcast] at hs
    linarith [hs.2]
  · intro a r h1' h2' x hx
    have hcl : closure (G.link a) ⊆
        D.urysohnMap ⁻¹' Icc (((a.val : ℝ) - 3 / 4) / 10) (((a.val : ℝ) + 3 / 4) / 10) :=
      closure_minimal (fun y hy ↦ ⟨hy.1.le, hy.2.le⟩) (isClosed_Icc.preimage hcont)
    have hx' := hcl hx
    rw [hpre r x]
    have h1r : 10 * (r.val : ℝ) ≤ (a.val : ℝ) + 8 := by exact_mod_cast h1'
    have h2r : (a.val : ℝ) ≤ 10 * (r.val : ℝ) + 8 := by exact_mod_cast h2'
    constructor <;> linarith [hx'.1, hx'.2]

/-- Build a taut covering chain from a continuous surjection `f : X → [0, R]` and a strictly
increasing grid `τ : Fin M → ℝ` with `τ 0 = 0` and `τ (M - 1) = R`. -/
private theorem exists_tautCoverChain_of_grid {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) {R : ℝ} {x₀ x₁ : X}
    (hf0 : f x₀ = 0) (hf1 : f x₁ = R)
    (hsurj : ∀ t ∈ Icc (0 : ℝ) R, ∃ x : X, f x = t)
    (hrange : ∀ x : X, f x ∈ Icc (0 : ℝ) R)
    {M : ℕ} (hM : 2 ≤ M) (τ : Fin M → ℝ) (hτ_strict : StrictMono τ)
    (hτ0 : τ ⟨0, by omega⟩ = 0) (hτ1 : τ ⟨M - 1, by omega⟩ = R) :
    ∃ (C : TautCoverChain X) (hClen : C.length = M),
      (∀ k : Fin C.length, x₀ ∈ C.link k → k.val = 0) ∧
      (∀ k : Fin C.length, x₁ ∈ C.link k → k.val = C.length - 1) ∧
      (∀ j : Fin C.length,
        closure (C.link j) ⊆ f ⁻¹' Icc
          (if hj : j.val = 0 then -1
           else (2 * τ ⟨j.val - 1, by have := j.isLt; omega⟩ +
             τ ⟨j.val, by have := j.isLt; omega⟩) / 3)
          (if hj : j.val = M - 1 then R + 1
           else (τ ⟨j.val, by have := j.isLt; omega⟩ +
             2 * τ ⟨j.val + 1, by have := j.isLt; omega⟩) / 3)) := by
  let Lbd : Fin M → ℝ := fun j ↦
    if hj : j.val = 0 then -1 else (2 * τ ⟨j.val - 1, by omega⟩ + τ j) / 3
  let Rbd : Fin M → ℝ := fun j ↦
    if hj : j.val = M - 1 then R + 1 else (τ j + 2 * τ ⟨j.val + 1, by omega⟩) / 3
  have hL_lt_τ : ∀ j : Fin M, Lbd j < τ j := fun j ↦ by
    dsimp [Lbd]
    split_ifs with hj
    · have : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [this, hτ0]; norm_num
    · have hlt : τ ⟨j.val - 1, by omega⟩ < τ j := hτ_strict (by change j.val - 1 < j.val; omega)
      linarith
  have hτ_lt_R : ∀ j : Fin M, τ j < Rbd j := fun j ↦ by
    dsimp [Rbd]
    split_ifs with hj
    · have : j = ⟨M - 1, by omega⟩ := Fin.ext hj
      rw [this, hτ1]; linarith
    · have hlt : τ j < τ ⟨j.val + 1, by omega⟩ := hτ_strict (by change j.val < j.val + 1; omega)
      linarith
  have hR_lt_L : ∀ a b : Fin M, a.val + 2 ≤ b.val → Rbd a < Lbd b := by
    intro a b hab
    have ha_ne : a.val ≠ M - 1 := by have := b.isLt; omega
    have hb_ne : b.val ≠ 0 := by omega
    have hRa : Rbd a = (τ a + 2 * τ ⟨a.val + 1, by omega⟩) / 3 := by
      dsimp [Rbd]; simp [ha_ne]
    have hLb : Lbd b = (2 * τ ⟨b.val - 1, by omega⟩ + τ b) / 3 := by
      dsimp [Lbd]; simp [hb_ne]
    rw [hRa, hLb]
    have h1' : τ a < τ ⟨a.val + 1, by omega⟩ := hτ_strict (by change a.val < a.val + 1; omega)
    have h2' : τ ⟨a.val + 1, by omega⟩ ≤ τ ⟨b.val - 1, by omega⟩ :=
      hτ_strict.monotone (by change a.val + 1 ≤ b.val - 1; omega)
    have h3' : τ ⟨b.val - 1, by omega⟩ < τ b := hτ_strict (by change b.val - 1 < b.val; omega)
    linarith
  let linkFn : Fin M → Set X := fun j ↦ f ⁻¹' Ioo (Lbd j) (Rbd j)
  let C : TautCoverChain X :=
    { length := M
      length_pos := by omega
      link := linkFn
      isOpen_link := fun j ↦ isOpen_Ioo.preimage hf
      inter_nonempty := fun a b ↦ by
        constructor
        · rintro ⟨x, hxa, hxb⟩
          constructor
          · by_contra! h
            have := hR_lt_L b a (by omega)
            linarith [hxa.1, hxb.2]
          · by_contra! h
            have := hR_lt_L a b (by omega)
            linarith [hxb.1, hxa.2]
        · rintro ⟨hab, hba⟩
          by_cases heq : a = b
          · subst heq
            have hτa : τ a ∈ Icc (0 : ℝ) R := by
              refine ⟨?_, ?_⟩
              · rw [← hτ0]; exact hτ_strict.monotone (Nat.zero_le _)
              · rw [← hτ1]
                exact hτ_strict.monotone (by change a.val ≤ M - 1; have := a.isLt; omega)
            obtain ⟨x, hx⟩ := hsurj (τ a) hτa
            exact ⟨x, by change f x ∈ Ioo _ _; rw [hx]; exact ⟨hL_lt_τ a, hτ_lt_R a⟩,
              by change f x ∈ Ioo _ _; rw [hx]; exact ⟨hL_lt_τ a, hτ_lt_R a⟩⟩
          · suffices hstep : ∀ (k : ℕ) (hk : k + 1 < M),
                (linkFn ⟨k, by omega⟩ ∩ linkFn ⟨k + 1, hk⟩).Nonempty by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
              · have hb' : b = ⟨a.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hb']; exact hstep a.val (by omega)
              · have ha' : a = ⟨b.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [ha', inter_comm]; exact hstep b.val (by omega)
            intro k hk
            let a' : Fin M := ⟨k, by omega⟩
            let b' : Fin M := ⟨k + 1, hk⟩
            let t : ℝ := (τ a' + τ b') / 2
            have hab' : τ a' < τ b' := hτ_strict (by change k < k + 1; omega)
            have ht : t ∈ Icc (0 : ℝ) R := by
              have h0le : 0 ≤ τ a' := by rw [← hτ0]; exact hτ_strict.monotone (Nat.zero_le _)
              have hleR : τ b' ≤ R := by
                rw [← hτ1]; exact hτ_strict.monotone (by change k + 1 ≤ M - 1; omega)
              exact ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
            obtain ⟨x, hx⟩ := hsurj t ht
            have hRa' : Rbd a' = (τ a' + 2 * τ b') / 3 := by
              dsimp [Rbd, a']; split_ifs with h
              · omega
              · rfl
            have hLb' : Lbd b' = (2 * τ a' + τ b') / 3 := by dsimp [Lbd, b']
            refine ⟨x, ?_, ?_⟩
            · change f x ∈ Ioo _ _; rw [hx, hRa']
              exact ⟨lt_trans (hL_lt_τ a') (by dsimp [t]; linarith), by dsimp [t]; linarith⟩
            · change f x ∈ Ioo _ _; rw [hx, hLb']
              exact ⟨by dsimp [t]; linarith, lt_trans (by dsimp [t]; linarith) (hτ_lt_R b')⟩
      cover := fun x _ ↦ by
        let t := f x
        have ht : t ∈ Icc (0 : ℝ) R := hrange x
        let S : Finset (Fin M) := Finset.univ.filter (fun j ↦ τ j ≤ t)
        have h0S : (⟨0, by omega⟩ : Fin M) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hτ0]; exact ht.1⟩
        let j := S.max' ⟨⟨0, by omega⟩, h0S⟩
        have hjle : τ j ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S ⟨_, h0S⟩)).2
        by_cases hjlast : j.val = M - 1
        · refine mem_iUnion.mpr ⟨j, ?_⟩
          have hj_eq : j = ⟨M - 1, by omega⟩ := Fin.ext hjlast
          have htj : t = τ j := le_antisymm (by rw [hj_eq, hτ1]; exact ht.2) hjle
          change t ∈ Ioo (Lbd j) (Rbd j)
          rw [htj]; exact ⟨hL_lt_τ j, hτ_lt_R j⟩
        · let j1 : Fin M := ⟨j.val + 1, by have := j.isLt; omega⟩
          have hlt_j1 : t < τ j1 := by
            by_contra hle
            have hj1S : j1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
            have hle' : j.val + 1 ≤ j.val := Finset.le_max' S j1 hj1S
            omega
          have hRj : Rbd j = (τ j + 2 * τ j1) / 3 := by
            dsimp [Rbd]; simp [hjlast, j1]
          have hLj1 : Lbd j1 = (2 * τ j + τ j1) / 3 := by dsimp [Lbd, j1]
          by_cases hmid : t < Rbd j
          · refine mem_iUnion.mpr ⟨j, ?_⟩
            change t ∈ Ioo (Lbd j) (Rbd j)
            exact ⟨lt_of_lt_of_le (hL_lt_τ j) hjle, hmid⟩
          · refine mem_iUnion.mpr ⟨j1, ?_⟩
            change t ∈ Ioo (Lbd j1) (Rbd j1)
            have hτlt : τ j < τ j1 := hτ_strict (by change j.val < j.val + 1; omega)
            exact ⟨by rw [hLj1]; rw [hRj] at hmid; linarith, lt_trans hlt_j1 (hτ_lt_R j1)⟩
      taut := fun a b ⟨x, hxa, hxb⟩ ↦ by
        have hcl : ∀ c : Fin M, closure (linkFn c) ⊆ f ⁻¹' Icc (Lbd c) (Rbd c) :=
          fun c ↦ closure_minimal (fun y hy ↦ ⟨hy.1.le, hy.2.le⟩) (isClosed_Icc.preimage hf)
        have ha := hcl a hxa
        have hb := hcl b hxb
        constructor
        · by_contra! h
          have := hR_lt_L b a (by omega)
          linarith [ha.1, hb.2]
        · by_contra! h
          have := hR_lt_L a b (by omega)
          linarith [hb.1, ha.2] }
  refine ⟨C, rfl, ?_, ?_, ?_⟩
  · intro k hk
    have hkLt : k.val < M := k.isLt
    change f x₀ ∈ Ioo (Lbd k) (Rbd k) at hk
    rw [hf0] at hk
    by_contra hk0
    have hL : Lbd k = (2 * τ ⟨k.val - 1, by omega⟩ + τ k) / 3 := by
      dsimp [Lbd]; simp [hk0]
    have hge : 0 ≤ τ ⟨k.val - 1, by omega⟩ := by
      rw [← hτ0]; exact hτ_strict.monotone (Nat.zero_le _)
    have hgt : 0 < τ k := by
      rw [← hτ0]; exact hτ_strict (by change 0 < k.val; omega)
    rw [hL] at hk
    linarith [hk.1]
  · intro k hk
    have hkLt : k.val < M := k.isLt
    change f x₁ ∈ Ioo (Lbd k) (Rbd k) at hk
    rw [hf1] at hk
    by_contra hkl
    have hkNe : k.val ≠ M - 1 := hkl
    have hR : Rbd k = (τ k + 2 * τ ⟨k.val + 1, by omega⟩) / 3 := by
      dsimp [Rbd]; simp [hkNe]
    have hlt : τ k < R := calc
      τ k < τ ⟨M - 1, by omega⟩ := hτ_strict (by change k.val < M - 1; omega)
      _ = R := hτ1
    have hle : τ ⟨k.val + 1, by omega⟩ ≤ R := calc
      τ ⟨k.val + 1, by omega⟩ ≤ τ ⟨M - 1, by omega⟩ :=
        hτ_strict.monotone (by change k.val + 1 ≤ M - 1; omega)
      _ = R := hτ1
    rw [hR] at hk
    linarith [hk.2]
  · intro j
    exact closure_minimal (fun y hy ↦ ⟨hy.1.le, hy.2.le⟩) (isClosed_Icc.preimage hf)

/-- Monotone subdivision of a taut covering chain `D` along any monotone surjective 1-Lipschitz
walk `s : Fin M → Fin D.length`. -/
private theorem TautCoverChain.exists_monotone_subdivision {X : Type*} [MetricSpace X]
    [ConnectedSpace X] (D : TautCoverChain X) (hD : 2 ≤ D.length) {x₀ x₁ : X}
    (hx₀ : ∀ k : Fin D.length, x₀ ∈ D.link k → k.val = 0)
    (hx₁ : ∀ k : Fin D.length, x₁ ∈ D.link k → k.val = D.length - 1)
    {M : ℕ} (hM : 2 ≤ M) (s : Fin M → Fin D.length)
    (hmono : Monotone s) (hwalk : IsWalk s)
    (hs0 : (s ⟨0, by omega⟩).val = 0)
    (hs1 : (s ⟨M - 1, by omega⟩).val = D.length - 1) :
    ∃ (C : TautCoverChain X) (hClen : C.length = M),
      (∀ k : Fin C.length, x₀ ∈ C.link k → k.val = 0) ∧
      (∀ k : Fin C.length, x₁ ∈ C.link k → k.val = C.length - 1) ∧
      (∀ (j : Fin C.length),
        closure (C.link j) ⊆ D.link (s ⟨j.val, by have := j.isLt; omega⟩)) := by
  obtain ⟨hcont, h0, h1, hsurj, hrange, hpre⟩ := D.urysohnMap_props hx₀ hx₁
  let N := D.length - 1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := by exact_mod_cast (show 0 < M - 1 by omega)
  have hNM : N ≤ M - 1 := by
    have hstep : ∀ k : ℕ, (hk : k < M) → (s ⟨k, hk⟩).val ≤ k := by
      intro k hk
      induction k with
      | zero => exact hs0.le
      | succ k ih =>
        have h2 := (hwalk k hk).2
        have h1' := ih (by omega)
        omega
    have := hstep (M - 1) (by omega)
    omega
  let lam : ℝ := 1 / (4 * (M : ℝ))
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam_lt : lam < 1 := by
    dsimp [lam]
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    rw [div_lt_one (by positivity)]; linarith only [hM2]
  let τ : Fin M → ℝ := fun j ↦
    (1 - lam) * (s j).val + lam * ((j.val : ℝ) / ((M - 1 : ℕ) : ℝ)) * (N : ℝ)
  have hτ0 : τ ⟨0, by omega⟩ = 0 := by simp [τ, hs0]
  have hτ1 : τ ⟨M - 1, by omega⟩ = (N : ℝ) := by
    dsimp [τ]
    rw [hs1, div_self hM1pos.ne', mul_one]
    change (1 - lam) * (N : ℝ) + lam * (N : ℝ) = (N : ℝ)
    ring
  have hτ_strict : StrictMono τ := by
    intro a b hab
    have hsab : ((s a).val : ℝ) ≤ (s b).val := by exact_mod_cast hmono hab.le
    have hab' : (a.val : ℝ) < b.val := by exact_mod_cast hab
    have h1' : (1 - lam) * (s a).val ≤ (1 - lam) * (s b).val :=
      mul_le_mul_of_nonneg_left hsab (sub_nonneg.mpr hlam_lt.le)
    have h2' : lam * ((a.val : ℝ) / ((M - 1 : ℕ) : ℝ)) * (N : ℝ) <
        lam * ((b.val : ℝ) / ((M - 1 : ℕ) : ℝ)) * (N : ℝ) := by
      have hdiv : (a.val : ℝ) / ((M - 1 : ℕ) : ℝ) < (b.val : ℝ) / ((M - 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_right hab' hM1pos
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiv hlam_pos) hNpos
    exact add_lt_add_of_le_of_lt h1' h2'
  have hτ_near : ∀ j : Fin M, |τ j - (s j).val| < 1 / 4 := by
    intro j
    have heq : τ j - (s j).val =
        lam * (((j.val : ℝ) / ((M - 1 : ℕ) : ℝ)) * (N : ℝ) - (s j).val) := by
      dsimp [τ]; ring
    rw [heq, abs_mul, abs_of_pos hlam_pos]
    have h1' : (0 : ℝ) ≤ ((j.val : ℝ) / ((M - 1 : ℕ) : ℝ)) * (N : ℝ) := by positivity
    have h2' : ((j.val : ℝ) / ((M - 1 : ℕ) : ℝ)) * (N : ℝ) ≤ N := by
      have hj : (j.val : ℝ) ≤ (M - 1 : ℕ) := by
        have := j.isLt; exact_mod_cast (show j.val ≤ M - 1 by omega)
      have hle : (j.val : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hM1pos).mpr hj
      exact (mul_le_mul_of_nonneg_right hle hNpos.le).trans_eq (one_mul _)
    have h3' : (0 : ℝ) ≤ (s j).val := Nat.cast_nonneg _
    have h4' : ((s j).val : ℝ) ≤ N := by
      have := (s j).isLt; exact_mod_cast (show (s j).val ≤ N by omega)
    have habs : |((j.val : ℝ) / ((M - 1 : ℕ) : ℝ)) * (N : ℝ) - (s j).val| ≤ N :=
      abs_le.mpr ⟨by linarith only [h1', h4'], by linarith only [h2', h3']⟩
    have hNM' : (N : ℝ) < (M : ℝ) := by exact_mod_cast (show N < M by omega)
    have hmul : lam * (N : ℝ) < 1 / 4 := by
      dsimp [lam]
      have hMpos : (0 : ℝ) < M := by positivity
      calc 1 / (4 * (M : ℝ)) * (N : ℝ) < 1 / (4 * (M : ℝ)) * (M : ℝ) :=
            mul_lt_mul_of_pos_left hNM' (by positivity)
        _ = 1 / 4 := by field_simp
    exact (mul_le_mul_of_nonneg_left habs hlam_pos.le).trans_lt hmul
  obtain ⟨C, hClen, hCx₀, hCx₁, hCcl⟩ :=
    exists_tautCoverChain_of_grid hcont h0 h1 hsurj hrange hM τ hτ_strict hτ0 hτ1
  refine ⟨C, hClen, hCx₀, hCx₁, fun j x hx ↦ ?_⟩
  let jM : Fin M := ⟨j.val, by have := j.isLt; omega⟩
  have hxI := hCcl j hx
  have hxr := hrange x
  rw [hpre (s jM) x]
  have hnj := abs_lt.mp (hτ_near jM)
  constructor
  · by_cases hj0 : j.val = 0
    · have hj_eq : jM = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq, hs0]; push_cast; linarith only [hxr.1]
    · have hL : (2 * τ ⟨j.val - 1, by have := j.isLt; omega⟩ + τ jM) / 3 ≤ D.urysohnMap x := by
        have h := hxI.1; simpa [hj0, jM] using h
      have hnj1 := abs_lt.mp (hτ_near ⟨j.val - 1, by omega⟩)
      have hstep := (hwalk (j.val - 1) (by have := j.isLt; omega)).2
      have hjs : (s jM).val ≤ (s ⟨j.val - 1, by omega⟩).val + 1 := by
        have : (⟨j.val - 1 + 1, by have := j.isLt; omega⟩ : Fin M) = jM :=
          Fin.ext (by dsimp [jM]; omega)
        simpa [this] using hstep
      have hjs' : ((s jM).val : ℝ) ≤ (s ⟨j.val - 1, by omega⟩).val + 1 := by exact_mod_cast hjs
      linarith only [hL, hnj.1, hnj1.1, hjs']
  · by_cases hjl : j.val = M - 1
    · have hj_eq : jM = ⟨M - 1, by omega⟩ := Fin.ext hjl
      rw [hj_eq, hs1]; change D.urysohnMap x < (N : ℝ) + 1; linarith only [hxr.2]
    · have hR : D.urysohnMap x ≤
          (τ jM + 2 * τ ⟨j.val + 1, by have := j.isLt; omega⟩) / 3 := by
        have h := hxI.2; simpa [hjl, jM] using h
      have hnj1 := abs_lt.mp (hτ_near ⟨j.val + 1, by have := j.isLt; omega⟩)
      have hstep := (hwalk j.val (by have := j.isLt; omega)).2
      have hjs' : ((s ⟨j.val + 1, by have := j.isLt; omega⟩).val : ℝ) ≤ (s jM).val + 1 := by
        exact_mod_cast hstep
      linarith only [hR, hnj.2, hnj1.2, hjs']

/-! ### 3. Automatic 2-crookedness of fine chains -/

/-- A finite 1-Lipschitz walk `w` is 2-crooked if every passage of height at least `4` visits
within `2` of the far endpoint before returning within `2` of the near endpoint. -/
private def TwoCrooked {L N : ℕ} (w : Fin L → Fin N) : Prop :=
  ∀ a b : Fin L, a ≤ b →
    ((w a).val + 4 ≤ (w b).val →
      ∃ u v : Fin L, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
        (w b).val ≤ (w u).val + 2 ∧ (w v).val ≤ (w a).val + 2) ∧
    ((w b).val + 4 ≤ (w a).val →
      ∃ u v : Fin L, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
        (w u).val ≤ (w b).val + 2 ∧ (w a).val ≤ (w v).val + 2)

/-- Positive separation between closures of non-adjacent links of a taut chain on a compact metric
space, plus Lebesgue-number closure refinement for sufficiently fine chains. -/
private theorem TautCoverChain.exists_fine_refinement_walk {X : Type*} [MetricSpace X]
    [CompactSpace X] (D : TautCoverChain X) :
    ∃ δ > 0, ∀ (E : TautCoverChain X), E.HasMesh δ →
      ∃ w : Fin E.length → Fin D.length,
        IsWalk w ∧
        (∀ t : Fin E.length, closure (E.link t) ⊆ D.link (w t)) ∧
        (∀ (x : X) (t : Fin E.length) (k : Fin D.length),
          x ∈ E.link t → (∀ s : Fin D.length, x ∈ D.link s → s = k) → w t = k) := by
  obtain ⟨δ₀, hδ₀, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i : Fin D.length ↦ D.isOpen_link i) D.cover
  refine ⟨δ₀ / 4, by positivity, fun E hEmesh ↦ ?_⟩
  have hclose : ∀ t : Fin E.length, ∃ k : Fin D.length, closure (E.link t) ⊆ D.link k := by
    intro t
    obtain ⟨x, hxt⟩ := E.nonempty_link t
    obtain ⟨k, hk⟩ := hleb x (mem_univ x)
    refine ⟨k, fun y hy ↦ hk ?_⟩
    rw [Metric.mem_ball]
    obtain ⟨z, hzE, hzy⟩ := Metric.mem_closure_iff.mp hy (δ₀ / 4) (by positivity)
    have hzx : dist z x < δ₀ / 4 := hEmesh t z hzE x hxt
    have htri := dist_triangle y z x
    linarith
  choose w hw using hclose
  refine ⟨w, ?_, hw, ?_⟩
  · intro i hi
    obtain ⟨x, hx1, hx2⟩ := (E.inter_nonempty ⟨i, by omega⟩ ⟨i + 1, hi⟩).mpr
      ⟨by simp; omega, by simp⟩
    exact (D.inter_nonempty (w ⟨i, by omega⟩) (w ⟨i + 1, hi⟩)).mp
      ⟨x, hw _ (subset_closure hx1), hw _ (subset_closure hx2)⟩
  · intro x t k hxt huniq
    exact huniq (w t) (hw t (subset_closure hxt))

/-- Helper: if a sequence of vanishing-mesh chain segments `[p k, q k]` stays inside a closed set
`F` and endpoints converge to `x` and `y`, then `y ∈ connectedComponentIn F x`. -/
private theorem mem_connectedComponentIn_of_chain_segments {X : Type*} [MetricSpace X]
    [CompactSpace X] {F : Set X} (hFc : IsClosed F) {x y : X} (hxF : x ∈ F) (hyF : y ∈ F)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (E : ℕ → TautCoverChain X) (hmesh : ∀ k, (E k).HasMesh (1 / (φ k + 1 : ℝ)))
    (p q : ∀ k, Fin (E k).length) (hpq : ∀ k, p k ≤ q k)
    (hseg : ∀ k (i : Fin (E k).length), p k ≤ i → i ≤ q k → (E k).link i ⊆ F)
    {pk qk : ℕ → X} (hpk : ∀ k, pk k ∈ (E k).link (p k)) (hqk : ∀ k, qk k ∈ (E k).link (q k))
    (hlim_p : Tendsto pk atTop (𝓝 x)) (hlim_q : Tendsto qk atTop (𝓝 y)) :
    y ∈ connectedComponentIn F x := by
  apply mem_connectedComponentIn_of_chains hFc hxF hyF
  intro δ hδ
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_p (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim_q (δ / 2) (half_pos hδ)
  obtain ⟨N₃, hN₃⟩ := exists_nat_one_div_lt (half_pos hδ)
  let k := max (max N₁ N₂) N₃
  have hdp : dist (pk k) x < δ / 2 := hN₁ k (le_trans (le_max_left _ _) (le_max_left _ _))
  have hdq : dist (qk k) y < δ / 2 := hN₂ k (le_trans (le_max_right _ _) (le_max_left _ _))
  have hmesh_lt : (1 : ℝ) / (φ k + 1 : ℝ) < δ / 2 := by
    have hle : (1 : ℝ) / (φ k + 1 : ℝ) ≤ 1 / (N₃ + 1 : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : N₃ ≤ φ k := le_trans (le_max_right _ _) (hφ.id_le k)
      exact_mod_cast (show N₃ + 1 ≤ φ k + 1 by omega)
    exact hle.trans_lt hN₃
  let d := (q k).val - (p k).val
  have hpq_le : (p k).val ≤ (q k).val := hpq k
  choose pt hpt using fun i : Fin (d + 1) ↦
    (E k).nonempty_link ⟨(p k).val + i.val, by have := (q k).isLt; omega⟩
  let f : Fin (d + 2 + 1) → X := fun j ↦
    if hj0 : j.val = 0 then x
    else if hjl : j.val = d + 2 then y
    else pt ⟨j.val - 1, by omega⟩
  refine ⟨d + 2, f, ?_, by simp [f], by simp [f], ?_⟩
  · intro j
    dsimp [f]
    split_ifs with hj0 hjl
    · exact hxF
    · exact hyF
    · let idx : Fin (E k).length := ⟨(p k).val + (j.val - 1), by have := (q k).isLt; omega⟩
      exact hseg k idx (show (p k).val ≤ (p k).val + (j.val - 1) by omega)
        (show (p k).val + (j.val - 1) ≤ (q k).val by omega) (hpt ⟨j.val - 1, by omega⟩)
  · intro i hi
    have hfi : ∀ (m : ℕ) (hm : m < d + 2 + 1),
        (m = 0 → f ⟨m, hm⟩ = x) ∧
        (m = d + 2 → f ⟨m, hm⟩ = y) ∧
        (∀ (h1 : m ≠ 0) (h2 : m ≠ d + 2), f ⟨m, hm⟩ = pt ⟨m - 1, by omega⟩) := by
      intro m hm
      refine ⟨fun h ↦ by dsimp [f]; simp [h],
        fun h ↦ by dsimp [f]; simp [h],
        fun h1 h2 ↦ by dsimp [f]; simp [h1, h2]⟩
    by_cases hi0 : i = 0
    · subst hi0
      rw [(hfi 0 (by omega)).1 rfl, (hfi 1 (by omega)).2.2 (by omega) (by omega)]
      have h1 : dist x (pk k) < δ / 2 := by rw [dist_comm]; exact hdp
      have h2 : dist (pk k) (pt ⟨0, Nat.succ_pos d⟩) < δ / 2 :=
        (hmesh k (p k) (pk k) (hpk k) _ (by simpa using hpt ⟨0, Nat.succ_pos d⟩)).trans hmesh_lt
      linarith [dist_triangle x (pk k) (pt ⟨0, Nat.succ_pos d⟩)]
    · by_cases hil : i + 1 = d + 2
      · rw [(hfi i (by omega)).2.2 hi0 (by omega), (hfi (i + 1) (by omega)).2.1 hil]
        have hpt_mem : pt ⟨i - 1, by omega⟩ ∈ (E k).link (q k) := by
          have h := hpt ⟨i - 1, by omega⟩
          have heq : (⟨(p k).val + (i - 1), by have := (q k).isLt; omega⟩ : Fin (E k).length) =
              q k := Fin.ext (by dsimp only; omega)
          rwa [heq] at h
        have h1 : dist (pt ⟨i - 1, by omega⟩) (qk k) < δ / 2 :=
          (hmesh k (q k) _ hpt_mem _ (hqk k)).trans hmesh_lt
        linarith [dist_triangle (pt ⟨i - 1, by omega⟩) (qk k) y]
      · rw [(hfi i (by omega)).2.2 hi0 (by omega),
          (hfi (i + 1) (by omega)).2.2 (by omega) hil]
        let idx1 : Fin (E k).length := ⟨(p k).val + (i - 1), by have := (q k).isLt; omega⟩
        let idx2 : Fin (E k).length := ⟨(p k).val + i, by have := (q k).isLt; omega⟩
        obtain ⟨z₀, hz1, hz2⟩ := (E k).inter_nonempty idx1 idx2 |>.mpr
          ⟨by dsimp [idx1, idx2]; omega, by dsimp [idx1, idx2]; omega⟩
        have h1 : dist (pt ⟨i - 1, by omega⟩) z₀ < δ / 2 :=
          (hmesh k idx1 _ (hpt ⟨i - 1, by omega⟩) z₀ hz1).trans hmesh_lt
        have h2 : dist z₀ (pt ⟨i, by omega⟩) < δ / 2 :=
          (hmesh k idx2 z₀ hz2 _ (hpt ⟨i, by omega⟩)).trans hmesh_lt
        simp only [Nat.add_sub_cancel]
        linarith [dist_triangle (pt ⟨i - 1, by omega⟩) z₀ (pt ⟨i, by omega⟩)]

/-- Helper: a vanishing-mesh sequence of upward 2-crookedness failures into `D` contradicts
`HasNestedSubcontinua`. -/
private theorem twoCrooked_upward_contra {X : Type*} [MetricSpace X] [CompactSpace X]
    (hNest : HasNestedSubcontinua X) (D : TautCoverChain X)
    {r₁ s₁ : Fin D.length} (hgap : r₁.val + 4 ≤ s₁.val)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (E' : ℕ → TautCoverChain X) (w' : ∀ k, Fin (E' k).length → Fin D.length)
    (a' b' : ∀ k, Fin (E' k).length)
    (hmesh' : ∀ k, (E' k).HasMesh (1 / (φ k + 1 : ℝ)))
    (hwalk' : ∀ k, IsWalk (w' k))
    (hsub' : ∀ k t, closure ((E' k).link t) ⊆ D.link (w' k t))
    (hab' : ∀ k, a' k ≤ b' k)
    (ha' : ∀ k, w' k (a' k) = r₁) (hb' : ∀ k, w' k (b' k) = s₁)
    (hno' : ∀ k (u v : Fin (E' k).length), a' k ≤ u → u ≤ v → v ≤ b' k →
      ¬(s₁.val ≤ (w' k u).val + 2 ∧ (w' k v).val ≤ r₁.val + 2)) : False := by
  have hu_ex : ∀ k, ∃ u : Fin (E' k).length, a' k ≤ u ∧ u ≤ b' k ∧
      (w' k u).val = s₁.val - 2 ∧
      (∀ i : Fin (E' k).length, a' k ≤ i → i ≤ u → (w' k i).val ≤ s₁.val - 2) ∧
      (∀ i : Fin (E' k).length, u ≤ i → i ≤ b' k → r₁.val + 2 ≤ (w' k i).val) := by
    intro k
    let S : Finset (Fin (E' k).length) :=
      Finset.univ.filter (fun i ↦ a' k ≤ i ∧ i ≤ b' k ∧ s₁.val - 2 ≤ (w' k i).val)
    have hbS : b' k ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hab' k, le_rfl, by rw [hb' k]; omega⟩
    let u := S.min' ⟨b' k, hbS⟩
    obtain ⟨_, hau, hub, hwu_ge⟩ := Finset.mem_filter.mp (Finset.min'_mem S ⟨b' k, hbS⟩)
    have hu_ne : u ≠ a' k := fun he ↦ by
      have hge : s₁.val - 2 ≤ (w' k u).val := hwu_ge
      rw [he, ha' k] at hge; omega
    have hwu_eq : (w' k u).val = s₁.val - 2 := by
      have hlt : (a' k).val < u.val := lt_of_le_of_ne hau (Ne.symm (Fin.val_ne_of_ne hu_ne))
      let uPrev : Fin (E' k).length := ⟨u.val - 1, by have := u.isLt; omega⟩
      have hnotS : uPrev ∉ S := fun hmem ↦ by
        have hle : u.val ≤ u.val - 1 := Finset.min'_le S uPrev hmem
        omega
      have hlt_prev : (w' k uPrev).val < s₁.val - 2 := by
        by_contra hge
        apply hnotS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (a' k).val ≤ u.val - 1 by omega,
          show u.val - 1 ≤ (b' k).val by have : u.val ≤ (b' k).val := hub; omega, not_lt.mp hge⟩
      have hadj := (hwalk' k).adj (i := uPrev) (j := u) (by dsimp [uPrev]; omega)
        (by dsimp [uPrev]; omega)
      have h1 : (w' k uPrev).val ≤ (w' k u).val + 1 := hadj.1
      have h2 : (w' k u).val ≤ (w' k uPrev).val + 1 := hadj.2
      have hge' : s₁.val - 2 ≤ (w' k u).val := hwu_ge
      omega
    refine ⟨u, hau, hub, hwu_eq, ?_, ?_⟩
    · intro i hai hiu
      by_cases heq : i = u
      · rw [heq, hwu_eq]
      · by_contra hgt
        have hiS : i ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hai, le_trans hiu hub, by omega⟩
        have hlt : i.val < u.val := lt_of_le_of_ne hiu (Fin.val_ne_of_ne heq)
        have hle : u.val ≤ i.val := Finset.min'_le S i hiS
        omega
    · intro i hui hib
      by_contra hlt
      exact hno' k u i hau hui hib ⟨by omega, by omega⟩
  choose u' hau' hub' hwu' hleft' hright' using hu_ex
  choose xk hxk using fun k ↦ (E' k).nonempty_link (a' k)
  choose zk hzk using fun k ↦ (E' k).nonempty_link (u' k)
  choose yk hyk using fun k ↦ (E' k).nonempty_link (b' k)
  obtain ⟨⟨x, z, y⟩, _, ψ, hψ, hlim⟩ :=
    (isCompact_univ : IsCompact (univ : Set (X × X × X))).tendsto_subseq
      (x := fun k ↦ (xk k, zk k, yk k)) (fun _ ↦ mem_univ _)
  have hlim_x : Tendsto (fun m ↦ xk (ψ m)) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
  have hlim_z : Tendsto (fun m ↦ zk (ψ m)) atTop (𝓝 z) :=
    (continuous_fst.comp continuous_snd |>.tendsto _).comp hlim
  have hlim_y : Tendsto (fun m ↦ yk (ψ m)) atTop (𝓝 y) :=
    (continuous_snd.comp continuous_snd |>.tendsto _).comp hlim
  let F₁ : Set X := ⋃ (j : Fin D.length), ⋃ (_ : j.val ≤ s₁.val - 2), closure (D.link j)
  let F₂ : Set X := ⋃ (j : Fin D.length), ⋃ (_ : r₁.val + 2 ≤ j.val), closure (D.link j)
  have hF₁c : IsClosed F₁ :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
  have hF₂c : IsClosed F₂ :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
  have hxF₁ : x ∈ F₁ := hF₁c.mem_of_tendsto hlim_x (Eventually.of_forall fun m ↦
    mem_iUnion₂.mpr ⟨r₁, by omega,
      subset_closure (ha' (ψ m) ▸ hsub' (ψ m) (a' (ψ m)) (subset_closure (hxk (ψ m))))⟩)
  have hzF₁ : z ∈ F₁ := hF₁c.mem_of_tendsto hlim_z (Eventually.of_forall fun m ↦
    mem_iUnion₂.mpr ⟨w' (ψ m) (u' (ψ m)), by rw [hwu' (ψ m)],
      subset_closure (hsub' (ψ m) (u' (ψ m)) (subset_closure (hzk (ψ m))))⟩)
  have hzF₂ : z ∈ F₂ := hF₂c.mem_of_tendsto hlim_z (Eventually.of_forall fun m ↦
    mem_iUnion₂.mpr ⟨w' (ψ m) (u' (ψ m)), by rw [hwu' (ψ m)]; omega,
      subset_closure (hsub' (ψ m) (u' (ψ m)) (subset_closure (hzk (ψ m))))⟩)
  have hyF₂ : y ∈ F₂ := hF₂c.mem_of_tendsto hlim_y (Eventually.of_forall fun m ↦
    mem_iUnion₂.mpr ⟨s₁, by omega,
      subset_closure (hb' (ψ m) ▸ hsub' (ψ m) (b' (ψ m)) (subset_closure (hyk (ψ m))))⟩)
  have hx_cl : x ∈ closure (D.link r₁) := isClosed_closure.mem_of_tendsto hlim_x
    (Eventually.of_forall fun m ↦
      subset_closure (ha' (ψ m) ▸ hsub' (ψ m) (a' (ψ m)) (subset_closure (hxk (ψ m)))))
  have hy_cl : y ∈ closure (D.link s₁) := isClosed_closure.mem_of_tendsto hlim_y
    (Eventually.of_forall fun m ↦
      subset_closure (hb' (ψ m) ▸ hsub' (ψ m) (b' (ψ m)) (subset_closure (hyk (ψ m)))))
  have hx_notF₂ : x ∉ F₂ := by
    intro hx2; obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx2
    have := D.taut r₁ j ⟨x, hx_cl, hxj⟩; omega
  have hy_notF₁ : y ∉ F₁ := by
    intro hy1; obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy1
    have := D.taut s₁ j ⟨y, hy_cl, hyj⟩; omega
  have hz_comp_x : z ∈ connectedComponentIn F₁ x :=
    mem_connectedComponentIn_of_chain_segments hF₁c hxF₁ hzF₁ (hφ.comp hψ)
      (fun m ↦ E' (ψ m)) (fun m ↦ hmesh' (ψ m)) (fun m ↦ a' (ψ m)) (fun m ↦ u' (ψ m))
      (fun m ↦ hau' (ψ m))
      (fun m i hai hiu p hp ↦ mem_iUnion₂.mpr ⟨w' (ψ m) i, hleft' (ψ m) i hai hiu,
        subset_closure (hsub' (ψ m) i (subset_closure hp))⟩)
      (fun m ↦ hxk (ψ m)) (fun m ↦ hzk (ψ m)) hlim_x hlim_z
  have hx_comp : x ∈ connectedComponentIn F₁ z := by
    rw [← connectedComponentIn_eq hz_comp_x]; exact mem_connectedComponentIn hxF₁
  have hy_comp : y ∈ connectedComponentIn F₂ z :=
    mem_connectedComponentIn_of_chain_segments hF₂c hzF₂ hyF₂ (hφ.comp hψ)
      (fun m ↦ E' (ψ m)) (fun m ↦ hmesh' (ψ m)) (fun m ↦ u' (ψ m)) (fun m ↦ b' (ψ m))
      (fun m ↦ hub' (ψ m))
      (fun m i hui hib p hp ↦ mem_iUnion₂.mpr ⟨w' (ψ m) i, hright' (ψ m) i hui hib,
        subset_closure (hsub' (ψ m) i (subset_closure hp))⟩)
      (fun m ↦ hzk (ψ m)) (fun m ↦ hyk (ψ m)) hlim_z hlim_y
  rcases hNest (connectedComponentIn F₁ z) (connectedComponentIn F₂ z)
      (isClosed_connectedComponentIn_of_isClosed hF₁c z).isCompact
      isPreconnected_connectedComponentIn
      (isClosed_connectedComponentIn_of_isClosed hF₂c z).isCompact
      isPreconnected_connectedComponentIn
      ⟨z, mem_connectedComponentIn hzF₁, mem_connectedComponentIn hzF₂⟩ with h12 | h21
  · exact hx_notF₂ (connectedComponentIn_subset F₂ z (h12 hx_comp))
  · exact hy_notF₁ (connectedComponentIn_subset F₁ z (h21 hy_comp))

/-- Extract a strictly increasing enumeration of any infinite subset of `ℕ`. -/
private theorem exists_strictMono_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, φ k ∈ S := by
  have h0 : ∃ n, n ∈ S := hS.nonempty
  let step : ℕ → ℕ := fun m ↦ Classical.choose (hS.exists_gt m)
  have hstep : ∀ m, step m ∈ S ∧ m < step m := fun m ↦ Classical.choose_spec (hS.exists_gt m)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose h0) (fun _ prev ↦ step prev)
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ (hstep (φ k)).2, fun k ↦ ?_⟩
  cases k with
  | zero => exact Classical.choose_spec h0
  | succ k => exact (hstep (φ k)).1

/-- On a compact metric continuum with nested subcontinua, every sufficiently fine refinement walk
into a taut covering chain `D` is automatically 2-crooked. -/
private theorem TautCoverChain.exists_twoCrooked_mesh {X : Type*} [MetricSpace X] [CompactSpace X]
    (hNest : HasNestedSubcontinua X) (D : TautCoverChain X) :
    ∃ δ > 0, ∀ (E : TautCoverChain X) (w : Fin E.length → Fin D.length),
      E.HasMesh δ → IsWalk w → (∀ t, closure (E.link t) ⊆ D.link (w t)) → TwoCrooked w := by
  by_contra hbad
  push Not at hbad
  have hseq : ∀ n : ℕ, ∃ (E : TautCoverChain X) (w : Fin E.length → Fin D.length),
      E.HasMesh (1 / (n + 1 : ℝ)) ∧ IsWalk w ∧
      (∀ t, closure (E.link t) ⊆ D.link (w t)) ∧ ¬TwoCrooked w :=
    fun n ↦ hbad (1 / (n + 1 : ℝ)) (by positivity)
  choose E w hEmesh hwWalk hwSub hnotCr using hseq
  have hbadPair : ∀ n : ℕ, ∃ (dir : Bool) (r s : Fin D.length) (a b : Fin (E n).length),
      a ≤ b ∧ w n a = r ∧ w n b = s ∧
      (dir = false → r.val + 4 ≤ s.val ∧
        ∀ u v : Fin (E n).length, a ≤ u → u ≤ v → v ≤ b →
          ¬(s.val ≤ (w n u).val + 2 ∧ (w n v).val ≤ r.val + 2)) ∧
      (dir = true → s.val + 4 ≤ r.val ∧
        ∀ u v : Fin (E n).length, a ≤ u → u ≤ v → v ≤ b →
          ¬((w n u).val ≤ s.val + 2 ∧ r.val ≤ (w n v).val + 2)) := by
    intro n
    have h := hnotCr n
    unfold TwoCrooked at h
    push Not at h
    obtain ⟨a, b, hab, hfail⟩ := h
    by_cases h1 : (w n a).val + 4 ≤ (w n b).val ∧
        ∀ u v : Fin (E n).length, a ≤ u → u ≤ v → v ≤ b →
          ¬((w n b).val ≤ (w n u).val + 2 ∧ (w n v).val ≤ (w n a).val + 2)
    · exact ⟨false, w n a, w n b, a, b, hab, rfl, rfl, fun _ ↦ h1, fun hf ↦ by cases hf⟩
    · have h2 : (w n b).val + 4 ≤ (w n a).val ∧
          ∀ u v : Fin (E n).length, a ≤ u → u ≤ v → v ≤ b →
            ¬((w n u).val ≤ (w n b).val + 2 ∧ (w n a).val ≤ (w n v).val + 2) := by
        have hup : (w n a).val + 4 ≤ (w n b).val →
            ∃ u v : Fin (E n).length, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
              (w n b).val ≤ (w n u).val + 2 ∧ (w n v).val ≤ (w n a).val + 2 := by
          intro hgap; by_contra hno; push Not at hno
          exact h1 ⟨hgap, fun u v hau huv hvb ⟨p1, p2⟩ ↦ not_le.mpr (hno u v hau huv hvb p1) p2⟩
        have hdn := hfail hup
        exact ⟨hdn.1, fun u v hau huv hvb ⟨p1, p2⟩ ↦ not_le.mpr (hdn.2 u v hau huv hvb p1) p2⟩
      exact ⟨true, w n a, w n b, a, b, hab, rfl, rfl, (fun hf ↦ by cases hf), fun _ ↦ h2⟩
  choose dir r s a b hab hwa hwb hfalse htrue using hbadPair
  have hinf : ∃ triple : Bool × Fin D.length × Fin D.length,
      {n : ℕ | (dir n, r n, s n) = triple}.Infinite := by
    by_contra hfin
    push Not at hfin
    have huniv : (univ : Set ℕ) =
        ⋃ triple : Bool × Fin D.length × Fin D.length, {n : ℕ | (dir n, r n, s n) = triple} := by
      ext n; simp
    exact Set.infinite_univ (huniv ▸ Set.finite_iUnion hfin)
  obtain ⟨⟨dir₀, r₀, s₀⟩, htriple⟩ := hinf
  obtain ⟨φ, hφ, hφ_in⟩ := exists_strictMono_of_infinite htriple
  have hφ_mem : ∀ k, dir (φ k) = dir₀ ∧ r (φ k) = r₀ ∧ s (φ k) = s₀ := fun k ↦ by
    have h := hφ_in k
    exact ⟨congrArg Prod.fst h, congrArg (fun p ↦ p.2.1) h, congrArg (fun p ↦ p.2.2) h⟩
  cases dir₀
  · have hgap0 : r₀.val + 4 ≤ s₀.val := by
      have ⟨hd, hr, hs⟩ := hφ_mem 0
      simpa [hr, hs] using (hfalse (φ 0) hd).1
    exact twoCrooked_upward_contra hNest D hgap0 hφ (fun k ↦ E (φ k)) (fun k ↦ w (φ k))
      (fun k ↦ a (φ k)) (fun k ↦ b (φ k))
      (fun k ↦ hEmesh (φ k)) (fun k ↦ hwWalk (φ k)) (fun k ↦ hwSub (φ k))
      (fun k ↦ hab (φ k)) (fun k ↦ (hwa (φ k)).trans (hφ_mem k).2.1)
      (fun k ↦ (hwb (φ k)).trans (hφ_mem k).2.2)
      (fun k u v hau huv hvb ↦ by
        have ⟨hd, hr, hs⟩ := hφ_mem k
        simpa [hr, hs] using (hfalse (φ k) hd).2 u v hau huv hvb)
  · have hgap0 : s₀.val + 4 ≤ r₀.val := by
      have ⟨hd, hr, hs⟩ := hφ_mem 0
      simpa [hr, hs] using (htrue (φ 0) hd).1
    let revIdx : ∀ k, Fin (E (φ k)).rev.length → Fin (E (φ k)).length := fun k i ↦
      ⟨(E (φ k)).length - 1 - i.val, by
        have hi : i.val < (E (φ k)).length := i.isLt; omega⟩
    let E' : ℕ → TautCoverChain X := fun k ↦ (E (φ k)).rev
    let w' : ∀ k, Fin (E' k).length → Fin D.length := fun k i ↦ w (φ k) (revIdx k i)
    let a' : ∀ k, Fin (E' k).length := fun k ↦
      ⟨(E (φ k)).length - 1 - (b (φ k)).val, by
        have hb := (b (φ k)).isLt; change _ < (E (φ k)).length; omega⟩
    let b' : ∀ k, Fin (E' k).length := fun k ↦
      ⟨(E (φ k)).length - 1 - (a (φ k)).val, by
        have ha := (a (φ k)).isLt; change _ < (E (φ k)).length; omega⟩
    have hrev_inv : ∀ k (i : Fin (E (φ k)).length),
        revIdx k ⟨(E (φ k)).length - 1 - i.val, by
          have hi := i.isLt; change _ < (E (φ k)).length; omega⟩ = i := fun k i ↦
      Fin.ext (by dsimp [revIdx]; have := i.isLt; omega)
    refine twoCrooked_upward_contra hNest D hgap0 hφ E' w' a' b'
      (fun k ↦ TautCoverChain.rev_hasMesh (hEmesh (φ k)))
      (fun k i hi ↦ ?_)
      (fun k t ↦ hwSub (φ k) (revIdx k t))
      (fun k ↦ by
        change (E (φ k)).length - 1 - (b (φ k)).val ≤ (E (φ k)).length - 1 - (a (φ k)).val
        have : (a (φ k)).val ≤ (b (φ k)).val := hab (φ k)
        omega)
      (fun k ↦ by dsimp [w', a']; rw [hrev_inv k (b (φ k)), hwb (φ k), (hφ_mem k).2.2])
      (fun k ↦ by dsimp [w', b']; rw [hrev_inv k (a (φ k)), hwa (φ k), (hφ_mem k).2.1])
      (fun k u v hau huv hvb ⟨h1, h2⟩ ↦ ?_)
    · have hi' : i + 1 < (E (φ k)).length := hi
      exact (hwWalk (φ k)).adj
        (i := revIdx k ⟨i, by change i < (E (φ k)).length; omega⟩)
        (j := revIdx k ⟨i + 1, hi⟩)
        (by dsimp [revIdx]; omega) (by dsimp [revIdx]; omega)
    · have ⟨hd, hr, hs⟩ := hφ_mem k
      have hbadk := (htrue (φ k) hd).2 (revIdx k v) (revIdx k u)
        (by
          change (a (φ k)).val ≤ (E (φ k)).length - 1 - v.val
          have hv : v.val ≤ (E (φ k)).length - 1 - (a (φ k)).val := hvb
          have ha := (a (φ k)).isLt; omega)
        (by
          change (E (φ k)).length - 1 - v.val ≤ (E (φ k)).length - 1 - u.val
          have huv' : u.val ≤ v.val := huv; omega)
        (by
          change (E (φ k)).length - 1 - u.val ≤ (b (φ k)).val
          have hu : (E (φ k)).length - 1 - (b (φ k)).val ≤ u.val := hau
          have hb := (b (φ k)).isLt; omega)
      rw [hr, hs] at hbadk
      exact hbadk ⟨h2, h1⟩

/-! ### 4. Finite N-fold combinatorics and zero-error pattern realization -/

/-- The canonical 3-leg N-fold walk `0 → k → j → N` from `Fin (N + 2*(k-j) + 1)` to `Fin (N+1)`. -/
private def nFold (N k j : ℕ) (hjk : j < k) (hkN : k ≤ N) :
    Fin (N + 2 * (k - j) + 1) → Fin (N + 1) := fun s ↦
  if h1 : s.val ≤ k then ⟨s.val, by omega⟩
  else if h2 : s.val ≤ 2 * k - j then ⟨2 * k - s.val, by omega⟩
  else ⟨s.val - 2 * (k - j), by omega⟩

private theorem nFold_isWalk (N k j : ℕ) (hjk : j < k) (hkN : k ≤ N) :
    IsWalk (nFold N k j hjk hkN) := by
  intro i hi
  unfold nFold
  dsimp only
  split_ifs <;> dsimp only <;> omega

private theorem nFold_zero (N k j : ℕ) (hjk : j < k) (hkN : k ≤ N) :
    (nFold N k j hjk hkN ⟨0, by omega⟩).val = 0 := by
  unfold nFold; simp

private theorem nFold_last (N k j : ℕ) (hjk : j < k) (hkN : k ≤ N) :
    (nFold N k j hjk hkN ⟨N + 2 * (k - j), by omega⟩).val = N := by
  unfold nFold
  dsimp only
  split_ifs <;> dsimp only <;> omega

/-- The first leg is clipped at its upper endpoint. -/
private theorem nFold_leg1 {N k j : ℕ} (hjk : j < k) (hkN : k ≤ N)
    (x : ℕ) {s : Fin (N + 2 * (k - j) + 1)} (hs : s.val = min x k) :
    (nFold N k j hjk hkN s).val = min x k := by
  unfold nFold
  split_ifs <;> dsimp only <;> omega

/-- The middle leg reflects the clipped coordinate. -/
private theorem nFold_leg2 {N k j : ℕ} (hjk : j < k) (hkN : k ≤ N)
    (x : ℕ) {s : Fin (N + 2 * (k - j) + 1)} (hs : s.val = 2 * k - max j (min x k)) :
    (nFold N k j hjk hkN s).val = max j (min x k) := by
  unfold nFold
  split_ifs <;> dsimp only <;> omega

/-- The final leg translates the coordinate clipped at its lower endpoint. -/
private theorem nFold_leg3 {N k j : ℕ} (hjk : j < k) (hkN : k ≤ N)
    (x : ℕ) {s : Fin (N + 2 * (k - j) + 1)} (hs : s.val = 2 * (k - j) + max j x) :
    (nFold N k j hjk hkN s).val = max j x := by
  unfold nFold
  split_ifs <;> dsimp only <;> omega

/-- A 1-Lipschitz walk hitting `0` and `M - 1` is surjective onto `Fin M`. -/
private theorem IsWalk.surjective_of_endpoints {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    {f : Fin L → Fin M} (hf : IsWalk f)
    (h0 : (f ⟨0, by omega⟩).val = 0) (h1 : (f ⟨L - 1, by omega⟩).val = M - 1) :
    Function.Surjective f := by
  intro y
  have hy0 : (f ⟨0, by omega⟩).val ≤ y.val := by omega
  have hy1 : y.val ≤ (f ⟨L - 1, by omega⟩).val := by have := y.isLt; omega
  obtain ⟨t, _, _, ht⟩ := hf.intermediate_up (a := ⟨0, by omega⟩) (b := ⟨L - 1, by omega⟩)
    (Nat.zero_le _) hy0 hy1
  exact ⟨t, Fin.ext ht⟩

/-- Gluing two functions on `[t₀, L - 1]` at a cut point `c` preserves the 1-Lipschitz step
condition whenever the two functions agree at `c`. -/
private theorem isWalk_glue {L M : ℕ} {t₀ c : Fin L} {f g : Fin L → Fin M}
    (hfg : f c = g c)
    (hf : ∀ i (hi : i + 1 < L), t₀.val ≤ i → i + 1 ≤ c.val →
      (f ⟨i, by omega⟩).val ≤ (f ⟨i + 1, hi⟩).val + 1 ∧
      (f ⟨i + 1, hi⟩).val ≤ (f ⟨i, by omega⟩).val + 1)
    (hg : ∀ i (hi : i + 1 < L), c.val ≤ i →
      (g ⟨i, by omega⟩).val ≤ (g ⟨i + 1, hi⟩).val + 1 ∧
      (g ⟨i + 1, hi⟩).val ≤ (g ⟨i, by omega⟩).val + 1) :
    ∀ i (hi : i + 1 < L), t₀.val ≤ i →
      ((if (⟨i, by omega⟩ : Fin L) ≤ c then f ⟨i, by omega⟩ else g ⟨i, by omega⟩).val ≤
       (if (⟨i + 1, hi⟩ : Fin L) ≤ c then f ⟨i + 1, hi⟩ else g ⟨i + 1, hi⟩).val + 1) ∧
      ((if (⟨i + 1, hi⟩ : Fin L) ≤ c then f ⟨i + 1, hi⟩ else g ⟨i + 1, hi⟩).val ≤
       (if (⟨i, by omega⟩ : Fin L) ≤ c then f ⟨i, by omega⟩ else g ⟨i, by omega⟩).val + 1) := by
  intro i hi ht₀i
  by_cases hB : (⟨i + 1, hi⟩ : Fin L) ≤ c
  · have hA : (⟨i, by omega⟩ : Fin L) ≤ c := le_trans (show i ≤ i + 1 by omega) hB
    simp only [hA, hB, ↓reduceIte]
    exact hf i hi ht₀i hB
  · by_cases hA : (⟨i, by omega⟩ : Fin L) ≤ c
    · have hAc : (⟨i, by omega⟩ : Fin L) = c := Fin.ext (by
        have h1 : i ≤ c.val := hA; have h2 : ¬(i + 1 ≤ c.val) := hB; dsimp only; omega)
      simp only [hA, hB, ↓reduceIte]
      rw [hAc, hfg, ← hAc]
      exact hg i hi (by have : i = c.val := congrArg Fin.val hAc; omega)
    · simp only [hA, hB, ↓reduceIte]
      exact hg i hi (by have : ¬(i ≤ c.val) := hA; omega)

/-- Helper: one upward-crossing step (`mode = false`) of lifting a 2-crooked walk through
`nFold N K J`. -/
private theorem nFold_lift_step_false {N K J L : ℕ} (hJ : 2 ≤ J) (hJK : J < K) (hKN : K + 2 ≤ N)
    (hL : 2 ≤ L) {w : Fin L → Fin (N + 1)} (hw : IsWalk w) (hcr : TwoCrooked w)
    (hw1 : (w ⟨L - 1, by omega⟩).val = N) (t₀ : Fin L) (ht₀A : (w t₀).val ≤ J - 2)
    (ih : ∀ (t₁ : Fin L), t₀.val < t₁.val → K + 2 ≤ (w t₁).val →
      ∃ Ψ : Fin L → Fin (N + 2 * (K - J) + 1),
        (Ψ t₁).val = 2 * (K - J) + (w t₁).val ∧
        (Ψ ⟨L - 1, by omega⟩).val = N + 2 * (K - J) ∧
        (∀ i (hi : i + 1 < L), t₁.val ≤ i →
          (Ψ ⟨i, by omega⟩).val ≤ (Ψ ⟨i + 1, hi⟩).val + 1 ∧
          (Ψ ⟨i + 1, hi⟩).val ≤ (Ψ ⟨i, by omega⟩).val + 1) ∧
        (∀ t : Fin L, t₁ ≤ t →
          (w t).val ≤ (nFold N K J hJK (by omega) (Ψ t)).val + 2 ∧
          (nFold N K J hJK (by omega) (Ψ t)).val ≤ (w t).val + 2)) :
    ∃ Ψ : Fin L → Fin (N + 2 * (K - J) + 1),
      (Ψ t₀).val = (w t₀).val ∧
      (Ψ ⟨L - 1, by omega⟩).val = N + 2 * (K - J) ∧
      (∀ i (hi : i + 1 < L), t₀.val ≤ i →
        (Ψ ⟨i, by omega⟩).val ≤ (Ψ ⟨i + 1, hi⟩).val + 1 ∧
        (Ψ ⟨i + 1, hi⟩).val ≤ (Ψ ⟨i, by omega⟩).val + 1) ∧
      (∀ t : Fin L, t₀ ≤ t →
        (w t).val ≤ (nFold N K J hJK (by omega) (Ψ t)).val + 2 ∧
        (nFold N K J hJK (by omega) (Ψ t)).val ≤ (w t).val + 2) := by
  let M : ℕ := N + 2 * (K - J) + 1
  let leg1 : Fin L → Fin M := fun t ↦ ⟨min (w t).val K, by omega⟩
  let leg2 : Fin L → Fin M := fun t ↦ ⟨2 * K - max J (min (w t).val K), by omega⟩
  let leg3 : Fin L → Fin M := fun t ↦ ⟨2 * (K - J) + max J (w t).val, by have := (w t).isLt; omega⟩
  let SB : Finset (Fin L) := Finset.univ.filter (fun t ↦ t₀ ≤ t ∧ K + 2 ≤ (w t).val)
  have hlastSB : (⟨L - 1, by omega⟩ : Fin L) ∈ SB := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by change t₀.val ≤ L - 1; have := t₀.isLt; omega, by rw [hw1]; omega⟩
  let t₁ := SB.min' ⟨_, hlastSB⟩
  obtain ⟨_, ht₀t₁, hwt₁_ge⟩ := Finset.mem_filter.mp (Finset.min'_mem SB ⟨_, hlastSB⟩)
  have ht₀_lt_t₁ : t₀.val < t₁.val :=
    lt_of_le_of_ne ht₀t₁ (Fin.val_ne_of_ne fun h ↦ by
      have hge : K + 2 ≤ (w t₁).val := hwt₁_ge; rw [← h] at hge; omega)
  have hlt_B : ∀ t : Fin L, t₀ ≤ t → t < t₁ → (w t).val < K + 2 := by
    intro t h1 h2; by_contra hge
    have hle : t₁.val ≤ t.val := Finset.min'_le SB t
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, not_lt.mp hge⟩)
    have hlt' : t.val < t₁.val := h2; omega
  have hwt₁_eq : (w t₁).val = K + 2 := by
    let t1p : Fin L := ⟨t₁.val - 1, by have := t₁.isLt; omega⟩
    have hp := hlt_B t1p (by change t₀.val ≤ t₁.val - 1; omega)
      (by change t₁.val - 1 < t₁.val; omega)
    have hadj := hw.adj (i := t1p) (j := t₁) (by dsimp [t1p]; omega) (by dsimp [t1p]; omega)
    have h1 := hadj.1; have h2 := hadj.2; have hge : K + 2 ≤ (w t₁).val := hwt₁_ge; omega
  let SA : Finset (Fin L) := Finset.univ.filter (fun t ↦ t₀ ≤ t ∧ t ≤ t₁ ∧ (w t).val ≤ J - 2)
  have ht₀SA : t₀ ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ht₀t₁, ht₀A⟩
  let a := SA.max' ⟨t₀, ht₀SA⟩
  obtain ⟨_, ht₀a, hat₁, hwa_le⟩ := Finset.mem_filter.mp (Finset.max'_mem SA ⟨t₀, ht₀SA⟩)
  have ha_lt_t₁ : a.val < t₁.val :=
    lt_of_le_of_ne hat₁ (Fin.val_ne_of_ne fun h ↦ by
      have hle : (w a).val ≤ J - 2 := hwa_le; rw [h, hwt₁_eq] at hle; omega)
  have hgt_A : ∀ t : Fin L, a < t → t ≤ t₁ → J - 2 < (w t).val := by
    intro t h1 h2; by_contra hle
    have hle' : t.val ≤ a.val := Finset.le_max' SA t
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans ht₀a h1.le, h2, not_lt.mp hle⟩)
    have hlt' : a.val < t.val := h1; omega
  have hwa_eq : (w a).val = J - 2 := by
    let an : Fin L := ⟨a.val + 1, by have := t₁.isLt; omega⟩
    have hn := hgt_A an (by change a.val < a.val + 1; omega) (by change a.val + 1 ≤ t₁.val; omega)
    have hadj := hw.adj (i := a) (j := an) (by dsimp [an]; omega) (by dsimp [an]; omega)
    have h1 := hadj.1; have h2 := hadj.2; have hle : (w a).val ≤ J - 2 := hwa_le; omega
  obtain ⟨u, v, hau, huv, hvt₁, hwu, hwv⟩ := (hcr a t₁ hat₁).1 (by rw [hwa_eq, hwt₁_eq]; omega)
  rw [hwt₁_eq] at hwu; rw [hwa_eq] at hwv
  have hu_lt_t₁ : u.val < t₁.val :=
    lt_of_le_of_ne (le_trans huv hvt₁) (Fin.val_ne_of_ne fun h ↦ by
      have hv_eq : v = t₁ := le_antisymm hvt₁ (h ▸ huv); rw [hv_eq, hwt₁_eq] at hwv; omega)
  have hv_lt_t₁ : v.val < t₁.val :=
    lt_of_le_of_ne hvt₁ (Fin.val_ne_of_ne fun h ↦ by rw [h, hwt₁_eq] at hwv; omega)
  obtain ⟨Ψ_rec, hrec0, hrecL, hrecW, hrecE⟩ := ih t₁ ht₀_lt_t₁ (by omega)
  let f34 : Fin L → Fin M := fun t ↦ if t ≤ t₁ then leg3 t else Ψ_rec t
  let f234 : Fin L → Fin M := fun t ↦ if t ≤ v then leg2 t else f34 t
  let Ψ : Fin L → Fin M := fun t ↦ if t ≤ u then leg1 t else f234 t
  have h34_walk : ∀ i (hi : i + 1 < L), t₀.val ≤ i →
      (f34 ⟨i, by omega⟩).val ≤ (f34 ⟨i + 1, hi⟩).val + 1 ∧
      (f34 ⟨i + 1, hi⟩).val ≤ (f34 ⟨i, by omega⟩).val + 1 :=
    isWalk_glue (f := leg3) (g := Ψ_rec) (c := t₁)
      (Fin.ext (by dsimp [leg3]; rw [hrec0]; omega))
      (fun i hi _ _ ↦ by have ⟨h1, h2⟩ := hw i hi; dsimp [leg3]; omega) hrecW
  have h234_walk : ∀ i (hi : i + 1 < L), t₀.val ≤ i →
      (f234 ⟨i, by omega⟩).val ≤ (f234 ⟨i + 1, hi⟩).val + 1 ∧
      (f234 ⟨i + 1, hi⟩).val ≤ (f234 ⟨i, by omega⟩).val + 1 :=
    isWalk_glue (f := leg2) (g := f34) (c := v)
      (Fin.ext (by dsimp [f34]; simp only [hvt₁, ↓reduceIte]; dsimp [leg2, leg3]; omega))
      (fun i hi _ _ ↦ by have ⟨h1, h2⟩ := hw i hi; dsimp [leg2]; omega)
      (fun i hi hvi ↦ h34_walk i hi
        (by have : t₀.val ≤ v.val := le_trans ht₀a (le_trans hau huv); omega))
  have hΨ_walk : ∀ i (hi : i + 1 < L), t₀.val ≤ i →
      (Ψ ⟨i, by omega⟩).val ≤ (Ψ ⟨i + 1, hi⟩).val + 1 ∧
      (Ψ ⟨i + 1, hi⟩).val ≤ (Ψ ⟨i, by omega⟩).val + 1 :=
    isWalk_glue (f := leg1) (g := f234) (c := u)
      (Fin.ext (by dsimp [f234]; simp only [huv, ↓reduceIte]; dsimp [leg1, leg2]; omega))
      (fun i hi _ _ ↦ by have ⟨h1, h2⟩ := hw i hi; dsimp [leg1]; omega)
      (fun i hi hui ↦ h234_walk i hi (by have : t₀.val ≤ u.val := le_trans ht₀a hau; omega))
  refine ⟨Ψ, ?_, ?_, hΨ_walk, ?_⟩
  · have ht₀u : t₀ ≤ u := le_trans ht₀a hau
    dsimp [Ψ]; simp only [ht₀u, ↓reduceIte]; dsimp [leg1]; omega
  · by_cases ht₁L : t₁.val = L - 1
    · have heq : (⟨L - 1, by omega⟩ : Fin L) = t₁ := Fin.ext ht₁L.symm
      rw [heq]; dsimp [Ψ, f234, f34]
      have h1 : ¬(t₁ ≤ u) := not_le.mpr hu_lt_t₁
      have h2 : ¬(t₁ ≤ v) := not_le.mpr hv_lt_t₁
      simp only [h1, h2, le_rfl, ↓reduceIte]
      have hleg3 : (leg3 t₁).val = (Ψ_rec t₁).val := by dsimp [leg3]; rw [hrec0]; omega
      rw [hleg3, ← heq, hrecL]
    · have ht₁lt : t₁.val < L - 1 := by have := t₁.isLt; omega
      have h1 : ¬((⟨L - 1, by omega⟩ : Fin L) ≤ u) := by change ¬(L - 1 ≤ u.val); omega
      have h2 : ¬((⟨L - 1, by omega⟩ : Fin L) ≤ v) := by change ¬(L - 1 ≤ v.val); omega
      have h3 : ¬((⟨L - 1, by omega⟩ : Fin L) ≤ t₁) := by change ¬(L - 1 ≤ t₁.val); omega
      dsimp [Ψ, f234, f34]
      simp only [h1, h2, h3, ↓reduceIte, hrecL]
  · intro t ht₀t
    dsimp [Ψ, f234, f34]
    by_cases htu : t ≤ u
    · simp only [htu, ↓reduceIte]
      have hval : (nFold N K J hJK (by omega) (leg1 t)).val = min (w t).val K := by
        exact nFold_leg1 hJK ((Nat.le_add_right K 2).trans hKN) (w t).val rfl
      rw [hval]; have := hlt_B t ht₀t (lt_of_le_of_lt htu hu_lt_t₁); omega
    · simp only [htu, ↓reduceIte]
      by_cases htv : t ≤ v
      · simp only [htv, ↓reduceIte]
        have hval : (nFold N K J hJK (by omega) (leg2 t)).val = max J (min (w t).val K) := by
          exact nFold_leg2 hJK ((Nat.le_add_right K 2).trans hKN) (w t).val rfl
        rw [hval]
        have hlt := hlt_B t ht₀t (lt_of_le_of_lt htv hv_lt_t₁)
        have hgt := hgt_A t (lt_of_le_of_lt hau (not_le.mp htu)) (le_trans htv hvt₁)
        omega
      · simp only [htv, ↓reduceIte]
        by_cases htt₁ : t ≤ t₁
        · simp only [htt₁, ↓reduceIte]
          have hval : (nFold N K J hJK (by omega) (leg3 t)).val = max J (w t).val := by
            exact nFold_leg3 hJK ((Nat.le_add_right K 2).trans hKN) (w t).val rfl
          rw [hval]
          have hgt := hgt_A t (lt_of_le_of_lt (le_trans hau huv) (not_le.mp htv)) htt₁
          omega
        · simp only [htt₁, ↓reduceIte]; exact hrecE t (not_le.mp htt₁).le

/-- Helper: one downward-crossing step (`mode = true`) of lifting a 2-crooked walk through
`nFold N K J`. -/
private theorem nFold_lift_step_true {N K J L : ℕ} (hJ : 2 ≤ J) (hJK : J < K) (hKN : K + 2 ≤ N)
    (hL : 2 ≤ L) {w : Fin L → Fin (N + 1)} (hw : IsWalk w) (hcr : TwoCrooked w)
    (hw1 : (w ⟨L - 1, by omega⟩).val = N) (t₀ : Fin L) (ht₀B : K + 2 ≤ (w t₀).val)
    (ih : ∀ (t₁ : Fin L), t₀.val < t₁.val → (w t₁).val ≤ J - 2 →
      ∃ Ψ : Fin L → Fin (N + 2 * (K - J) + 1),
        (Ψ t₁).val = (w t₁).val ∧
        (Ψ ⟨L - 1, by omega⟩).val = N + 2 * (K - J) ∧
        (∀ i (hi : i + 1 < L), t₁.val ≤ i →
          (Ψ ⟨i, by omega⟩).val ≤ (Ψ ⟨i + 1, hi⟩).val + 1 ∧
          (Ψ ⟨i + 1, hi⟩).val ≤ (Ψ ⟨i, by omega⟩).val + 1) ∧
        (∀ t : Fin L, t₁ ≤ t →
          (w t).val ≤ (nFold N K J hJK (by omega) (Ψ t)).val + 2 ∧
          (nFold N K J hJK (by omega) (Ψ t)).val ≤ (w t).val + 2)) :
    ∃ Ψ : Fin L → Fin (N + 2 * (K - J) + 1),
      (Ψ t₀).val = 2 * (K - J) + (w t₀).val ∧
      (Ψ ⟨L - 1, by omega⟩).val = N + 2 * (K - J) ∧
      (∀ i (hi : i + 1 < L), t₀.val ≤ i →
        (Ψ ⟨i, by omega⟩).val ≤ (Ψ ⟨i + 1, hi⟩).val + 1 ∧
        (Ψ ⟨i + 1, hi⟩).val ≤ (Ψ ⟨i, by omega⟩).val + 1) ∧
      (∀ t : Fin L, t₀ ≤ t →
        (w t).val ≤ (nFold N K J hJK (by omega) (Ψ t)).val + 2 ∧
        (nFold N K J hJK (by omega) (Ψ t)).val ≤ (w t).val + 2) := by
  let M : ℕ := N + 2 * (K - J) + 1
  let leg1 : Fin L → Fin M := fun t ↦ ⟨min (w t).val K, by omega⟩
  let leg2 : Fin L → Fin M := fun t ↦ ⟨2 * K - max J (min (w t).val K), by omega⟩
  let leg3 : Fin L → Fin M := fun t ↦ ⟨2 * (K - J) + max J (w t).val, by have := (w t).isLt; omega⟩
  let SA : Finset (Fin L) := Finset.univ.filter (fun t ↦ t₀ ≤ t ∧ (w t).val ≤ J - 2)
  by_cases hSA : SA.Nonempty
  · let t₁ := SA.min' hSA
    obtain ⟨_, ht₀t₁, hwt₁_le⟩ := Finset.mem_filter.mp (Finset.min'_mem SA hSA)
    have ht₀_lt_t₁ : t₀.val < t₁.val :=
      lt_of_le_of_ne ht₀t₁ (Fin.val_ne_of_ne fun h ↦ by
        have hle : (w t₁).val ≤ J - 2 := hwt₁_le; rw [← h] at hle; omega)
    have hgt_A : ∀ t : Fin L, t₀ ≤ t → t < t₁ → J - 2 < (w t).val := by
      intro t h1 h2; by_contra hle
      have hle' : t₁.val ≤ t.val := Finset.min'_le SA t
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, not_lt.mp hle⟩)
      have hlt' : t.val < t₁.val := h2; omega
    have hwt₁_eq : (w t₁).val = J - 2 := by
      let t1p : Fin L := ⟨t₁.val - 1, by have := t₁.isLt; omega⟩
      have hp := hgt_A t1p (by change t₀.val ≤ t₁.val - 1; omega)
        (by change t₁.val - 1 < t₁.val; omega)
      have hadj := hw.adj (i := t1p) (j := t₁) (by dsimp [t1p]; omega) (by dsimp [t1p]; omega)
      have h1 := hadj.1; have h2 := hadj.2; have hle : (w t₁).val ≤ J - 2 := hwt₁_le; omega
    let SB : Finset (Fin L) := Finset.univ.filter (fun t ↦ t₀ ≤ t ∧ t ≤ t₁ ∧ K + 2 ≤ (w t).val)
    have ht₀SB : t₀ ∈ SB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ht₀t₁, ht₀B⟩
    let b := SB.max' ⟨t₀, ht₀SB⟩
    obtain ⟨_, ht₀b, hbt₁, hwb_ge⟩ := Finset.mem_filter.mp (Finset.max'_mem SB ⟨t₀, ht₀SB⟩)
    have hb_lt_t₁ : b.val < t₁.val :=
      lt_of_le_of_ne hbt₁ (Fin.val_ne_of_ne fun h ↦ by
        have hge : K + 2 ≤ (w b).val := hwb_ge; rw [h, hwt₁_eq] at hge; omega)
    have hlt_B : ∀ t : Fin L, b < t → t ≤ t₁ → (w t).val < K + 2 := by
      intro t h1 h2; by_contra hge
      have hle' : t.val ≤ b.val := Finset.le_max' SB t
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans ht₀b h1.le, h2, not_lt.mp hge⟩)
      have hlt' : b.val < t.val := h1; omega
    have hwb_eq : (w b).val = K + 2 := by
      let bn : Fin L := ⟨b.val + 1, by have := t₁.isLt; omega⟩
      have hn := hlt_B bn (by change b.val < b.val + 1; omega) (by change b.val + 1 ≤ t₁.val; omega)
      have hadj := hw.adj (i := b) (j := bn) (by dsimp [bn]; omega) (by dsimp [bn]; omega)
      have h1 := hadj.1; have h2 := hadj.2; have hge : K + 2 ≤ (w b).val := hwb_ge; omega
    obtain ⟨u, v, hbu, huv, hvt₁, hwu, hwv⟩ := (hcr b t₁ hbt₁).2 (by rw [hwb_eq, hwt₁_eq]; omega)
    rw [hwt₁_eq] at hwu; rw [hwb_eq] at hwv
    have hu_lt_t₁ : u.val < t₁.val :=
      lt_of_le_of_ne (le_trans huv hvt₁) (Fin.val_ne_of_ne fun h ↦ by
        have hv_eq : v = t₁ := le_antisymm hvt₁ (h ▸ huv); rw [hv_eq, hwt₁_eq] at hwv; omega)
    have hv_lt_t₁ : v.val < t₁.val :=
      lt_of_le_of_ne hvt₁ (Fin.val_ne_of_ne fun h ↦ by rw [h, hwt₁_eq] at hwv; omega)
    obtain ⟨Ψ_rec, hrec0, hrecL, hrecW, hrecE⟩ := ih t₁ ht₀_lt_t₁ (by omega)
    let f14 : Fin L → Fin M := fun t ↦ if t ≤ t₁ then leg1 t else Ψ_rec t
    let f214 : Fin L → Fin M := fun t ↦ if t ≤ v then leg2 t else f14 t
    let Ψ : Fin L → Fin M := fun t ↦ if t ≤ u then leg3 t else f214 t
    have h14_walk : ∀ i (hi : i + 1 < L), t₀.val ≤ i →
        (f14 ⟨i, by omega⟩).val ≤ (f14 ⟨i + 1, hi⟩).val + 1 ∧
        (f14 ⟨i + 1, hi⟩).val ≤ (f14 ⟨i, by omega⟩).val + 1 :=
      isWalk_glue (f := leg1) (g := Ψ_rec) (c := t₁)
        (Fin.ext (by dsimp [leg1]; rw [hrec0]; omega))
        (fun i hi _ _ ↦ by have ⟨h1, h2⟩ := hw i hi; dsimp [leg1]; omega) hrecW
    have h214_walk : ∀ i (hi : i + 1 < L), t₀.val ≤ i →
        (f214 ⟨i, by omega⟩).val ≤ (f214 ⟨i + 1, hi⟩).val + 1 ∧
        (f214 ⟨i + 1, hi⟩).val ≤ (f214 ⟨i, by omega⟩).val + 1 :=
      isWalk_glue (f := leg2) (g := f14) (c := v)
        (Fin.ext (by dsimp [f14]; simp only [hvt₁, ↓reduceIte]; dsimp [leg2, leg1]; omega))
        (fun i hi _ _ ↦ by have ⟨h1, h2⟩ := hw i hi; dsimp [leg2]; omega)
        (fun i hi hvi ↦ h14_walk i hi
          (by have : t₀.val ≤ v.val := le_trans ht₀b (le_trans hbu huv); omega))
    have hΨ_walk : ∀ i (hi : i + 1 < L), t₀.val ≤ i →
        (Ψ ⟨i, by omega⟩).val ≤ (Ψ ⟨i + 1, hi⟩).val + 1 ∧
        (Ψ ⟨i + 1, hi⟩).val ≤ (Ψ ⟨i, by omega⟩).val + 1 :=
      isWalk_glue (f := leg3) (g := f214) (c := u)
        (Fin.ext (by dsimp [f214]; simp only [huv, ↓reduceIte]; dsimp [leg3, leg2]; omega))
        (fun i hi _ _ ↦ by have ⟨h1, h2⟩ := hw i hi; dsimp [leg3]; omega)
        (fun i hi hui ↦ h214_walk i hi (by have : t₀.val ≤ u.val := le_trans ht₀b hbu; omega))
    have ht₁_lt_L : t₁.val < L - 1 := by
      have hne : t₁ ≠ ⟨L - 1, by omega⟩ := fun h ↦ by rw [h, hw1] at hwt₁_eq; omega
      have := t₁.isLt; have := Fin.val_ne_of_ne hne; dsimp only at this; omega
    refine ⟨Ψ, ?_, ?_, hΨ_walk, ?_⟩
    · have ht₀u : t₀ ≤ u := le_trans ht₀b hbu
      dsimp [Ψ]; simp only [ht₀u, ↓reduceIte]; dsimp [leg3]; omega
    · have h1 : ¬((⟨L - 1, by omega⟩ : Fin L) ≤ u) := by change ¬(L - 1 ≤ u.val); omega
      have h2 : ¬((⟨L - 1, by omega⟩ : Fin L) ≤ v) := by change ¬(L - 1 ≤ v.val); omega
      have h3 : ¬((⟨L - 1, by omega⟩ : Fin L) ≤ t₁) := by change ¬(L - 1 ≤ t₁.val); omega
      dsimp [Ψ, f214, f14]
      simp only [h1, h2, h3, ↓reduceIte, hrecL]
    · intro t ht₀t
      dsimp [Ψ, f214, f14]
      by_cases htu : t ≤ u
      · simp only [htu, ↓reduceIte]
        have hval : (nFold N K J hJK (by omega) (leg3 t)).val = max J (w t).val := by
          exact nFold_leg3 hJK ((Nat.le_add_right K 2).trans hKN) (w t).val rfl
        rw [hval]; have := hgt_A t ht₀t (lt_of_le_of_lt htu hu_lt_t₁); omega
      · simp only [htu, ↓reduceIte]
        by_cases htv : t ≤ v
        · simp only [htv, ↓reduceIte]
          have hval : (nFold N K J hJK (by omega) (leg2 t)).val = max J (min (w t).val K) := by
            exact nFold_leg2 hJK ((Nat.le_add_right K 2).trans hKN) (w t).val rfl
          rw [hval]
          have hgt := hgt_A t ht₀t (lt_of_le_of_lt htv hv_lt_t₁)
          have hlt := hlt_B t (lt_of_le_of_lt hbu (not_le.mp htu)) (le_trans htv hvt₁)
          omega
        · simp only [htv, ↓reduceIte]
          by_cases htt₁ : t ≤ t₁
          · simp only [htt₁, ↓reduceIte]
            have hval : (nFold N K J hJK (by omega) (leg1 t)).val = min (w t).val K := by
              exact nFold_leg1 hJK ((Nat.le_add_right K 2).trans hKN) (w t).val rfl
            rw [hval]
            have hlt := hlt_B t (lt_of_le_of_lt (le_trans hbu huv) (not_le.mp htv)) htt₁
            omega
          · simp only [htt₁, ↓reduceIte]; exact hrecE t (not_le.mp htt₁).le
  · have hgt_A : ∀ t : Fin L, t₀ ≤ t → J - 2 < (w t).val := by
      intro t ht; by_contra hle
      exact hSA ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, not_lt.mp hle⟩⟩
    refine ⟨leg3, ?_, ?_, fun i hi _ ↦ by have ⟨h1, h2⟩ := hw i hi; dsimp [leg3]; omega,
      fun t ht ↦ ?_⟩
    · dsimp [leg3]; omega
    · dsimp [leg3]; rw [hw1]; omega
    · have hval : (nFold N K J hJK (by omega) (leg3 t)).val = max J (w t).val := by
        exact nFold_leg3 hJK ((Nat.le_add_right K 2).trans hKN) (w t).val rfl
      rw [hval]; have := hgt_A t ht; omega

/-- Helper for lifting a 2-crooked walk through `nFold N K J` on a suffix `[t₀, L - 1]`. -/
private theorem nFold_lift_suffix {N K J L : ℕ} (hJ : 2 ≤ J) (hJK : J < K) (hKN : K + 2 ≤ N)
    (hL : 2 ≤ L) {w : Fin L → Fin (N + 1)} (hw : IsWalk w) (hcr : TwoCrooked w)
    (hw1 : (w ⟨L - 1, by omega⟩).val = N) :
    ∀ (d : ℕ) (t₀ : Fin L) (mode : Bool), L - 1 - t₀.val = d →
      (mode = false → (w t₀).val ≤ J - 2) →
      (mode = true → K + 2 ≤ (w t₀).val) →
      ∃ Ψ : Fin L → Fin (N + 2 * (K - J) + 1),
        (Ψ t₀).val = (if mode then 2 * (K - J) + (w t₀).val else (w t₀).val) ∧
        (Ψ ⟨L - 1, by omega⟩).val = N + 2 * (K - J) ∧
        (∀ i (hi : i + 1 < L), t₀.val ≤ i →
          (Ψ ⟨i, by omega⟩).val ≤ (Ψ ⟨i + 1, hi⟩).val + 1 ∧
          (Ψ ⟨i + 1, hi⟩).val ≤ (Ψ ⟨i, by omega⟩).val + 1) ∧
        (∀ t : Fin L, t₀ ≤ t →
          (w t).val ≤ (nFold N K J hJK (by omega) (Ψ t)).val + 2 ∧
          (nFold N K J hJK (by omega) (Ψ t)).val ≤ (w t).val + 2) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro t₀ mode hd hfalse htrue
    cases mode
    · exact nFold_lift_step_false hJ hJK hKN hL hw hcr hw1 t₀ (hfalse rfl) fun t₁ hlt hB ↦
        ih (L - 1 - t₁.val) (by have := t₁.isLt; omega) t₁ true rfl
          (fun h ↦ by cases h) (fun _ ↦ hB)
    · exact nFold_lift_step_true hJ hJK hKN hL hw hcr hw1 t₀ (htrue rfl) fun t₁ hlt hA ↦
        ih (L - 1 - t₁.val) (by have := t₁.isLt; omega) t₁ false rfl
          (fun _ ↦ hA) (fun h ↦ by cases h)

/-- Full lift of a 2-crooked walk from `0` to `N` through `nFold N K J` with error at most `2`. -/
private theorem nFold_lift_twoCrooked {N K J L : ℕ} (hJ : 2 ≤ J) (hJK : J < K) (hKN : K + 2 ≤ N)
    (hL : 2 ≤ L) {w : Fin L → Fin (N + 1)} (hw : IsWalk w) (hcr : TwoCrooked w)
    (hw0 : (w ⟨0, by omega⟩).val = 0) (hw1 : (w ⟨L - 1, by omega⟩).val = N) :
    ∃ Ψ : Fin L → Fin (N + 2 * (K - J) + 1),
      IsWalk Ψ ∧
      (Ψ ⟨0, by omega⟩).val = 0 ∧
      (Ψ ⟨L - 1, by omega⟩).val = N + 2 * (K - J) ∧
      (∀ t : Fin L,
        (w t).val ≤ (nFold N K J hJK (by omega) (Ψ t)).val + 2 ∧
        (nFold N K J hJK (by omega) (Ψ t)).val ≤ (w t).val + 2) := by
  obtain ⟨Ψ, h0, h1, hW, hE⟩ := nFold_lift_suffix hJ hJK hKN hL hw hcr hw1 (L - 1)
    ⟨0, by omega⟩ false (by simp) (fun _ ↦ by rw [hw0]; omega) (fun h ↦ by cases h)
  refine ⟨Ψ, fun i hi ↦ hW i hi (Nat.zero_le _), ?_, h1, fun t ↦ hE t (Nat.zero_le _)⟩
  simpa [hw0] using h0

/-- Rounding projection from the factor-10 N-fold to the base N-fold, with error at most `5`. -/
private def roundNFoldProj (N k j : ℕ) (hjk : j < k) (hkN : k ≤ N) :
    Fin (10 * N + 2 * ((10 * k - 3) - (10 * j + 3)) + 1) → Fin (N + 2 * (k - j) + 1) :=
  let K := 10 * k - 3
  let J := 10 * j + 3
  fun s ↦
    if h1 : s.val ≤ K then ⟨(s.val + 5) / 10, by omega⟩
    else if h2 : s.val ≤ 2 * K - J then ⟨2 * k - (2 * K - s.val + 5) / 10, by omega⟩
    else ⟨2 * (k - j) + (s.val - 2 * (K - J) + 5) / 10, by omega⟩

private theorem roundNFoldProj_props (N k j : ℕ) (hjk : j < k) (hkN : k ≤ N) :
    let K := 10 * k - 3
    let J := 10 * j + 3
    let ρ := roundNFoldProj N k j hjk hkN
    IsWalk ρ ∧
    (ρ ⟨0, by omega⟩).val = 0 ∧
    (ρ ⟨10 * N + 2 * (K - J), by omega⟩).val = N + 2 * (k - j) ∧
    (∀ s : Fin (10 * N + 2 * (K - J) + 1),
      (nFold (10 * N) K J (by omega) (by omega) s).val ≤
        10 * (nFold N k j hjk hkN (ρ s)).val + 5 ∧
      10 * (nFold N k j hjk hkN (ρ s)).val ≤
        (nFold (10 * N) K J (by omega) (by omega) s).val + 5) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [roundNFoldProj]
    split_ifs <;> dsimp only <;> omega
  · simp only [roundNFoldProj]; split_ifs <;> dsimp only <;> omega
  · simp only [roundNFoldProj]; split_ifs <;> dsimp only <;> omega
  · intro s
    by_cases h1 : s.val ≤ 10 * k - 3
    · have hρs : roundNFoldProj N k j hjk hkN s = ⟨(s.val + 5) / 10, by omega⟩ := by
        unfold roundNFoldProj; simp only [h1, ↓reduceDIte]
      rw [hρs]; unfold nFold; dsimp only
      have h1' : (s.val + 5) / 10 ≤ k := by omega
      simp only [h1, h1', ↓reduceDIte]; omega
    · by_cases h2 : s.val ≤ 2 * (10 * k - 3) - (10 * j + 3)
      · have hρs : roundNFoldProj N k j hjk hkN s =
            ⟨2 * k - (2 * (10 * k - 3) - s.val + 5) / 10, by omega⟩ := by
          unfold roundNFoldProj; simp only [h1, h2, ↓reduceDIte]
        rw [hρs]; unfold nFold; dsimp only
        simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> dsimp only <;> omega
      · have hρs : roundNFoldProj N k j hjk hkN s =
            ⟨2 * (k - j) + (s.val - 2 * (10 * k - 3 - (10 * j + 3)) + 5) / 10, by omega⟩ := by
          unfold roundNFoldProj; simp only [h1, h2, ↓reduceDIte]
        rw [hρs]; unfold nFold; dsimp only
        simp only [h1, h2, ↓reduceDIte]
        split_ifs <;> dsimp only <;> omega

/-- Universal N-fold decomposition: any non-monotone 1-Lipschitz walk from `0` to `N` factors
through a single N-fold `nFold N k j` with strictly smaller excess `M - N`. -/
private theorem exists_nFold_decomp {N M : ℕ} (_hN : 1 ≤ N) (hM : 1 ≤ M)
    {p : Fin (M + 1) → Fin (N + 1)} (hp : IsWalk p)
    (hp0 : (p ⟨0, by omega⟩).val = 0) (hpM : (p ⟨M, by omega⟩).val = N)
    (hnotMono : ¬Monotone p) :
    ∃ (j k : ℕ) (hjk : j < k) (hkN : k ≤ N),
      N + 2 * (k - j) ≤ M ∧
      ∃ p' : Fin (M + 1) → Fin (N + 2 * (k - j) + 1),
        IsWalk p' ∧
        (p' ⟨0, by omega⟩).val = 0 ∧
        (p' ⟨M, by omega⟩).val = N + 2 * (k - j) ∧
        (∀ t : Fin (M + 1), nFold N k j hjk hkN (p' t) = p t) := by
  let S : Finset (Fin (M + 1) × Fin (M + 1)) :=
    Finset.univ.filter (fun ab ↦ ab.1 < ab.2 ∧ (p ab.2).val < (p ab.1).val)
  have hS : S.Nonempty := by
    by_contra hne
    apply hnotMono
    intro a b hab
    by_contra hlt
    have hlt' : (p b).val < (p a).val := not_le.mp hlt
    have hab' : a < b := lt_of_le_of_ne hab (fun h ↦ by subst h; exact lt_irrefl _ hlt')
    exact hne ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab', hlt'⟩⟩
  obtain ⟨⟨t₁, t₂⟩, hmem, hmax⟩ :=
    Finset.exists_max_image S (fun ab ↦ (p ab.1).val - (p ab.2).val) hS
  obtain ⟨_, ht₁t₂, hpt₂t₁⟩ := Finset.mem_filter.mp hmem
  let k : ℕ := (p t₁).val
  let j : ℕ := (p t₂).val
  have hjk : j < k := hpt₂t₁
  have hkN : k ≤ N := by have := (p t₁).isLt; omega
  have hle_k : ∀ t : Fin (M + 1), t ≤ t₂ → (p t).val ≤ k := by
    intro t htt₂
    by_contra hgt
    have hlt' : t < t₂ := lt_of_le_of_ne htt₂ (fun h ↦ by subst h; omega)
    have htS : (t, t₂) ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt', by dsimp only; omega⟩
    have hle := hmax (t, t₂) htS
    dsimp only [k, j] at hle ⊢; omega
  have hge_j : ∀ t : Fin (M + 1), t₁ ≤ t → j ≤ (p t).val := by
    intro t ht₁t
    by_contra hlt
    have hlt' : t₁ < t := lt_of_le_of_ne ht₁t (fun h ↦ by subst h; omega)
    have htS : (t₁, t) ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt', by dsimp only; omega⟩
    have hle := hmax (t₁, t) htS
    dsimp only [k, j] at hle ⊢; omega
  have hwalk_dist : ∀ a b : Fin (M + 1), a ≤ b →
      (p a).val ≤ (p b).val + (b.val - a.val) ∧ (p b).val ≤ (p a).val + (b.val - a.val) := by
    intro a b hab
    have hstep : ∀ d : ℕ, (hd : a.val + d < M + 1) →
        (p a).val ≤ (p ⟨a.val + d, hd⟩).val + d ∧ (p ⟨a.val + d, hd⟩).val ≤ (p a).val + d := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have ⟨h1, h2⟩ := ih (by omega)
        have ⟨h3, h4⟩ := hp (a.val + d) hd
        have heq : (⟨a.val + (d + 1), hd⟩ : Fin (M + 1)) = ⟨a.val + d + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq]; omega
    have := hstep (b.val - a.val) (by have := b.isLt; omega)
    have hbeq : (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin (M + 1)) = b :=
      Fin.ext (by dsimp only; have : a.val ≤ b.val := hab; omega)
    simpa [hbeq] using this
  have hM_ge : N + 2 * (k - j) ≤ M := by
    have h1 := (hwalk_dist ⟨0, by omega⟩ t₁ (Nat.zero_le _)).2
    have h2 := (hwalk_dist t₁ t₂ ht₁t₂.le).1
    have h3 := (hwalk_dist t₂ ⟨M, by omega⟩ (by change t₂.val ≤ M; have := t₂.isLt; omega)).2
    have hlt12 : t₁.val < t₂.val := ht₁t₂
    have ht2M : t₂.val ≤ M := by have := t₂.isLt; omega
    dsimp only at h1 h2 h3
    rw [hp0] at h1; rw [hpM] at h3
    have hk_eq : (p t₁).val = k := rfl
    have hj_eq : (p t₂).val = j := rfl
    omega
  let Klen : ℕ := N + 2 * (k - j) + 1
  let f1 : Fin (M + 1) → Fin Klen := fun t ↦ ⟨min (p t).val k, by omega⟩
  let f2 : Fin (M + 1) → Fin Klen := fun t ↦ ⟨2 * k - max j (min (p t).val k), by omega⟩
  let f3 : Fin (M + 1) → Fin Klen := fun t ↦
    ⟨2 * (k - j) + max j (p t).val, by have := (p t).isLt; omega⟩
  let f23 : Fin (M + 1) → Fin Klen := fun t ↦ if t ≤ t₂ then f2 t else f3 t
  let p' : Fin (M + 1) → Fin Klen := fun t ↦ if t ≤ t₁ then f1 t else f23 t
  have h23_walk : ∀ i (hi : i + 1 < M + 1), (0 : ℕ) ≤ i →
      (f23 ⟨i, by omega⟩).val ≤ (f23 ⟨i + 1, hi⟩).val + 1 ∧
      (f23 ⟨i + 1, hi⟩).val ≤ (f23 ⟨i, by omega⟩).val + 1 :=
    isWalk_glue (t₀ := ⟨0, by omega⟩) (f := f2) (g := f3) (c := t₂)
      (Fin.ext (by dsimp [f2, f3, j]; omega))
      (fun i hi _ _ ↦ by have ⟨h1, h2⟩ := hp i hi; dsimp [f2]; omega)
      (fun i hi _ ↦ by have ⟨h1, h2⟩ := hp i hi; dsimp [f3]; omega)
  have hp'_walk : IsWalk p' := fun i hi ↦
    isWalk_glue (t₀ := ⟨0, by omega⟩) (f := f1) (g := f23) (c := t₁)
      (Fin.ext (by dsimp [f23]; simp only [ht₁t₂.le, ↓reduceIte]; dsimp [f1, f2, k]; omega))
      (fun i hi _ _ ↦ by have ⟨h1, h2⟩ := hp i hi; dsimp [f1]; omega)
      (fun i hi _ ↦ h23_walk i hi (Nat.zero_le _)) i hi (Nat.zero_le _)
  refine ⟨j, k, hjk, hkN, hM_ge, p', hp'_walk, ?_, ?_, ?_⟩
  · have h0t₁ : (⟨0, by omega⟩ : Fin (M + 1)) ≤ t₁ := Nat.zero_le _
    change (if (⟨0, by omega⟩ : Fin (M + 1)) ≤ t₁
      then f1 ⟨0, by omega⟩ else f23 ⟨0, by omega⟩).val = 0
    simp only [h0t₁, ↓reduceIte, f1]; rw [hp0]; omega
  · dsimp [p', f23]
    by_cases h1 : (⟨M, by omega⟩ : Fin (M + 1)) ≤ t₁
    · exfalso; have h1' : M ≤ t₁.val := h1; have h12 : t₁.val < t₂.val := ht₁t₂
      have h2' := t₂.isLt; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (⟨M, by omega⟩ : Fin (M + 1)) ≤ t₂
      · have heq : (⟨M, by omega⟩ : Fin (M + 1)) = t₂ :=
          le_antisymm h2 (by change t₂.val ≤ M; have := t₂.isLt; omega)
        have hjN : j = N := by dsimp [j]; rw [← heq]; exact hpM
        omega
      · simp only [h2, ↓reduceIte]; dsimp [f3]; rw [hpM]; omega
  · intro t
    apply Fin.ext
    dsimp [p', f23]
    by_cases h1 : t ≤ t₁
    · simp only [h1, ↓reduceIte]
      have hle := hle_k t (le_trans h1 ht₁t₂.le)
      unfold nFold; dsimp [f1]; split_ifs <;> dsimp only <;> omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t ≤ t₂
      · simp only [h2, ↓reduceIte]
        have hle := hle_k t h2
        have hge := hge_j t (not_le.mp h1).le
        unfold nFold; dsimp [f2]; split_ifs <;> dsimp only <;> omega
      · simp only [h2, ↓reduceIte]
        have hge := hge_j t (le_trans ht₁t₂.le (not_le.mp h2).le)
        unfold nFold; dsimp [f3]; split_ifs <;> dsimp only <;> omega

/-- One-step zero-error realization of `nFold N k j` inside a taut covering chain `D`. -/
private theorem TautCoverChain.exists_nFold_realization {X : Type*} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] (hNest : HasNestedSubcontinua X)
    {x₀ x₁ : X}
    (hchain : ∀ ε > 0, ∃ E : TautCoverChain X, E.HasMesh ε ∧
      (∀ s : Fin E.length, x₀ ∈ E.link s → s.val = 0) ∧
      (∀ s : Fin E.length, x₁ ∈ E.link s → s.val = E.length - 1))
    (D : TautCoverChain X) (hD : 2 ≤ D.length)
    (hx₀ : ∀ s : Fin D.length, x₀ ∈ D.link s → s.val = 0)
    (hx₁ : ∀ s : Fin D.length, x₁ ∈ D.link s → s.val = D.length - 1)
    {j k : ℕ} (hjk : j < k) (hkN : k ≤ D.length - 1) :
    ∃ (C : TautCoverChain X) (hClen : C.length = D.length - 1 + 2 * (k - j) + 1),
      (∀ s : Fin C.length, x₀ ∈ C.link s → s.val = 0) ∧
      (∀ s : Fin C.length, x₁ ∈ C.link s → s.val = C.length - 1) ∧
      (∀ i : Fin C.length,
        closure (C.link i) ⊆ D.link ⟨(nFold (D.length - 1) k j hjk hkN
          ⟨i.val, by have := i.isLt; omega⟩).val,
          by have := (nFold (D.length - 1) k j hjk hkN
            ⟨i.val, by have := i.isLt; omega⟩).isLt; omega⟩) := by
  let N := D.length - 1
  obtain ⟨G, hGlen, hGx₀, hGx₁, hGcl⟩ := D.exists_factor10_subdivision hD hx₀ hx₁
  obtain ⟨δ₁, hδ₁, href⟩ := G.exists_fine_refinement_walk
  obtain ⟨δ₂, hδ₂, hcr⟩ := G.exists_twoCrooked_mesh hNest
  obtain ⟨E, hEmesh, hEx₀, hEx₁⟩ := hchain (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have hE1 : E.HasMesh δ₁ := fun i x hx y hy ↦ (hEmesh i x hx y hy).trans_le (min_le_left _ _)
  have hE2 : E.HasMesh δ₂ := fun i x hx y hy ↦ (hEmesh i x hx y hy).trans_le (min_le_right _ _)
  obtain ⟨w0, hw0_walk, hw0_sub, hw0_uniq⟩ := href E hE1
  have hw0_cr : TwoCrooked w0 := hcr E w0 hE2 hw0_walk hw0_sub
  let castG : Fin G.length ≃ Fin (10 * N + 1) := finCongr hGlen
  let w : Fin E.length → Fin (10 * N + 1) := fun t ↦ castG (w0 t)
  have hw_val : ∀ t, (w t).val = (w0 t).val := fun _ ↦ rfl
  have hw_walk : IsWalk w := hw0_walk
  have hw_cr : TwoCrooked w := hw0_cr
  have hE_len2 : 2 ≤ E.length := by
    by_contra hlt
    have hE1' : E.length = 1 := by have := E.length_pos; omega
    obtain ⟨t₀, ht₀⟩ := E.exists_mem x₀
    obtain ⟨t₁, ht₁⟩ := E.exists_mem x₁
    have ht_eq : t₀ = t₁ := Fin.ext (by have := t₀.isLt; have := t₁.isLt; omega)
    have h0 : w0 t₀ = ⟨0, by omega⟩ := hw0_uniq x₀ t₀ ⟨0, by omega⟩ ht₀
      (fun s hs ↦ Fin.ext (hGx₀ s hs))
    have h1 : w0 t₁ = ⟨G.length - 1, by omega⟩ := hw0_uniq x₁ t₁ ⟨G.length - 1, by omega⟩ ht₁
      (fun s hs ↦ Fin.ext (hGx₁ s hs))
    rw [ht_eq] at h0
    have := congrArg Fin.val (h0.symm.trans h1)
    dsimp only at this; omega
  have hw_zero : (w ⟨0, by omega⟩).val = 0 := by
    obtain ⟨t₀, ht₀⟩ := E.exists_mem x₀
    have ht₀_eq : t₀ = ⟨0, by omega⟩ := Fin.ext (hEx₀ t₀ ht₀)
    have h0 : w0 t₀ = ⟨0, by omega⟩ := hw0_uniq x₀ t₀ ⟨0, by omega⟩ ht₀
      (fun s hs ↦ Fin.ext (hGx₀ s hs))
    rw [hw_val, ← ht₀_eq, h0]
  have hw_last : (w ⟨E.length - 1, by omega⟩).val = 10 * N := by
    obtain ⟨t₁, ht₁⟩ := E.exists_mem x₁
    have ht₁_eq : t₁ = ⟨E.length - 1, by omega⟩ := Fin.ext (hEx₁ t₁ ht₁)
    have h1 : w0 t₁ = ⟨G.length - 1, by omega⟩ := hw0_uniq x₁ t₁ ⟨G.length - 1, by omega⟩ ht₁
      (fun s hs ↦ Fin.ext (hGx₁ s hs))
    rw [hw_val, ← ht₁_eq, h1]; dsimp only; omega
  let K := 10 * k - 3
  let J := 10 * j + 3
  obtain ⟨Ψ, hΨ_walk, hΨ_0, hΨ_last, hΨ_err⟩ :=
    nFold_lift_twoCrooked (N := 10 * N) (K := K) (J := J)
      (by omega) (by omega) (by omega) hE_len2 hw_walk hw_cr hw_zero hw_last
  let ρ := roundNFoldProj N k j hjk hkN
  have ⟨hρ_walk, hρ_0, hρ_last, hρ_err⟩ := roundNFoldProj_props N k j hjk hkN
  let ψ : Fin E.length → Fin (N + 2 * (k - j) + 1) := ρ ∘ Ψ
  have hψ_walk : IsWalk ψ := hρ_walk.comp hΨ_walk
  have hψ_0 : (ψ ⟨0, by omega⟩).val = 0 := by
    dsimp [ψ]
    have hEq : Ψ ⟨0, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hΨ_0
    rw [hEq]; exact hρ_0
  have hψ_last : (ψ ⟨E.length - 1, by omega⟩).val = N + 2 * (k - j) := by
    dsimp [ψ]
    have hEq : Ψ ⟨E.length - 1, by omega⟩ = ⟨10 * N + 2 * (K - J), by omega⟩ := Fin.ext hΨ_last
    rw [hEq]; exact hρ_last
  have hψ_surj : Function.Surjective ψ :=
    hψ_walk.surjective_of_endpoints (by omega) (by omega) hψ_0 hψ_last
  let C := E.consolidate (Nat.succ_pos _) ψ hψ_walk hψ_surj
  refine ⟨C, rfl, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, rfl, hxt⟩ := mem_iUnion₂.mp hs
    have ht0 : t = ⟨0, by omega⟩ := Fin.ext (hEx₀ t hxt)
    rw [ht0]; exact hψ_0
  · intro s hs
    obtain ⟨t, rfl, hxt⟩ := mem_iUnion₂.mp hs
    have ht1 : t = ⟨E.length - 1, by omega⟩ := Fin.ext (hEx₁ t hxt)
    rw [ht1]; exact hψ_last
  · intro i x hx
    have hcl_eq : closure (C.link i) =
        ⋃ (t : Fin E.length), ⋃ (_ : ψ t = i), closure (E.link t) := by
      dsimp [C, TautCoverChain.consolidate]
      rw [closure_iUnion_of_finite]
      congr 1; ext t
      by_cases ht : ψ t = i
      · simp [ht]
      · simp [ht]
    rw [hcl_eq] at hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    have hxG : x ∈ closure (G.link (w0 t)) := subset_closure (hw0_sub t hxt)
    have h1 := hΨ_err t
    have h2 := hρ_err (Ψ t)
    dsimp only [K, J] at h1
    let r : Fin D.length := ⟨(nFold N k j hjk hkN i).val,
      by have := (nFold N k j hjk hkN i).isLt; omega⟩
    have hqt : r.val = (nFold N k j hjk hkN (roundNFoldProj N k j hjk hkN (Ψ t))).val := by
      dsimp [r]; congr 2; exact ht.symm
    have hD_sub := hGcl (w0 t) r
      (by rw [hqt]; change 10 * _ ≤ (w t).val + 8; omega)
      (by rw [hqt]; change (w t).val ≤ 10 * _ + 8; omega)
    exact hD_sub hxG

/-- Zero-error pattern realization: any 1-Lipschitz walk `p : Fin M → Fin D.length` fixing the
endpoints is realized by a taut covering chain `C` whose link closures lie inside `D.link (p j)`. -/
private theorem TautCoverChain.exists_pattern_realization {X : Type*} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] (hNest : HasNestedSubcontinua X)
    {x₀ x₁ : X}
    (hchain : ∀ ε > 0, ∃ E : TautCoverChain X, E.HasMesh ε ∧
      (∀ s : Fin E.length, x₀ ∈ E.link s → s.val = 0) ∧
      (∀ s : Fin E.length, x₁ ∈ E.link s → s.val = E.length - 1)) :
    ∀ (d : ℕ) (D : TautCoverChain X), 2 ≤ D.length →
      (∀ s : Fin D.length, x₀ ∈ D.link s → s.val = 0) →
      (∀ s : Fin D.length, x₁ ∈ D.link s → s.val = D.length - 1) →
      ∀ {M : ℕ} (hM : 2 ≤ M) (p : Fin M → Fin D.length),
        M - D.length = d → IsWalk p →
        (p ⟨0, by omega⟩).val = 0 →
        (p ⟨M - 1, by omega⟩).val = D.length - 1 →
        ∃ (C : TautCoverChain X) (hClen : C.length = M),
          (∀ s : Fin C.length, x₀ ∈ C.link s → s.val = 0) ∧
          (∀ s : Fin C.length, x₁ ∈ C.link s → s.val = C.length - 1) ∧
          (∀ j : Fin C.length,
            closure (C.link j) ⊆ D.link (p ⟨j.val, by have := j.isLt; omega⟩)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro D hD hx₀ hx₁ M hM p hd hp hp0 hp1
    by_cases hmono : Monotone p
    · exact D.exists_monotone_subdivision hD hx₀ hx₁ hM p hmono hp hp0 hp1
    · let N := D.length - 1
      let M' := M - 1
      have hN1 : 1 ≤ N := by omega
      have hM'1 : 1 ≤ M' := by omega
      let castD : Fin D.length ≃ Fin (N + 1) := finCongr (by omega)
      let castM : Fin (M' + 1) ≃ Fin M := finCongr (by omega)
      let p1 : Fin (M' + 1) → Fin (N + 1) := fun t ↦ castD (p (castM t))
      have hp1_walk : IsWalk p1 := fun i hi ↦ hp i (by omega)
      have hp1_0 : (p1 ⟨0, by omega⟩).val = 0 := hp0
      have hp1_last : (p1 ⟨M', by omega⟩).val = N := hp1
      have hp1_notMono : ¬Monotone p1 := by
        intro hm; apply hmono; intro a b hab
        exact hm (a := castM.symm a) (b := castM.symm b) hab
      obtain ⟨j, k, hjk, hkN, hM_ge, p2, hp2_walk, hp2_0, hp2_last, hp2_comp⟩ :=
        exists_nFold_decomp hN1 hM'1 hp1_walk hp1_0 hp1_last hp1_notMono
      obtain ⟨D', hD'len, hD'x₀, hD'x₁, hD'sub⟩ :=
        D.exists_nFold_realization hNest hchain hD hx₀ hx₁ hjk hkN
      let castD' : Fin (N + 2 * (k - j) + 1) ≃ Fin D'.length := finCongr hD'len.symm
      let p' : Fin M → Fin D'.length := fun t ↦ castD' (p2 (castM.symm t))
      have hp'_walk : IsWalk p' := fun i hi ↦ hp2_walk i (by omega)
      have hp'_0 : (p' ⟨0, by omega⟩).val = 0 := hp2_0
      have hp'_1 : (p' ⟨M - 1, by omega⟩).val = D'.length - 1 := by
        change (p2 ⟨M', by omega⟩).val = D'.length - 1; omega
      obtain ⟨C, hClen, hCx₀, hCx₁, hCsub⟩ :=
        ih (M - D'.length) (by omega) D' (by omega) hD'x₀ hD'x₁ hM p' rfl hp'_walk hp'_0 hp'_1
      refine ⟨C, hClen, hCx₀, hCx₁, fun t ↦ ?_⟩
      let tM : Fin M := ⟨t.val, by have := t.isLt; omega⟩
      have h1 : closure (C.link t) ⊆ D'.link (p' tM) := hCsub t
      have h2 : D'.link (p' tM) ⊆ D.link (p tM) := by
        have hsub := hD'sub (p' tM)
        have heq : nFold N k j hjk hkN ⟨(p' tM).val, by have := (p' tM).isLt; omega⟩ =
            castD (p tM) := by
          have hfin : (⟨(p' tM).val, by have := (p' tM).isLt; omega⟩ :
              Fin (N + 2 * (k - j) + 1)) = p2 (castM.symm tM) := rfl
          rw [hfin, hp2_comp (castM.symm tM)]
          simp [p1]
        have hfinD : (⟨(nFold (D.length - 1) k j hjk hkN ⟨(p' tM).val,
            by have := (p' tM).isLt; omega⟩).val,
            by have := (nFold (D.length - 1) k j hjk hkN ⟨(p' tM).val,
              by have := (p' tM).isLt; omega⟩).isLt; omega⟩ : Fin D.length) = p tM :=
          Fin.ext (by simpa [castD, N] using congrArg Fin.val heq)
        exact subset_closure.trans (hfinD ▸ hsub)
      exact h1.trans h2

/-! ### 5. Bing's 1-endpoint and 2-endpoint unfolding theorems -/

/-- The exclusive tip of the first link of a taut covering chain. -/
private def TautCoverChain.tipZero {X : Type*} [TopologicalSpace X] (C : TautCoverChain X) :
    Set X :=
  (⋃ (i : Fin C.length), ⋃ (_ : 1 ≤ i.val), C.link i)ᶜ

/-- The exclusive tip of the last link of a taut covering chain. -/
private def TautCoverChain.tipLast {X : Type*} [TopologicalSpace X] (C : TautCoverChain X) :
    Set X :=
  (⋃ (i : Fin C.length), ⋃ (_ : i.val < C.length - 1), C.link i)ᶜ

private theorem TautCoverChain.isClosed_tipZero {X : Type*} [TopologicalSpace X]
    (C : TautCoverChain X) : IsClosed C.tipZero :=
  (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ C.isOpen_link i).isClosed_compl

private theorem TautCoverChain.isClosed_tipLast {X : Type*} [TopologicalSpace X]
    (C : TautCoverChain X) : IsClosed C.tipLast :=
  (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ C.isOpen_link i).isClosed_compl

private theorem TautCoverChain.tipZero_subset_link_zero {X : Type*} [TopologicalSpace X]
    (C : TautCoverChain X) : C.tipZero ⊆ C.link ⟨0, C.length_pos⟩ := by
  intro x hx
  obtain ⟨i, hi⟩ := C.exists_mem x
  have hi0 : i = ⟨0, C.length_pos⟩ := Fin.ext (by
    dsimp only; by_contra hne
    exact hx (mem_iUnion₂.mpr ⟨i, by omega, hi⟩))
  exact hi0 ▸ hi

private theorem TautCoverChain.tipLast_subset_link_last {X : Type*} [TopologicalSpace X]
    (C : TautCoverChain X) :
    C.tipLast ⊆ C.link ⟨C.length - 1, Nat.sub_lt C.length_pos one_pos⟩ := by
  intro x hx
  obtain ⟨i, hi⟩ := C.exists_mem x
  have hil : i = ⟨C.length - 1, Nat.sub_lt C.length_pos one_pos⟩ := Fin.ext (by
    dsimp only; by_contra hne
    have := i.isLt
    exact hx (mem_iUnion₂.mpr ⟨i, by omega, hi⟩))
  exact hil ▸ hi

private theorem TautCoverChain.tipZero_rev {X : Type*} [TopologicalSpace X]
    (C : TautCoverChain X) : C.rev.tipZero = C.tipLast := by
  ext x
  simp only [TautCoverChain.tipZero, TautCoverChain.tipLast, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · intro h i hi hxi
    have hiLt := i.isLt
    have hpos := C.length_pos
    have hrev := h ⟨C.length - 1 - i.val, by dsimp [TautCoverChain.rev]; omega⟩
      (by dsimp only; omega)
    apply hrev
    have hidx : C.length - 1 - (C.length - 1 - i.val) = i.val := by omega
    simpa [TautCoverChain.rev, hidx] using hxi
  · intro h i hi hxi
    have hiLt : i.val < C.length := i.isLt
    have hpos := C.length_pos
    exact h ⟨C.length - 1 - i.val, by omega⟩ (by dsimp only; omega) hxi

private theorem TautCoverChain.tipLast_rev {X : Type*} [TopologicalSpace X]
    (C : TautCoverChain X) : C.rev.tipLast = C.tipZero := by
  ext x
  simp only [TautCoverChain.tipZero, TautCoverChain.tipLast, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · intro h i hi hxi
    have hiLt := i.isLt
    have hpos := C.length_pos
    have hrev := h ⟨C.length - 1 - i.val, by dsimp [TautCoverChain.rev]; omega⟩
      (by dsimp [TautCoverChain.rev]; omega)
    apply hrev
    have hidx : C.length - 1 - (C.length - 1 - i.val) = i.val := by omega
    simpa [TautCoverChain.rev, hidx] using hxi
  · intro h i hi hxi
    have hiLt : i.val < C.length := i.isLt
    have hpos := C.length_pos
    exact h ⟨C.length - 1 - i.val, by omega⟩ (by dsimp [TautCoverChain.rev] at hi ⊢; omega) hxi

/-- In a connected T1 nontrivial space, no point is isolated, so every nonempty open set meets
the complement of any singleton. -/
private theorem exists_mem_diff_singleton {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [T1Space X] [Nontrivial X] {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty)
    (p : X) : (U \ {p}).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
  have hUp : U = {p} := subset_antisymm h (singleton_subset_iff.mpr (by
    obtain ⟨x, hx⟩ := hUne; exact mem_singleton_iff.mp (h hx) ▸ hx))
  have hclopen : IsClopen ({p} : Set X) := ⟨isClosed_singleton, hUp ▸ hU⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact (singleton_nonempty p).ne_empty hemp
  · obtain ⟨q, hq⟩ := exists_ne p
    exact hq (mem_singleton_iff.mp (huniv ▸ mem_univ q))

/-- Removing `p` from link `1` makes `p` exclusive to link `0` without changing any other link or
increasing the mesh. -/
private theorem TautCoverChain.make_exclusive_zero {X : Type*} [MetricSpace X]
    [ConnectedSpace X] [Nontrivial X] (C : TautCoverChain X) (hC : 2 ≤ C.length)
    {p : X} (hp : p ∈ C.link ⟨0, by omega⟩) :
    ∃ (C' : TautCoverChain X) (hlen : C'.length = C.length),
      (∀ i : Fin C'.length, C'.link i ⊆ C.link ⟨i.val, by have := i.isLt; omega⟩) ∧
      (∀ i : Fin C'.length, i.val ≠ 1 → C'.link i = C.link ⟨i.val, by have := i.isLt; omega⟩) ∧
      (∀ s : Fin C'.length, p ∈ C'.link s → s.val = 0) := by
  let linkFn : Fin C.length → Set X := fun i ↦ if i.val = 1 then C.link i \ {p} else C.link i
  have hsub : ∀ i, linkFn i ⊆ C.link i := fun i ↦ by
    dsimp [linkFn]; split_ifs
    · exact sdiff_subset
    · exact Subset.rfl
  let C' : TautCoverChain X :=
    { length := C.length
      length_pos := C.length_pos
      link := linkFn
      isOpen_link := fun i ↦ by
        dsimp [linkFn]; split_ifs
        · exact (C.isOpen_link i).sdiff isClosed_singleton
        · exact C.isOpen_link i
      inter_nonempty := fun i j ↦ by
        constructor
        · rintro ⟨x, hxi, hxj⟩
          exact (C.inter_nonempty i j).mp ⟨x, hsub i hxi, hsub j hxj⟩
        · intro hij
          have hne := (C.inter_nonempty i j).mpr hij
          obtain ⟨x, hx, hxp⟩ := exists_mem_diff_singleton
            ((C.isOpen_link i).inter (C.isOpen_link j)) hne p
          refine ⟨x, ?_, ?_⟩
          · dsimp [linkFn]; split_ifs
            · exact ⟨hx.1, hxp⟩
            · exact hx.1
          · dsimp [linkFn]; split_ifs
            · exact ⟨hx.2, hxp⟩
            · exact hx.2
      cover := fun x _ ↦ by
        by_cases hxp : x = p
        · subst hxp
          exact mem_iUnion.mpr ⟨⟨0, C.length_pos⟩, by simp [linkFn, hp]⟩
        · obtain ⟨i, hi⟩ := C.exists_mem x
          refine mem_iUnion.mpr ⟨i, ?_⟩
          dsimp [linkFn]; split_ifs
          · exact ⟨hi, hxp⟩
          · exact hi
      taut := fun i j ⟨x, hxi, hxj⟩ ↦
        C.taut i j ⟨x, closure_mono (hsub i) hxi, closure_mono (hsub j) hxj⟩ }
  refine ⟨C', rfl, hsub, fun i hi ↦ by dsimp [C', linkFn]; simp [hi], fun s hs ↦ ?_⟩
  have hle1 : s.val ≤ 1 := by
    have h0s := (C.inter_nonempty ⟨0, by omega⟩ s).mp ⟨p, hp, hsub s hs⟩
    exact h0s.2
  have hne1 : s.val ≠ 1 := fun h1 ↦ by
    dsimp [C', linkFn] at hs; simp only [h1, ↓reduceIte] at hs; exact hs.2 rfl
  omega

/-- Drop redundant first or last links of a taut covering chain until both exclusive tips are
nonempty, provided no single link covers the whole space. -/
private theorem TautCoverChain.trim_ends {X : Type*} [MetricSpace X] :
    ∀ (n : ℕ) (C : TautCoverChain X), C.length = n →
      (∀ i : Fin C.length, C.link i ≠ univ) →
      ∃ C' : TautCoverChain X, 2 ≤ C'.length ∧
        (∀ ε, C.HasMesh ε → C'.HasMesh ε) ∧
        C'.tipZero.Nonempty ∧ C'.tipLast.Nonempty := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C hlen hproper
    have hlen2 : 2 ≤ C.length := by
      by_contra hlt
      have h1 : C.length = 1 := by have := C.length_pos; omega
      apply hproper ⟨0, C.length_pos⟩
      ext x; simp only [mem_univ, iff_true]
      obtain ⟨i, hi⟩ := C.exists_mem x
      have : i = ⟨0, C.length_pos⟩ := Fin.ext (by have := i.isLt; omega)
      exact this ▸ hi
    by_cases h0 : C.tipZero.Nonempty
    · by_cases hl : C.tipLast.Nonempty
      · exact ⟨C, hlen2, fun _ h ↦ h, h0, hl⟩
      · have hcov_drop : ∀ x : X, ∃ i : Fin (C.length - 1),
            x ∈ C.link ⟨i.val, by have := i.isLt; omega⟩ := by
          intro x
          obtain ⟨i, hi⟩ := C.exists_mem x
          by_cases hil : i.val < C.length - 1
          · exact ⟨⟨i.val, hil⟩, hi⟩
          · have hnot : x ∉ C.tipLast := fun hx ↦ hl ⟨x, hx⟩
            rw [TautCoverChain.tipLast, mem_compl_iff, not_not] at hnot
            obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hnot
            exact ⟨⟨j.val, hj⟩, hxj⟩
        let D : TautCoverChain X :=
          { length := C.length - 1
            length_pos := by omega
            link := fun i ↦ C.link ⟨i.val, by have := i.isLt; omega⟩
            isOpen_link := fun i ↦ C.isOpen_link _
            inter_nonempty := fun i j ↦ by
              rw [C.inter_nonempty]
            cover := fun x _ ↦ mem_iUnion.mpr (hcov_drop x)
            taut := fun i j hij ↦ C.taut _ _ hij }
        obtain ⟨C', hC'2, hC'mesh, hC'0, hC'l⟩ := ih (C.length - 1) (by omega) D rfl
          (fun i ↦ hproper ⟨i.val, by have hi : i.val < C.length - 1 := i.isLt; omega⟩)
        exact ⟨C', hC'2, fun ε hε ↦ hC'mesh ε fun i ↦
          hε ⟨i.val, by have hi : i.val < C.length - 1 := i.isLt; omega⟩, hC'0, hC'l⟩
    · have hcov_drop : ∀ x : X, ∃ i : Fin (C.length - 1),
          x ∈ C.link ⟨i.val + 1, by have := i.isLt; omega⟩ := by
        intro x
        obtain ⟨i, hi⟩ := C.exists_mem x
        by_cases hi0 : 1 ≤ i.val
        · exact ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
            by convert hi using 2; exact Fin.ext (by dsimp only; omega)⟩
        · have hnot : x ∉ C.tipZero := fun hx ↦ h0 ⟨x, hx⟩
          rw [TautCoverChain.tipZero, mem_compl_iff, not_not] at hnot
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hnot
          exact ⟨⟨j.val - 1, by have := j.isLt; omega⟩,
            by convert hxj using 2; exact Fin.ext (by dsimp only; omega)⟩
      let D : TautCoverChain X :=
        { length := C.length - 1
          length_pos := by omega
          link := fun i ↦ C.link ⟨i.val + 1, by have := i.isLt; omega⟩
          isOpen_link := fun i ↦ C.isOpen_link _
          inter_nonempty := fun i j ↦ by
            rw [C.inter_nonempty]; dsimp only; omega
          cover := fun x _ ↦ mem_iUnion.mpr (hcov_drop x)
          taut := fun i j hij ↦ by
            have := C.taut ⟨i.val + 1, by have := i.isLt; omega⟩
              ⟨j.val + 1, by have := j.isLt; omega⟩ hij
            dsimp only at this; omega }
      obtain ⟨C', hC'2, hC'mesh, hC'0, hC'l⟩ := ih (C.length - 1) (by omega) D rfl
        (fun i ↦ hproper ⟨i.val + 1, by have hi : i.val < C.length - 1 := i.isLt; omega⟩)
      exact ⟨C', hC'2, fun ε hε ↦ hC'mesh ε fun i ↦
        hε ⟨i.val + 1, by have hi : i.val < C.length - 1 := i.isLt; omega⟩, hC'0, hC'l⟩

/-- Normality helper: closed `F` inside open `U` has an open neighborhood whose closure lies in
`U`. -/
private theorem exists_open_closure_subset {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {F U : Set X} (hFc : IsClosed F) (hUo : IsOpen U) (hFU : F ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ U := by
  obtain ⟨V, W, hVo, hWo, hFV, hUW, hdisj⟩ := normal_separation hFc hUo.isClosed_compl
    (Set.disjoint_compl_right_iff_subset.mpr hFU)
  refine ⟨V, hVo, hFV, fun x hx ↦ ?_⟩
  by_contra hxU
  have hxW : x ∈ W := hUW hxU
  exact (hdisj.closure_left hWo).le_bot ⟨hx, hxW⟩

/-- Normality helper: disjoint closed sets `H₁ ⊆ U₁`, `H₂ ⊆ U₂` (with `U₁, U₂` open) admit open
neighborhoods `O₁ ⊆ U₁`, `O₂ ⊆ U₂` with disjoint closures. -/
private theorem exists_disjoint_open_closure_sep {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {H₁ H₂ U₁ U₂ : Set X} (hH₁ : IsClosed H₁) (hH₂ : IsClosed H₂)
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (h1 : H₁ ⊆ U₁) (h2 : H₂ ⊆ U₂) (hdisj : Disjoint H₁ H₂) :
    ∃ O₁ O₂ : Set X, IsOpen O₁ ∧ IsOpen O₂ ∧ H₁ ⊆ O₁ ∧ O₁ ⊆ U₁ ∧ H₂ ⊆ O₂ ∧ O₂ ⊆ U₂ ∧
      Disjoint (closure O₁) (closure O₂) := by
  obtain ⟨A, B, hAo, hBo, hH₁A, hH₂B, hAB⟩ := normal_separation hH₁ hH₂ hdisj
  obtain ⟨O₁', hO₁'o, hH₁O₁', hclO₁'A⟩ := exists_open_closure_subset hH₁ hAo hH₁A
  let O₁ := O₁' ∩ U₁
  have hclO₁A : closure O₁ ⊆ A := (closure_mono inter_subset_left).trans hclO₁'A
  have hdisj2 : Disjoint (closure O₁) H₂ := hAB.mono hclO₁A hH₂B
  obtain ⟨O₂', hO₂'o, hH₂O₂', hclO₂'⟩ :=
    exists_open_closure_subset hH₂ isClosed_closure.isOpen_compl
      (Set.disjoint_left.mp hdisj2.symm)
  let O₂ := O₂' ∩ U₂
  refine ⟨O₁, O₂, hO₁'o.inter hU₁, hO₂'o.inter hU₂, subset_inter hH₁O₁' h1, inter_subset_right,
    subset_inter hH₂O₂' h2, inter_subset_right, ?_⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact (hclO₂' (closure_mono inter_subset_left hx2)) hx1

/-- Connected-set chain-intersection lemma: if a preconnected set `K` is covered by links `1..n`
of a taut chain `E` and meets both link `1` and link `n`, then `K` meets every adjacent overlap
`E.link i ∩ E.link (i + 1)` for `1 ≤ i < n`. -/
private theorem connected_chain_inter {X : Type*} [TopologicalSpace X] (E : TautCoverChain X)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n < E.length) {K : Set X} (hK : IsPreconnected K)
    (hKsub : K ⊆ ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ n), E.link i)
    (hK1 : (K ∩ E.link ⟨1, by omega⟩).Nonempty) (hKn : (K ∩ E.link ⟨n, hn⟩).Nonempty)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i < n) :
    (K ∩ (E.link ⟨i, by omega⟩ ∩ E.link ⟨i + 1, by omega⟩)).Nonempty := by
  let U : Set X := ⋃ (s : Fin E.length), ⋃ (_ : 1 ≤ s.val ∧ s.val ≤ i), E.link s
  let V : Set X := ⋃ (s : Fin E.length), ⋃ (_ : i + 1 ≤ s.val ∧ s.val ≤ n), E.link s
  have hUo : IsOpen U := isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦ E.isOpen_link s
  have hVo : IsOpen V := isOpen_iUnion fun s ↦ isOpen_iUnion fun _ ↦ E.isOpen_link s
  have hKUV : K ⊆ U ∪ V := fun x hx ↦ by
    obtain ⟨s, ⟨hs1, hsn⟩, hxs⟩ := mem_iUnion₂.mp (hKsub hx)
    by_cases hsi : s.val ≤ i
    · exact Or.inl (mem_iUnion₂.mpr ⟨s, ⟨hs1, hsi⟩, hxs⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨s, ⟨by omega, hsn⟩, hxs⟩)
  have hKU : (K ∩ U).Nonempty := by
    obtain ⟨x, hxK, hx1⟩ := hK1
    exact ⟨x, hxK, mem_iUnion₂.mpr ⟨⟨1, by omega⟩, ⟨le_rfl, hi1⟩, hx1⟩⟩
  have hKV : (K ∩ V).Nonempty := by
    obtain ⟨x, hxK, hxn⟩ := hKn
    exact ⟨x, hxK, mem_iUnion₂.mpr ⟨⟨n, hn⟩, ⟨by dsimp only; omega, le_rfl⟩, hxn⟩⟩
  obtain ⟨x, hxK, hxU, hxV⟩ := hK U V hUo hVo hKUV hKU hKV
  obtain ⟨s, ⟨hs1, hsi⟩, hxs⟩ := mem_iUnion₂.mp hxU
  obtain ⟨t, ⟨hti, htn⟩, hxt⟩ := mem_iUnion₂.mp hxV
  have hst := (E.inter_nonempty s t).mp ⟨x, hxs, hxt⟩
  have hs_eq : s = ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
  have ht_eq : t = ⟨i + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  exact ⟨x, hxK, hs_eq ▸ hxs, ht_eq ▸ hxt⟩

/-- Helper: given the separated open sets `O₁, O₂` and the two connecting continua `Z, Y` for
an unfolding step at link `0`, construct the unfolded taut covering chain `E'`. -/
private theorem TautCoverChain.unfold_at_zero_build {X : Type*} [MetricSpace X]
    (E : TautCoverChain X) (hE : 3 ≤ E.length)
    {V₀ H₁ H₂ O₁ O₂ Z Y : Set X} (hH12_cov : H₁ ∪ H₂ = V₀ᶜ)
    (hO₁o : IsOpen O₁) (hO₂o : IsOpen O₂)
    (hH₁O₁ : H₁ ⊆ O₁) (hH₂O₂ : H₂ ⊆ O₂) (hclO12 : Disjoint (closure O₁) (closure O₂))
    (hclV₀ : closure V₀ ⊆ E.link ⟨0, by omega⟩)
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k < E.length - 1)
    (hH₁U₁ : H₁ ⊆ ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ k), E.link i)
    (hH₂U₂ : H₂ ⊆ ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val), E.link i)
    (hZconn : IsPreconnected Z) (hZH₁ : Z ⊆ H₁)
    (hZ_E0 : (Z ∩ E.link ⟨0, by omega⟩).Nonempty)
    (hZ_E1 : (Z ∩ E.link ⟨1, by omega⟩).Nonempty)
    (hZ_Ek : (Z ∩ E.link ⟨k, by omega⟩).Nonempty)
    (hYconn : IsPreconnected Y) (hYH₂ : Y ⊆ H₂)
    (hY_E0 : (Y ∩ E.link ⟨0, by omega⟩).Nonempty)
    (hY_E1 : (Y ∩ E.link ⟨1, by omega⟩).Nonempty)
    (hY_EM : (Y ∩ E.link ⟨E.length - 1, by omega⟩).Nonempty) :
    ∃ (E' : TautCoverChain X) (hE'len : E'.length = k + (E.length - 1) + 1),
      ∀ r : Fin E'.length, E'.link r =
        if h1 : r.val < k then E.link ⟨k - r.val, by omega⟩ ∩ O₁
        else if h2 : r.val = k then E.link ⟨0, by omega⟩
        else E.link ⟨r.val - k, by have := r.isLt; omega⟩ ∩ O₂ := by
  let M := E.length - 1
  let L' := k + M + 1
  let linkFn : Fin L' → Set X := fun r ↦
    if h1 : r.val < k then E.link ⟨k - r.val, by omega⟩ ∩ O₁
    else if h2 : r.val = k then E.link ⟨0, by omega⟩
    else E.link ⟨r.val - k, by have := r.isLt; omega⟩ ∩ O₂
  have hZsub : Z ⊆ ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ k), E.link i :=
    hZH₁.trans hH₁U₁
  have htaut' : ∀ a b : Fin L', (closure (linkFn a) ∩ closure (linkFn b)).Nonempty →
      a.val ≤ b.val + 1 ∧ b.val ≤ a.val + 1 := by
    intro a b ⟨x, hxa, hxb⟩
    dsimp [linkFn] at hxa hxb
    split_ifs at hxa hxb with ha1 ha2 hb1 hb2
    · have := E.taut ⟨k - a.val, by omega⟩ ⟨k - b.val, by omega⟩
        ⟨x, closure_mono inter_subset_left hxa, closure_mono inter_subset_left hxb⟩
      dsimp only at this; omega
    · have := E.taut ⟨k - a.val, by omega⟩ ⟨0, by omega⟩
        ⟨x, closure_mono inter_subset_left hxa, hxb⟩
      dsimp only at this; omega
    · exact False.elim (Set.disjoint_left.mp hclO12
        (closure_mono inter_subset_right hxa) (closure_mono inter_subset_right hxb))
    · have := E.taut ⟨0, by omega⟩ ⟨k - b.val, by omega⟩
        ⟨x, hxa, closure_mono inter_subset_left hxb⟩
      dsimp only at this; omega
    · omega
    · have := E.taut ⟨0, by omega⟩ ⟨b.val - k, by have := b.isLt; omega⟩
        ⟨x, hxa, closure_mono inter_subset_left hxb⟩
      dsimp only at this; omega
    · exact False.elim (Set.disjoint_left.mp hclO12
        (closure_mono inter_subset_right hxb) (closure_mono inter_subset_right hxa))
    · have := E.taut ⟨a.val - k, by have := a.isLt; omega⟩ ⟨0, by omega⟩
        ⟨x, closure_mono inter_subset_left hxa, hxb⟩
      dsimp only at this; omega
    · have := E.taut ⟨a.val - k, by have := a.isLt; omega⟩ ⟨b.val - k, by have := b.isLt; omega⟩
        ⟨x, closure_mono inter_subset_left hxa, closure_mono inter_subset_left hxb⟩
      dsimp only at this; omega
  have hadj' : ∀ r : ℕ, (hr : r + 1 < L') →
      (linkFn ⟨r, by omega⟩ ∩ linkFn ⟨r + 1, hr⟩).Nonempty := by
    intro r hr
    by_cases hrk : r + 1 < k
    · obtain ⟨x, hxZ, hx1, hx2⟩ := connected_chain_inter E hk1 (by omega)
        hZconn hZsub hZ_E1 hZ_Ek (k - (r + 1)) (by omega) (by omega)
      refine ⟨x, ?_, ?_⟩
      · dsimp [linkFn]; simp only [show r < k by omega, ↓reduceDIte]
        have heq : (⟨k - (r + 1) + 1, by omega⟩ : Fin E.length) = ⟨k - r, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        exact ⟨heq ▸ hx2, hH₁O₁ (hZH₁ hxZ)⟩
      · dsimp [linkFn]; simp only [hrk, ↓reduceDIte]
        exact ⟨hx1, hH₁O₁ (hZH₁ hxZ)⟩
    · by_cases hrk1 : r + 1 = k
      · obtain ⟨x, hxZ, hx0⟩ := hZ_E0
        obtain ⟨i, ⟨hi1, _⟩, hxi⟩ := mem_iUnion₂.mp (hZsub hxZ)
        have h0i := (E.inter_nonempty ⟨0, by omega⟩ i).mp ⟨x, hx0, hxi⟩
        have hi1_eq : i = ⟨1, by omega⟩ := Fin.ext (by dsimp only at h0i ⊢; omega)
        refine ⟨x, ?_, ?_⟩
        · dsimp [linkFn]; simp only [show r < k by omega, ↓reduceDIte]
          have heq : (⟨1, by omega⟩ : Fin E.length) = ⟨k - r, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          exact ⟨heq ▸ hi1_eq ▸ hxi, hH₁O₁ (hZH₁ hxZ)⟩
        · dsimp [linkFn]; simpa [hrk1] using hx0
      · by_cases hrk2 : r = k
        · obtain ⟨x, hxY, hx0⟩ := hY_E0
          obtain ⟨i, hi1, hxi⟩ := mem_iUnion₂.mp (hH₂U₂ (hYH₂ hxY))
          have h0i := (E.inter_nonempty ⟨0, by omega⟩ i).mp ⟨x, hx0, hxi⟩
          have hi1_eq : i = ⟨1, by omega⟩ := Fin.ext (by dsimp only at h0i ⊢; omega)
          refine ⟨x, ?_, ?_⟩
          · dsimp [linkFn]; simpa [hrk2] using hx0
          · dsimp [linkFn]
            simp only [show ¬(r + 1 < k) by omega, show ¬(r + 1 = k) by omega, ↓reduceDIte]
            have heq : (⟨1, by omega⟩ : Fin E.length) = ⟨r + 1 - k, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            exact ⟨heq ▸ hi1_eq ▸ hxi, hH₂O₂ (hYH₂ hxY)⟩
        · have hYsub : Y ⊆ ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ M), E.link i := by
            intro z hz
            obtain ⟨i, hi1, hzi⟩ := mem_iUnion₂.mp (hH₂U₂ (hYH₂ hz))
            exact mem_iUnion₂.mpr ⟨i, ⟨hi1, by have := i.isLt; omega⟩, hzi⟩
          obtain ⟨x, hxY, hx1, hx2⟩ := connected_chain_inter E (by omega) (by omega)
            hYconn hYsub hY_E1 hY_EM (r - k) (by omega) (by omega)
          refine ⟨x, ?_, ?_⟩
          · dsimp [linkFn]
            simp only [show ¬(r < k) by omega, show ¬(r = k) by omega, ↓reduceDIte]
            exact ⟨hx1, hH₂O₂ (hYH₂ hxY)⟩
          · dsimp [linkFn]
            simp only [show ¬(r + 1 < k) by omega, show ¬(r + 1 = k) by omega, ↓reduceDIte]
            have heq : (⟨r - k + 1, by omega⟩ : Fin E.length) = ⟨r + 1 - k, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            exact ⟨heq ▸ hx2, hH₂O₂ (hYH₂ hxY)⟩
  let E' : TautCoverChain X :=
    { length := L'
      length_pos := by omega
      link := linkFn
      isOpen_link := fun r ↦ by
        dsimp [linkFn]; split_ifs
        · exact (E.isOpen_link _).inter hO₁o
        · exact E.isOpen_link _
        · exact (E.isOpen_link _).inter hO₂o
      inter_nonempty := fun a b ↦ by
        constructor
        · rintro ⟨x, hxa, hxb⟩
          exact htaut' a b ⟨x, subset_closure hxa, subset_closure hxb⟩
        · rintro ⟨hab, hba⟩
          by_cases heq : a = b
          · subst heq
            by_cases ha : a.val + 1 < L'
            · obtain ⟨x, hx, _⟩ := hadj' a.val ha; exact ⟨x, hx, hx⟩
            · obtain ⟨x, _, hx⟩ := hadj' (a.val - 1) (by have := a.isLt; omega)
              have ha_eq : (⟨a.val - 1 + 1, by have := a.isLt; omega⟩ : Fin L') = a :=
                Fin.ext (by dsimp only; omega)
              exact ⟨x, ha_eq ▸ hx, ha_eq ▸ hx⟩
          · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with hlt | hgt
            · have hb_eq : b = ⟨a.val + 1, by have := b.isLt; omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hb_eq]; exact hadj' a.val (by have := b.isLt; omega)
            · have ha_eq : a = ⟨b.val + 1, by have := a.isLt; omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [ha_eq, inter_comm]; exact hadj' b.val (by have := a.isLt; omega)
      cover := fun x _ ↦ by
        by_cases hxV₀ : x ∈ V₀
        · refine mem_iUnion.mpr ⟨⟨k, by dsimp only; omega⟩, ?_⟩
          dsimp [linkFn]; simp only [lt_irrefl, ↓reduceDIte]; exact hclV₀ (subset_closure hxV₀)
        · have hx12 : x ∈ H₁ ∪ H₂ := hH12_cov.symm ▸ (hxV₀ : x ∈ V₀ᶜ)
          rcases hx12 with hx1 | hx2
          · obtain ⟨i, ⟨hi1, hik⟩, hxi⟩ := mem_iUnion₂.mp (hH₁U₁ hx1)
            refine mem_iUnion.mpr ⟨⟨k - i.val, by dsimp [L', M]; omega⟩, ?_⟩
            dsimp [linkFn]; simp only [show k - i.val < k by omega, ↓reduceDIte]
            have heq : (⟨k - (k - i.val), by omega⟩ : Fin E.length) = i :=
              Fin.ext (by dsimp only; omega)
            exact ⟨heq.symm ▸ hxi, hH₁O₁ hx1⟩
          · obtain ⟨i, hi1, hxi⟩ := mem_iUnion₂.mp (hH₂U₂ hx2)
            refine mem_iUnion.mpr ⟨⟨k + i.val, by have := i.isLt; dsimp [L', M]; omega⟩, ?_⟩
            dsimp [linkFn]
            simp only [show ¬(k + i.val < k) by omega, show ¬(k + i.val = k) by omega, ↓reduceDIte]
            have heq : (⟨k + i.val - k, by have := i.isLt; omega⟩ : Fin E.length) = i :=
              Fin.ext (by dsimp only; omega)
            exact ⟨heq.symm ▸ hxi, hH₂O₂ hx2⟩
      taut := htaut' }
  exact ⟨E', rfl, fun _ ↦ rfl⟩

/-- Single unfolding step at link `0` of a taut covering chain `E`. Given an open `V₀ ⊇ tipZero`
with `closure V₀ ⊆ E.link 0` and a minimal `1 ≤ k < M` such that `Z := connectedComponentIn V₀ᶜ p`
is covered by `E.link 1 .. E.link k`, unfolds `E` into `[E_k ∩ O₁, ..., E_1 ∩ O₁, E_0, E_1 ∩ O₂,
..., E_M ∩ O₂]`, preserving mesh and keeping `tipLast` exclusive at the far end. -/
private theorem TautCoverChain.unfold_at_zero {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] (E : TautCoverChain X) (hE : 3 ≤ E.length)
    (hW₀ : E.tipZero.Nonempty) (hWM : E.tipLast.Nonempty)
    {V₀ : Set X} (hV₀o : IsOpen V₀) (hW₀V₀ : E.tipZero ⊆ V₀)
    (hclV₀ : closure V₀ ⊆ E.link ⟨0, by omega⟩)
    {p : X} (hp : p ∈ V₀ᶜ) {k : ℕ} (hk1 : 1 ≤ k) (hkM : k < E.length - 1)
    (hZsub : connectedComponentIn V₀ᶜ p ⊆
      ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ k), E.link i)
    (hZmin : 2 ≤ k → ¬(connectedComponentIn V₀ᶜ p ⊆
      ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ k - 1), E.link i)) :
    ∃ (E' : TautCoverChain X) (hE'len : E'.length = k + (E.length - 1) + 1),
      (∀ ε, E.HasMesh ε → E'.HasMesh ε) ∧
      (∀ y ∈ E.tipLast, ∀ r : Fin E'.length, y ∈ E'.link r → r.val = E'.length - 1) ∧
      E.tipLast ⊆ E'.tipLast ∧
      (connectedComponentIn V₀ᶜ p ⊆
        ⋃ (r : Fin E'.length), ⋃ (_ : r.val ≤ k - 1), E'.link r) ∧
      (k = 1 → p ∈ E'.link ⟨0, by omega⟩) ∧
      (2 ≤ k → (connectedComponentIn V₀ᶜ p ∩ E'.tipZero).Nonempty) := by
  let M := E.length - 1
  let Z := connectedComponentIn V₀ᶜ p
  let U₁ : Set X := ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ k), E.link i
  let U₂ : Set X := ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val), E.link i
  have hU₁o : IsOpen U₁ := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ E.isOpen_link i
  have hU₂o : IsOpen U₂ := isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ E.isOpen_link i
  obtain ⟨H₁, H₂, hH₁c, hH₂c, hH12_disj, hH12_cov, hZH₁, hH₁U₁⟩ :=
    exists_clopen_separation_of_component_subset hV₀o.isClosed_compl hU₁o hp hZsub
  have hV₀c_sub : V₀ᶜ ⊆ U₂ := fun x hx ↦ by
    have : x ∉ E.tipZero := fun h ↦ hx (hW₀V₀ h)
    rwa [TautCoverChain.tipZero, mem_compl_iff, not_not] at this
  have hH₂U₂ : H₂ ⊆ U₂ := fun x hx ↦ hV₀c_sub (hH12_cov.symm ▸ Or.inr hx)
  obtain ⟨O₁, O₂, hO₁o, hO₂o, hH₁O₁, hO₁U₁, hH₂O₂, hO₂U₂, hclO12⟩ :=
    exists_disjoint_open_closure_sep hH₁c hH₂c hU₁o hU₂o hH₁U₁ hH₂U₂ hH12_disj
  have hV₀ne : V₀.Nonempty := hW₀.mono hW₀V₀
  have hZ_E0 : (Z ∩ E.link ⟨0, by omega⟩).Nonempty := by
    obtain ⟨x, hxZ, hxcl⟩ := connectedComponentIn_diff_inter_closure_nonempty
      isPreconnected_univ isCompact_univ hV₀o (by obtain ⟨v, hv⟩ := hV₀ne; exact ⟨v, trivial, hv⟩)
      (show p ∈ (univ : Set X) \ V₀ from ⟨trivial, hp⟩)
    have hxZ' : x ∈ Z := by rwa [show (univ : Set X) \ V₀ = V₀ᶜ from by ext; simp] at hxZ
    exact ⟨x, hxZ', hclV₀ hxcl⟩
  have hZ_E1 : (Z ∩ E.link ⟨1, by omega⟩).Nonempty := by
    obtain ⟨x, hxZ, hx0⟩ := hZ_E0
    obtain ⟨i, ⟨hi1, _⟩, hxi⟩ := mem_iUnion₂.mp (hZsub hxZ)
    have h0i := (E.inter_nonempty ⟨0, by omega⟩ i).mp ⟨x, hx0, hxi⟩
    have hi_eq : i = ⟨1, by omega⟩ := Fin.ext (by dsimp only at h0i ⊢; omega)
    exact ⟨x, hxZ, hi_eq ▸ hxi⟩
  have hZ_Ek : (Z ∩ E.link ⟨k, by omega⟩).Nonempty := by
    by_cases hk1' : k = 1
    · subst hk1'; exact hZ_E1
    · have hnot := hZmin (by omega)
      rw [Set.not_subset] at hnot
      obtain ⟨x, hxZ, hxnot⟩ := hnot
      obtain ⟨i, ⟨hi1, hik⟩, hxi⟩ := mem_iUnion₂.mp (hZsub hxZ)
      have hik_eq : i = ⟨k, by omega⟩ := Fin.ext (by
        dsimp only; by_contra hne; exact hxnot (mem_iUnion₂.mpr ⟨i, ⟨hi1, by omega⟩, hxi⟩))
      exact ⟨x, hxZ, hik_eq ▸ hxi⟩
  obtain ⟨q₀, hq₀M⟩ := hWM
  have hWM_sub_H₂ : E.tipLast ⊆ H₂ := fun y hy ↦ by
    have hyV₀c : y ∈ V₀ᶜ := fun hyV₀ ↦ by
      have hy0 := hclV₀ (subset_closure hyV₀)
      exact hy (mem_iUnion₂.mpr ⟨⟨0, by omega⟩, by dsimp only; omega, hy0⟩)
    rcases hH12_cov.symm ▸ hyV₀c with hy1 | hy2
    · exfalso
      obtain ⟨i, ⟨_, hik⟩, hyi⟩ := mem_iUnion₂.mp (hH₁U₁ hy1)
      exact hy (mem_iUnion₂.mpr ⟨i, by omega, hyi⟩)
    · exact hy2
  have hq₀V₀c : q₀ ∈ V₀ᶜ := hH12_cov.symm ▸ Or.inr (hWM_sub_H₂ hq₀M)
  let Y := connectedComponentIn V₀ᶜ q₀
  have hY_H₂ : Y ⊆ H₂ := by
    have hconn : IsPreconnected Y := isPreconnected_connectedComponentIn
    have hY_sub : Y ⊆ H₁ ∪ H₂ := (connectedComponentIn_subset V₀ᶜ q₀).trans hH12_cov.symm.subset
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨y, hyY, hynot2⟩ := hnot
    have hcov : Y ⊆ H₂ᶜ ∪ H₁ᶜ := fun z hz ↦ by
      rcases hY_sub hz with hz1 | hz2
      · exact Or.inl fun hz2 ↦ Set.disjoint_left.mp hH12_disj hz1 hz2
      · exact Or.inr fun hz1 ↦ Set.disjoint_left.mp hH12_disj hz1 hz2
    obtain ⟨z, hzY, hznot2, hznot1⟩ := hconn H₂ᶜ H₁ᶜ hH₂c.isOpen_compl hH₁c.isOpen_compl hcov
      ⟨y, hyY, hynot2⟩ ⟨q₀, mem_connectedComponentIn hq₀V₀c,
        fun h1 ↦ Set.disjoint_left.mp hH12_disj h1 (hWM_sub_H₂ hq₀M)⟩
    rcases hY_sub hzY with hz1 | hz2
    · exact hznot1 hz1
    · exact hznot2 hz2
  have hY_E0 : (Y ∩ E.link ⟨0, by omega⟩).Nonempty := by
    obtain ⟨x, hxY, hxcl⟩ := connectedComponentIn_diff_inter_closure_nonempty
      isPreconnected_univ isCompact_univ hV₀o (by obtain ⟨v, hv⟩ := hV₀ne; exact ⟨v, trivial, hv⟩)
      (show q₀ ∈ (univ : Set X) \ V₀ from ⟨trivial, hq₀V₀c⟩)
    have hxY' : x ∈ Y := by rwa [show (univ : Set X) \ V₀ = V₀ᶜ from by ext; simp] at hxY
    exact ⟨x, hxY', hclV₀ hxcl⟩
  have hY_E1 : (Y ∩ E.link ⟨1, by omega⟩).Nonempty := by
    obtain ⟨x, hxY, hx0⟩ := hY_E0
    obtain ⟨i, hi1, hxi⟩ := mem_iUnion₂.mp (hH₂U₂ (hY_H₂ hxY))
    have h0i := (E.inter_nonempty ⟨0, by omega⟩ i).mp ⟨x, hx0, hxi⟩
    have hi_eq : i = ⟨1, by omega⟩ := Fin.ext (by dsimp only at h0i ⊢; omega)
    exact ⟨x, hxY, hi_eq ▸ hxi⟩
  have hY_EM : (Y ∩ E.link ⟨M, by omega⟩).Nonempty :=
    ⟨q₀, mem_connectedComponentIn hq₀V₀c, E.tipLast_subset_link_last hq₀M⟩
  obtain ⟨E', hE'len, hE'link⟩ := E.unfold_at_zero_build hE hH12_cov hO₁o hO₂o hH₁O₁ hH₂O₂ hclO12
    hclV₀ hk1 hkM hH₁U₁ hH₂U₂ isPreconnected_connectedComponentIn hZH₁ hZ_E0 hZ_E1 hZ_Ek
    isPreconnected_connectedComponentIn hY_H₂ hY_E0 hY_E1 hY_EM
  have hWM_excl : ∀ y ∈ E.tipLast, ∀ r : Fin E'.length, y ∈ E'.link r → r.val = E'.length - 1 := by
    intro y hy r hyr
    have hyH₂ : y ∈ H₂ := hWM_sub_H₂ hy
    rw [hE'link r] at hyr
    split_ifs at hyr with h1 h2
    · exact False.elim (Set.disjoint_left.mp hclO12
        (subset_closure hyr.2) (subset_closure (hH₂O₂ hyH₂)))
    · exact False.elim (hy (mem_iUnion₂.mpr ⟨⟨0, by omega⟩, by dsimp only; omega, hyr⟩))
    · by_contra hne
      have hrLt := r.isLt
      exact hy (mem_iUnion₂.mpr ⟨⟨r.val - k, by omega⟩, by dsimp only; omega, hyr.1⟩)
  refine ⟨E', hE'len, ?_, hWM_excl, ?_, ?_, ?_, ?_⟩
  · intro ε hε r x hx y hy
    rw [hE'link r] at hx hy
    split_ifs at hx hy
    · exact hε _ x hx.1 y hy.1
    · exact hε _ x hx y hy
    · exact hε _ x hx.1 y hy.1
  · intro y hy
    rw [TautCoverChain.tipLast, mem_compl_iff]
    intro hmem
    obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.mp hmem
    have := hWM_excl y hy r hyr; omega
  · intro z hz
    obtain ⟨i, ⟨hi1, hik⟩, hzi⟩ := mem_iUnion₂.mp (hZsub hz)
    refine mem_iUnion₂.mpr ⟨⟨k - i.val, by omega⟩, by dsimp only; omega, ?_⟩
    rw [hE'link ⟨k - i.val, by omega⟩]
    simp only [show k - i.val < k by omega, ↓reduceDIte]
    have heq : (⟨k - (k - i.val), by omega⟩ : Fin E.length) = i := Fin.ext (by dsimp only; omega)
    exact ⟨heq.symm ▸ hzi, hH₁O₁ (hZH₁ hz)⟩
  · intro hk1'
    have hpZ : p ∈ Z := mem_connectedComponentIn hp
    obtain ⟨i, ⟨hi1, hik⟩, hpi⟩ := mem_iUnion₂.mp (hZsub hpZ)
    have hi_eq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hE'link ⟨0, by omega⟩]
    simp only [show 0 < k by omega, ↓reduceDIte]
    have heq : (⟨k - 0, by omega⟩ : Fin E.length) = ⟨k, by omega⟩ := Fin.ext (by simp)
    exact ⟨heq ▸ hi_eq ▸ hpi, hH₁O₁ (hZH₁ hpZ)⟩
  · intro hk2
    have hnot := hZmin hk2
    rw [Set.not_subset] at hnot
    obtain ⟨z, hzZ, hznot⟩ := hnot
    obtain ⟨i, ⟨hi1, hik⟩, hzi⟩ := mem_iUnion₂.mp (hZsub hzZ)
    have hi_eq : i = ⟨k, by omega⟩ := Fin.ext (by
      dsimp only; by_contra hne; exact hznot (mem_iUnion₂.mpr ⟨i, ⟨hi1, by omega⟩, hzi⟩))
    refine ⟨z, hzZ, ?_⟩
    rw [TautCoverChain.tipZero, mem_compl_iff]
    intro hmem
    obtain ⟨r, hr1, hzr⟩ := mem_iUnion₂.mp hmem
    rw [hE'link r] at hzr
    split_ifs at hzr with h1 h2
    · exact hznot (mem_iUnion₂.mpr
        ⟨⟨k - r.val, by omega⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, hzr.1⟩)
    · have h0k := (E.inter_nonempty ⟨0, by omega⟩ ⟨k, by omega⟩).mp ⟨z, hzr, hi_eq ▸ hzi⟩
      dsimp only at h0k; omega
    · exact Set.disjoint_left.mp hclO12
        (subset_closure (hH₁O₁ (hZH₁ hzZ))) (subset_closure hzr.2)

/-- Inductive prefix unfolding: if a subcontinuum `K` containing `p` lies in `E.link 0 .. E.link m`
(`m < E.length - 1`) and meets `E.tipZero`, we can unfold `E` at the `0`-end without disturbing
`E.tipLast` until `p ∈ F.link 0`. -/
private theorem unfold_prefix_ind {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (hNest : HasNestedSubcontinua X) (p : X) :
    ∀ (m : ℕ) (E : TautCoverChain X), 3 ≤ E.length → m < E.length - 1 →
      E.tipLast.Nonempty →
      ∀ (K : Set X), IsCompact K → IsPreconnected K → p ∈ K →
        (K ⊆ ⋃ (i : Fin E.length), ⋃ (_ : i.val ≤ m), E.link i) →
        (K ∩ E.tipZero).Nonempty →
        ∃ (F : TautCoverChain X) (hF2 : 2 ≤ F.length),
          (∀ ε, E.HasMesh ε → F.HasMesh ε) ∧
          p ∈ F.link ⟨0, by omega⟩ ∧
          (∀ y ∈ E.tipLast, ∀ r : Fin F.length, y ∈ F.link r → r.val = F.length - 1) ∧
          E.tipLast ⊆ F.tipLast := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro E hE hm hWM K hKc hKconn hpK hKsub hKW₀
    by_cases hp0 : p ∈ E.link ⟨0, by omega⟩
    · refine ⟨E, by omega, fun _ h ↦ h, hp0, fun y hy r hyr ↦ ?_, Subset.rfl⟩
      by_contra hne
      have := r.isLt
      exact hy (mem_iUnion₂.mpr ⟨r, by omega, hyr⟩)
    · have hW₀ : E.tipZero.Nonempty := hKW₀.mono inter_subset_right
      have hV₀_sub : E.tipZero ⊆ E.link ⟨0, by omega⟩ \ {p} := fun x hx ↦
        ⟨E.tipZero_subset_link_zero hx, fun hxp ↦ hp0 (mem_singleton_iff.mp hxp ▸
          E.tipZero_subset_link_zero hx)⟩
      obtain ⟨V₀, hV₀o, hW₀V₀, hclV₀⟩ := exists_open_closure_subset E.isClosed_tipZero
        ((E.isOpen_link ⟨0, by omega⟩).sdiff isClosed_singleton) hV₀_sub
      have hclV₀_E0 : closure V₀ ⊆ E.link ⟨0, by omega⟩ := hclV₀.trans sdiff_subset
      have hpV₀c : p ∈ V₀ᶜ := fun hpV₀ ↦ (hclV₀ (subset_closure hpV₀)).2 rfl
      let Z := connectedComponentIn V₀ᶜ p
      have hZc : IsCompact Z :=
        (isClosed_connectedComponentIn_of_isClosed hV₀o.isClosed_compl p).isCompact
      have hZK : Z ⊆ K := by
        rcases hNest Z K hZc isPreconnected_connectedComponentIn hKc hKconn
            ⟨p, mem_connectedComponentIn hpV₀c, hpK⟩ with h1 | h2
        · exact h1
        · exfalso
          obtain ⟨w, hwK, hwW₀⟩ := hKW₀
          exact connectedComponentIn_subset V₀ᶜ p (h2 hwK) (hW₀V₀ hwW₀)
      have hm1 : 1 ≤ m := by
        obtain ⟨ip, hipm, hpip⟩ := mem_iUnion₂.mp (hKsub hpK)
        have hip0 : ip.val ≠ 0 := fun h ↦ hp0 ((Fin.ext h : ip = ⟨0, by omega⟩) ▸ hpip)
        omega
      have hZ_in_m : Z ⊆ ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ m), E.link i := by
        intro z hz
        obtain ⟨i, him, hzi⟩ := mem_iUnion₂.mp (hKsub (hZK hz))
        by_cases hi1 : 1 ≤ i.val
        · exact mem_iUnion₂.mpr ⟨i, ⟨hi1, him⟩, hzi⟩
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hnot0 : z ∉ E.tipZero := fun h ↦ connectedComponentIn_subset V₀ᶜ p hz (hW₀V₀ h)
          rw [TautCoverChain.tipZero, mem_compl_iff, not_not] at hnot0
          obtain ⟨j, hj1, hzj⟩ := mem_iUnion₂.mp hnot0
          have h0j := (E.inter_nonempty ⟨0, by omega⟩ j).mp ⟨z, hi0 ▸ hzi, hzj⟩
          exact mem_iUnion₂.mpr ⟨j, ⟨hj1, by omega⟩, hzj⟩
      classical
      let S : Finset ℕ := (Finset.Icc 1 m).filter (fun k ↦
        Z ⊆ ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ k), E.link i)
      have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_rfl⟩, hZ_in_m⟩
      let k := S.min' ⟨m, hmS⟩
      obtain ⟨hkIcc, hZsub⟩ := Finset.mem_filter.mp (Finset.min'_mem S ⟨m, hmS⟩)
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hkIcc
      have hZmin : 2 ≤ k → ¬(Z ⊆ ⋃ (i : Fin E.length),
          ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ k - 1), E.link i) := fun hk2 hsub ↦ by
        have hk1S : k - 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsub⟩
        have hle : k ≤ k - 1 := Finset.min'_le S (k - 1) hk1S
        omega
      obtain ⟨E', hE'len, hE'mesh, hE'excl, hE'tip, hE'Zsub, hE'k1, hE'k2⟩ :=
        E.unfold_at_zero hE hW₀ hWM hV₀o hW₀V₀ hclV₀_E0 hpV₀c hk1 (by omega) hZsub hZmin
      by_cases hk1' : k = 1
      · exact ⟨E', by omega, hE'mesh, hE'k1 hk1', hE'excl, hE'tip⟩
      · obtain ⟨F, hF2, hFmesh, hpF, hFexcl, hFtip⟩ :=
          ih (k - 1) (by omega) E' (by omega) (by omega) (hWM.mono hE'tip)
            Z hZc isPreconnected_connectedComponentIn (mem_connectedComponentIn hpV₀c)
            hE'Zsub (hE'k2 (by omega))
        exact ⟨F, hF2, fun ε hε ↦ hFmesh ε (hE'mesh ε hε), hpF,
          fun y hy ↦ hFexcl y (hE'tip hy), hE'tip.trans hFtip⟩

/-- Unfold a chain `E` from the `0`-end to bring `p` to link `0`, preserving `E.tipLast`,
assuming `connectedComponentIn V₀ᶜ p ⊆ V_Mᶜ`. -/
private theorem unfold_from_disjoint_tip {X : Type*} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] (hNest : HasNestedSubcontinua X) (E : TautCoverChain X)
    (hE : 3 ≤ E.length) (hW₀ : E.tipZero.Nonempty) (hWM : E.tipLast.Nonempty)
    {V₀ V_M : Set X} (hV₀o : IsOpen V₀) (hW₀V₀ : E.tipZero ⊆ V₀)
    (hclV₀ : closure V₀ ⊆ E.link ⟨0, by omega⟩)
    (hW_MV : E.tipLast ⊆ V_M)
    {p : X} (hpV₀c : p ∈ V₀ᶜ) (hdisj : connectedComponentIn V₀ᶜ p ⊆ V_Mᶜ) :
    ∃ (F : TautCoverChain X) (hF2 : 2 ≤ F.length),
      (∀ ε, E.HasMesh ε → F.HasMesh ε) ∧
      p ∈ F.link ⟨0, by omega⟩ ∧
      (∀ y ∈ E.tipLast, ∀ r : Fin F.length, y ∈ F.link r → r.val = F.length - 1) ∧
      E.tipLast ⊆ F.tipLast := by
  let M := E.length - 1
  let Z := connectedComponentIn V₀ᶜ p
  have hZc : IsCompact Z :=
    (isClosed_connectedComponentIn_of_isClosed hV₀o.isClosed_compl p).isCompact
  have hZ_in : Z ⊆ ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ M - 1), E.link i := by
    intro z hz
    have hz_notM : z ∉ E.tipLast := fun h ↦ hdisj hz (hW_MV h)
    rw [TautCoverChain.tipLast, mem_compl_iff, not_not] at hz_notM
    obtain ⟨i, hiM, hzi⟩ := mem_iUnion₂.mp hz_notM
    by_cases hi1 : 1 ≤ i.val
    · exact mem_iUnion₂.mpr ⟨i, ⟨hi1, by omega⟩, hzi⟩
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hz_not0 : z ∉ E.tipZero := fun h ↦ connectedComponentIn_subset V₀ᶜ p hz (hW₀V₀ h)
      rw [TautCoverChain.tipZero, mem_compl_iff, not_not] at hz_not0
      obtain ⟨j, hj1, hzj⟩ := mem_iUnion₂.mp hz_not0
      have h0j := (E.inter_nonempty ⟨0, by omega⟩ j).mp ⟨z, hi0 ▸ hzi, hzj⟩
      exact mem_iUnion₂.mpr ⟨j, ⟨hj1, by omega⟩, hzj⟩
  classical
  let S : Finset ℕ := (Finset.Icc 1 (M - 1)).filter (fun k ↦
    Z ⊆ ⋃ (i : Fin E.length), ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ k), E.link i)
  have hMS : M - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hZ_in⟩
  let k := S.min' ⟨M - 1, hMS⟩
  obtain ⟨hkIcc, hZsub⟩ := Finset.mem_filter.mp (Finset.min'_mem S ⟨M - 1, hMS⟩)
  obtain ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hkIcc
  have hZmin : 2 ≤ k → ¬(Z ⊆ ⋃ (i : Fin E.length),
      ⋃ (_ : 1 ≤ i.val ∧ i.val ≤ k - 1), E.link i) := fun hk2 hsub ↦ by
    have hk1S : k - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hsub⟩
    have hle : k ≤ k - 1 := Finset.min'_le S (k - 1) hk1S
    omega
  obtain ⟨E', hE'len, hE'mesh, hE'excl, hE'tip, hE'Zsub, hE'k1, hE'k2⟩ :=
    E.unfold_at_zero hE hW₀ hWM hV₀o hW₀V₀ hclV₀ hpV₀c hk1 (by omega) hZsub hZmin
  by_cases hk1' : k = 1
  · exact ⟨E', by omega, hE'mesh, hE'k1 hk1', hE'excl, hE'tip⟩
  · obtain ⟨F, hF2, hFmesh, hpF, hFexcl, hFtip⟩ :=
      unfold_prefix_ind hNest p (k - 1) E' (by omega) (by omega) (hWM.mono hE'tip)
        Z hZc isPreconnected_connectedComponentIn (mem_connectedComponentIn hpV₀c)
        hE'Zsub (hE'k2 (by omega))
    exact ⟨F, hF2, fun ε hε ↦ hFmesh ε (hE'mesh ε hε), hpF,
      fun y hy ↦ hFexcl y (hE'tip hy), hE'tip.trans hFtip⟩

/-- Bing's 1-endpoint theorem on `PseudoArcConstruction.Space`: every point is exclusively in the
first link of arbitrarily fine taut covering chains with nonempty opposite tip. -/
private theorem exists_tautCoverChain_start_at (p : PseudoArcConstruction.Space)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : TautCoverChain PseudoArcConstruction.Space),
      2 ≤ C.length ∧ C.HasMesh ε ∧
      (∀ s : Fin C.length, p ∈ C.link s → s.val = 0) ∧
      C.tipLast.Nonempty := by
  obtain ⟨q₀, hq₀p⟩ := exists_ne p
  let ε' := min ε (dist p q₀ / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos (dist_pos.mpr hq₀p.symm))
  obtain ⟨E0, hE0mesh⟩ := exists_stageChain_hasMesh hε'
  have hproper : ∀ i : Fin E0.length, E0.link i ≠ univ := fun i h ↦ by
    have hlt := hE0mesh i p (h ▸ mem_univ p) q₀ (h ▸ mem_univ q₀)
    have hle : ε' ≤ dist p q₀ / 2 := min_le_right _ _
    linarith [dist_pos.mpr hq₀p.symm]
  obtain ⟨E, hE2, hEmesh', hW₀, hWM⟩ := E0.trim_ends _ rfl hproper
  have hEmesh : E.HasMesh ε := fun i x hx y hy ↦
    (hEmesh' ε' hE0mesh i x hx y hy).trans_le (min_le_left _ _)
  have finish : ∀ F : TautCoverChain PseudoArcConstruction.Space, (hF2 : 2 ≤ F.length) →
      F.HasMesh ε → p ∈ F.link ⟨0, by omega⟩ → F.tipLast.Nonempty →
      ∃ C : TautCoverChain PseudoArcConstruction.Space, 2 ≤ C.length ∧ C.HasMesh ε ∧
        (∀ s : Fin C.length, p ∈ C.link s → s.val = 0) ∧ C.tipLast.Nonempty := by
    intro F hF2 hFmesh hpF hFtip
    obtain ⟨C, hClen, hCsub, _, hCexcl⟩ := F.make_exclusive_zero hF2 hpF
    refine ⟨C, by omega, fun i x hx y hy ↦ hFmesh ⟨i.val, by have := i.isLt; omega⟩ x
      (hCsub i hx) y (hCsub i hy), hCexcl, ?_⟩
    obtain ⟨y, hy⟩ := hFtip
    refine ⟨y, ?_⟩
    rw [TautCoverChain.tipLast, mem_compl_iff]
    intro hmem
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hmem
    exact hy (mem_iUnion₂.mpr
      ⟨⟨i.val, by have := i.isLt; omega⟩, by dsimp only; omega, hCsub i hyi⟩)
  by_cases hp0 : p ∈ E.link ⟨0, by omega⟩
  · exact finish E hE2 hEmesh hp0 hWM
  · by_cases hpM : p ∈ E.link ⟨E.length - 1, by omega⟩
    · have hrev_len : E.rev.length = E.length := rfl
      refine finish E.rev (by omega) (TautCoverChain.rev_hasMesh hEmesh) ?_ (by rwa [E.tipLast_rev])
      simpa [TautCoverChain.rev] using hpM
    · have hE3 : 3 ≤ E.length := by
        obtain ⟨i, hi⟩ := E.exists_mem p
        have h0 : i.val ≠ 0 := fun h ↦ hp0 ((Fin.ext h : i = ⟨0, by omega⟩) ▸ hi)
        have hl : i.val ≠ E.length - 1 :=
          fun h ↦ hpM ((Fin.ext h : i = ⟨E.length - 1, by omega⟩) ▸ hi)
        have := i.isLt; omega
      obtain ⟨V₀, hV₀o, hW₀V₀, hclV₀⟩ := exists_open_closure_subset E.isClosed_tipZero
        ((E.isOpen_link ⟨0, by omega⟩).sdiff isClosed_singleton)
        (fun x hx ↦ ⟨E.tipZero_subset_link_zero hx, fun hxp ↦ by
          have hx0 := E.tipZero_subset_link_zero hx
          rw [mem_singleton_iff.mp hxp] at hx0; exact hp0 hx0⟩)
      obtain ⟨V_M, hVMo, hWMVM, hclVM⟩ := exists_open_closure_subset E.isClosed_tipLast
        ((E.isOpen_link ⟨E.length - 1, by omega⟩).sdiff isClosed_singleton)
        (fun x hx ↦ ⟨E.tipLast_subset_link_last hx, fun hxp ↦ by
          have hxl := E.tipLast_subset_link_last hx
          rw [mem_singleton_iff.mp hxp] at hxl; exact hpM hxl⟩)
      have hpV₀c : p ∈ V₀ᶜ := fun h ↦ (hclV₀ (subset_closure h)).2 rfl
      have hpVMc : p ∈ V_Mᶜ := fun h ↦ (hclVM (subset_closure h)).2 rfl
      let A := connectedComponentIn V₀ᶜ p
      let B := connectedComponentIn V_Mᶜ p
      rcases PseudoArcConstruction.hasNestedSubcontinua A B
          (isClosed_connectedComponentIn_of_isClosed hV₀o.isClosed_compl p).isCompact
          isPreconnected_connectedComponentIn
          (isClosed_connectedComponentIn_of_isClosed hVMo.isClosed_compl p).isCompact
          isPreconnected_connectedComponentIn
          ⟨p, mem_connectedComponentIn hpV₀c, mem_connectedComponentIn hpVMc⟩ with hAB | hBA
      · obtain ⟨F, hF2, hFmesh, hpF, _, hFtip⟩ := unfold_from_disjoint_tip
          PseudoArcConstruction.hasNestedSubcontinua E hE3 hW₀ hWM hV₀o hW₀V₀
          (hclV₀.trans sdiff_subset) hWMVM hpV₀c (hAB.trans (connectedComponentIn_subset V_Mᶜ p))
        exact finish F hF2 (hFmesh ε hEmesh) hpF (hWM.mono hFtip)
      · have hrev_len : E.rev.length = E.length := rfl
        have hErev_cl : closure V_M ⊆ E.rev.link ⟨0, by omega⟩ := by
          simpa [TautCoverChain.rev] using hclVM.trans sdiff_subset
        obtain ⟨F, hF2, hFmesh, hpF, _, hFtip⟩ := unfold_from_disjoint_tip
          PseudoArcConstruction.hasNestedSubcontinua E.rev (by omega) (by rwa [E.tipZero_rev])
          (by rwa [E.tipLast_rev]) hVMo (by rwa [E.tipZero_rev]) hErev_cl
          (by rwa [E.tipLast_rev]) hpVMc (hBA.trans (connectedComponentIn_subset V₀ᶜ p))
        exact finish F hF2 (hFmesh ε (TautCoverChain.rev_hasMesh hEmesh)) hpF
          ((by rwa [E.tipLast_rev] : E.rev.tipLast.Nonempty).mono hFtip)

/-- Prepend a tiny open neighborhood `U_p` of `p` to a chain `E'` whose link `0` contains `p`
and whose link `1` closure avoids `p`. -/
private theorem TautCoverChain.prepend_singleton_cap {X : Type*} [MetricSpace X]
    [ConnectedSpace X] [Nontrivial X] (E' : TautCoverChain X) (hE' : 2 ≤ E'.length)
    {p : X} (hp0 : p ∈ E'.link ⟨0, by omega⟩)
    {U_p : Set X} (hUpo : IsOpen U_p) (hpUp : p ∈ U_p)
    (hclUp0 : closure U_p ⊆ E'.link ⟨0, by omega⟩)
    (hclUp1 : Disjoint (closure U_p) (closure (E'.link ⟨1, by omega⟩))) :
    ∃ (E'' : TautCoverChain X) (hE''len : E''.length = E'.length + 1),
      (∀ ε, E'.HasMesh ε → E''.HasMesh ε) ∧
      E''.link ⟨0, by omega⟩ = U_p ∧
      E''.link ⟨E''.length - 1, by omega⟩ = E'.link ⟨E'.length - 1, by omega⟩ ∧
      E''.tipZero = {p} ∧
      E''.tipLast = E'.tipLast := by
  have hp_not1 : p ∉ E'.link ⟨1, by omega⟩ := fun h ↦
    Set.disjoint_left.mp hclUp1 (subset_closure hpUp) (subset_closure h)
  let L'' := E'.length + 1
  let linkFn : Fin L'' → Set X := fun i ↦
    if i.val = 0 then U_p
    else if i.val = 1 then E'.link ⟨0, by omega⟩ \ {p}
    else E'.link ⟨i.val - 1, by have := i.isLt; omega⟩
  have hlink0 : ∀ i : Fin L'', i.val = 0 → linkFn i = U_p := fun i hi ↦ by
    dsimp [linkFn]; simp [hi]
  have hlink1 : ∀ i : Fin L'', i.val = 1 → linkFn i = E'.link ⟨0, by omega⟩ \ {p} := fun i hi ↦ by
    dsimp [linkFn]; simp [hi]
  have hlink2 : ∀ i : Fin L'', 2 ≤ i.val →
      linkFn i = E'.link ⟨i.val - 1, by have := i.isLt; omega⟩ := fun i hi ↦ by
    dsimp [linkFn]; simp [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
  have hsub_old : ∀ (i : Fin L''), 1 ≤ i.val →
      linkFn i ⊆ E'.link ⟨i.val - 1, by have := i.isLt; omega⟩ := fun i hi ↦ by
    by_cases h1 : i.val = 1
    · rw [hlink1 i h1]
      have : (⟨0, by omega⟩ : Fin E'.length) = ⟨i.val - 1, by have := i.isLt; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [← this]; exact sdiff_subset
    · rw [hlink2 i (by omega)]
  have hcl_Up_sub : closure U_p ⊆ closure (E'.link ⟨0, by omega⟩) :=
    hclUp0.trans subset_closure
  have htaut'' : ∀ a b : Fin L'', (closure (linkFn a) ∩ closure (linkFn b)).Nonempty →
      a.val ≤ b.val + 1 ∧ b.val ≤ a.val + 1 := by
    intro a b ⟨x, hxa, hxb⟩
    by_cases ha0 : a.val = 0
    · by_cases hb0 : b.val = 0
      · omega
      · have hxa' : x ∈ closure U_p := by rwa [hlink0 a ha0] at hxa
        have hxb' : x ∈ closure (E'.link ⟨b.val - 1, by have := b.isLt; omega⟩) :=
          closure_mono (hsub_old b (by omega)) hxb
        by_cases hb1 : b.val = 1
        · omega
        · by_cases hb2 : b.val = 2
          · exfalso
            have hbe : (⟨b.val - 1, by have := b.isLt; omega⟩ : Fin E'.length) = ⟨1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            exact Set.disjoint_left.mp hclUp1 hxa' (hbe ▸ hxb')
          · have h0b := E'.taut ⟨0, by omega⟩ ⟨b.val - 1, by have := b.isLt; omega⟩
              ⟨x, hcl_Up_sub hxa', hxb'⟩
            dsimp only at h0b; omega
    · by_cases hb0 : b.val = 0
      · have hxb' : x ∈ closure U_p := by rwa [hlink0 b hb0] at hxb
        have hxa' : x ∈ closure (E'.link ⟨a.val - 1, by have := a.isLt; omega⟩) :=
          closure_mono (hsub_old a (by omega)) hxa
        by_cases ha1 : a.val = 1
        · omega
        · by_cases ha2 : a.val = 2
          · exfalso
            have hae : (⟨a.val - 1, by have := a.isLt; omega⟩ : Fin E'.length) = ⟨1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            exact Set.disjoint_left.mp hclUp1 hxb' (hae ▸ hxa')
          · have h0a := E'.taut ⟨0, by omega⟩ ⟨a.val - 1, by have := a.isLt; omega⟩
              ⟨x, hcl_Up_sub hxb', hxa'⟩
            dsimp only at h0a; omega
      · have := E'.taut ⟨a.val - 1, by have := a.isLt; omega⟩
          ⟨b.val - 1, by have := b.isLt; omega⟩
          ⟨x, closure_mono (hsub_old a (by omega)) hxa, closure_mono (hsub_old b (by omega)) hxb⟩
        dsimp only at this; omega
  let E'' : TautCoverChain X :=
    { length := L''
      length_pos := by omega
      link := linkFn
      isOpen_link := fun i ↦ by
        dsimp [linkFn]; split_ifs
        · exact hUpo
        · exact (E'.isOpen_link _).sdiff isClosed_singleton
        · exact E'.isOpen_link _
      inter_nonempty := fun a b ↦ by
        constructor
        · rintro ⟨x, hxa, hxb⟩
          exact htaut'' a b ⟨x, subset_closure hxa, subset_closure hxb⟩
        · rintro ⟨hab, hba⟩
          by_cases ha0 : a.val = 0
          · by_cases hb0 : b.val = 0
            · exact ⟨p, by rw [hlink0 a ha0]; exact hpUp, by rw [hlink0 b hb0]; exact hpUp⟩
            · have hb1 : b.val = 1 := by omega
              obtain ⟨x, hxUp, hxp⟩ := exists_mem_diff_singleton hUpo ⟨p, hpUp⟩ p
              exact ⟨x, by rw [hlink0 a ha0]; exact hxUp,
                by rw [hlink1 b hb1]; exact ⟨hclUp0 (subset_closure hxUp), hxp⟩⟩
          · by_cases hb0 : b.val = 0
            · have ha1 : a.val = 1 := by omega
              obtain ⟨x, hxUp, hxp⟩ := exists_mem_diff_singleton hUpo ⟨p, hpUp⟩ p
              exact ⟨x, by rw [hlink1 a ha1]; exact ⟨hclUp0 (subset_closure hxUp), hxp⟩,
                by rw [hlink0 b hb0]; exact hxUp⟩
            · obtain ⟨x, hxa, hxb⟩ := (E'.inter_nonempty ⟨a.val - 1, by have := a.isLt; omega⟩
                ⟨b.val - 1, by have := b.isLt; omega⟩).mpr
                ⟨by dsimp only; omega, by dsimp only; omega⟩
              have hne : (E'.link ⟨a.val - 1, by have := a.isLt; omega⟩ ∩
                  E'.link ⟨b.val - 1, by have := b.isLt; omega⟩).Nonempty := ⟨x, hxa, hxb⟩
              obtain ⟨y, ⟨hya, hyb⟩, hyp⟩ := exists_mem_diff_singleton
                ((E'.isOpen_link _).inter (E'.isOpen_link _)) hne p
              refine ⟨y, ?_, ?_⟩
              · by_cases ha1 : a.val = 1
                · rw [hlink1 a ha1]
                  have heq :
                      (⟨a.val - 1, by have := a.isLt; omega⟩ : Fin E'.length) = ⟨0, by omega⟩ :=
                    Fin.ext (by dsimp only; omega)
                  exact ⟨heq ▸ hya, hyp⟩
                · rw [hlink2 a (by omega)]; exact hya
              · by_cases hb1 : b.val = 1
                · rw [hlink1 b hb1]
                  have heq :
                      (⟨b.val - 1, by have := b.isLt; omega⟩ : Fin E'.length) = ⟨0, by omega⟩ :=
                    Fin.ext (by dsimp only; omega)
                  exact ⟨heq ▸ hyb, hyp⟩
                · rw [hlink2 b (by omega)]; exact hyb
      cover := fun x _ ↦ by
        by_cases hxp : x = p
        · refine mem_iUnion.mpr ⟨⟨0, by dsimp [L'']; omega⟩, ?_⟩
          rw [hxp]; change p ∈ linkFn ⟨0, by omega⟩
          rw [hlink0 _ rfl]; exact hpUp
        · obtain ⟨i, hi⟩ := E'.exists_mem x
          refine mem_iUnion.mpr ⟨⟨i.val + 1, by have := i.isLt; dsimp [L'']; omega⟩, ?_⟩
          change x ∈ linkFn ⟨i.val + 1, by have := i.isLt; omega⟩
          by_cases h1 : i.val + 1 = 1
          · rw [hlink1 _ h1]
            exact ⟨(Fin.ext (by dsimp only; omega) : i = ⟨0, by omega⟩) ▸ hi, hxp⟩
          · rw [hlink2 _ (by dsimp only; omega)]
            have heq : (⟨i.val + 1 - 1, by have := i.isLt; omega⟩ : Fin E'.length) = i :=
              Fin.ext (by dsimp only; omega)
            exact heq ▸ hi
      taut := htaut'' }
  refine ⟨E'', rfl, ?_, hlink0 ⟨0, by omega⟩ rfl, ?_, ?_, ?_⟩
  · intro ε hε i x hx y hy
    have hiLt : i.val < L'' := i.isLt
    change x ∈ linkFn i at hx
    change y ∈ linkFn i at hy
    by_cases hi0 : i.val = 0
    · rw [hlink0 i hi0] at hx hy
      exact hε ⟨0, by omega⟩ x (hclUp0 (subset_closure hx)) y (hclUp0 (subset_closure hy))
    · exact hε ⟨i.val - 1, by omega⟩ x (hsub_old i (by omega) hx) y (hsub_old i (by omega) hy)
  · exact hlink2 ⟨L'' - 1, by omega⟩ (by dsimp [L'']; omega)
  · ext x
    simp only [TautCoverChain.tipZero, mem_compl_iff, mem_iUnion, not_exists, mem_singleton_iff]
    constructor
    · intro h
      by_contra hxp
      obtain ⟨i, hi⟩ := E'.exists_mem x
      apply h ⟨i.val + 1, by have := i.isLt; dsimp [E'', L'']; omega⟩ (by dsimp only; omega)
      change x ∈ linkFn ⟨i.val + 1, by have := i.isLt; omega⟩
      by_cases h1 : i.val + 1 = 1
      · rw [hlink1 _ h1]; exact ⟨(Fin.ext (by dsimp only; omega) : i = ⟨0, by omega⟩) ▸ hi, hxp⟩
      · rw [hlink2 _ (by dsimp only; omega)]
        exact (Fin.ext (by dsimp only; omega) :
          (⟨i.val + 1 - 1, by have := i.isLt; omega⟩ : Fin E'.length) = i) ▸ hi
    · intro hxp i hi1 hpi
      rw [hxp] at hpi
      have hiLt : i.val < L'' := i.isLt
      change p ∈ linkFn i at hpi
      by_cases h1 : i.val = 1
      · rw [hlink1 i h1] at hpi; exact hpi.2 rfl
      · rw [hlink2 i (by omega)] at hpi
        have h0i := (E'.inter_nonempty ⟨0, by omega⟩ ⟨i.val - 1, by omega⟩).mp ⟨p, hp0, hpi⟩
        have heq : (⟨i.val - 1, by omega⟩ : Fin E'.length) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp only at h0i ⊢; omega)
        exact hp_not1 (heq ▸ hpi)
  · ext x
    simp only [TautCoverChain.tipLast, mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · intro h i hi hxi
      by_cases hxp : x = p
      · exact h ⟨0, by dsimp [E'', L'']; omega⟩ (by dsimp [E'', L'']; omega)
          (by rw [hxp]; change p ∈ linkFn ⟨0, by omega⟩; rw [hlink0 _ rfl]; exact hpUp)
      · apply h ⟨i.val + 1, by have := i.isLt; dsimp [E'', L'']; omega⟩ (by dsimp [E'', L'']; omega)
        change x ∈ linkFn ⟨i.val + 1, by have := i.isLt; omega⟩
        by_cases h1 : i.val + 1 = 1
        · rw [hlink1 _ h1]; exact ⟨(Fin.ext (by dsimp only; omega) : i = ⟨0, by omega⟩) ▸ hxi, hxp⟩
        · rw [hlink2 _ (by dsimp only; omega)]
          exact (Fin.ext (by dsimp only; omega) :
            (⟨i.val + 1 - 1, by have := i.isLt; omega⟩ : Fin E'.length) = i) ▸ hxi
    · intro h i hi hxi
      have hiLt : i.val < L'' := i.isLt
      have hi_lt : i.val < E'.length := by dsimp [E'', L''] at hi; omega
      change x ∈ linkFn i at hxi
      by_cases hi0 : i.val = 0
      · rw [hlink0 i hi0] at hxi
        exact h ⟨0, by omega⟩ (by dsimp only; omega) (hclUp0 (subset_closure hxi))
      · exact h ⟨i.val - 1, by omega⟩ (by dsimp only; omega) (hsub_old i (by omega) hxi)

/-- Bing's 2-endpoint theorem on `PseudoArcConstruction.Space`: any two points in distinct
composants are simultaneous exclusive opposite endpoints of arbitrarily fine taut covering
chains. -/
private theorem exists_tautCoverChain_endpoints {p q : PseudoArcConstruction.Space}
    (hpq : q ∉ composant p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : TautCoverChain PseudoArcConstruction.Space,
      2 ≤ C.length ∧ C.HasMesh ε ∧
      (∀ s : Fin C.length, p ∈ C.link s → s.val = 0) ∧
      (∀ s : Fin C.length, q ∈ C.link s → s.val = C.length - 1) := by
  have hpq_ne : p ≠ q := fun h ↦ hpq (h ▸ mem_composant_self p)
  let δ := min (ε / 2) (dist p q / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (div_pos (dist_pos.mpr hpq_ne) (by norm_num))
  obtain ⟨E, hE2, hEmesh, hEp0, hEtip⟩ := exists_tautCoverChain_start_at p hδ
  have hp_in_0 : p ∈ E.link ⟨0, by omega⟩ := by
    obtain ⟨s, hs⟩ := E.exists_mem p
    exact (Fin.ext (hEp0 s hs) : s = ⟨0, by omega⟩) ▸ hs
  have hq_not_0 : q ∉ E.link ⟨0, by omega⟩ := fun hq0 ↦ by
    have hlt := hEmesh ⟨0, by omega⟩ p hp_in_0 q hq0
    have hle : δ ≤ dist p q / 4 := min_le_right _ _
    linarith [dist_pos.mpr hpq_ne]
  have hq_not_1 : q ∉ E.link ⟨1, by omega⟩ := fun hq1 ↦ by
    obtain ⟨z, hz0, hz1⟩ := (E.inter_nonempty ⟨0, by omega⟩ ⟨1, by omega⟩).mpr
      ⟨by dsimp only; omega, by dsimp only; omega⟩
    have h1 := hEmesh ⟨0, by omega⟩ p hp_in_0 z hz0
    have h2 := hEmesh ⟨1, by omega⟩ z hz1 q hq1
    have hle : δ ≤ dist p q / 4 := min_le_right _ _
    linarith [dist_triangle p z q, dist_pos.mpr hpq_ne]
  have hE3 : 3 ≤ E.length := by
    obtain ⟨s, hs⟩ := E.exists_mem q
    have h0 : s.val ≠ 0 := fun h ↦ hq_not_0 ((Fin.ext h : s = ⟨0, by omega⟩) ▸ hs)
    have h1 : s.val ≠ 1 := fun h ↦ hq_not_1 ((Fin.ext h : s = ⟨1, by omega⟩) ▸ hs)
    have := s.isLt; omega
  let ψ : Fin E.length → Fin (E.length - 1) := fun i ↦
    if i.val = 0 then ⟨0, by omega⟩ else ⟨i.val - 1, by have := i.isLt; omega⟩
  have hψ_walk : IsWalk ψ := fun i hi ↦ by dsimp [ψ]; split_ifs <;> dsimp only <;> omega
  have hψ_surj : Function.Surjective ψ := fun j ↦
    ⟨⟨j.val + 1, by have := j.isLt; omega⟩, by dsimp [ψ]⟩
  let E' := E.consolidate (by omega : 0 < E.length - 1) ψ hψ_walk hψ_surj
  have hE'len : E'.length = E.length - 1 := rfl
  have hE'0 : E'.link ⟨0, by omega⟩ = E.link ⟨0, by omega⟩ ∪ E.link ⟨1, by omega⟩ := by
    ext x
    simp only [E', TautCoverChain.consolidate, mem_iUnion, mem_union, exists_prop]
    constructor
    · rintro ⟨t, ht, hxt⟩
      dsimp [ψ] at ht
      by_cases h0 : t.val = 0
      · exact Or.inl ((Fin.ext h0 : t = ⟨0, by omega⟩) ▸ hxt)
      · simp only [h0, ↓reduceIte] at ht
        have h1 : t.val = 1 := by have := congrArg Fin.val ht; dsimp only at this; omega
        exact Or.inr ((Fin.ext h1 : t = ⟨1, by omega⟩) ▸ hxt)
    · rintro (h0 | h1)
      · exact ⟨⟨0, by omega⟩, by simp [ψ], h0⟩
      · exact ⟨⟨1, by omega⟩, by simp [ψ], h1⟩
  have hE'pos : ∀ (j : Fin E'.length), 1 ≤ j.val →
      E'.link j = E.link ⟨j.val + 1, by have := j.isLt; omega⟩ := by
    intro j hj
    ext x
    simp only [E', TautCoverChain.consolidate, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨t, ht, hxt⟩
      dsimp [ψ] at ht
      split_ifs at ht with h0
      · have := congrArg Fin.val ht; dsimp only at this; omega
      · have : t = ⟨j.val + 1, by have := j.isLt; omega⟩ :=
          Fin.ext (by have := congrArg Fin.val ht; dsimp only at this ⊢; omega)
        exact this ▸ hxt
    · intro hx
      refine ⟨⟨j.val + 1, by have := j.isLt; omega⟩, ?_, hx⟩
      dsimp [ψ]; exact Fin.ext rfl
  have hE'mesh : E'.HasMesh ε := fun j x hx y hy ↦ by
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq, hE'0] at hx hy
      obtain ⟨z, hz0, hz1⟩ := (E.inter_nonempty ⟨0, by omega⟩ ⟨1, by omega⟩).mpr
        ⟨by dsimp only; omega, by dsimp only; omega⟩
      have hδe : δ ≤ ε / 2 := min_le_left _ _
      rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
      · exact (hEmesh ⟨0, by omega⟩ x hx0 y hy0).trans_le (by linarith)
      · linarith [dist_triangle x z y, hEmesh ⟨0, by omega⟩ x hx0 z hz0,
          hEmesh ⟨1, by omega⟩ z hz1 y hy1]
      · linarith [dist_triangle x z y, hEmesh ⟨1, by omega⟩ x hx1 z hz1,
          hEmesh ⟨0, by omega⟩ z hz0 y hy0]
      · exact (hEmesh ⟨1, by omega⟩ x hx1 y hy1).trans_le (by linarith)
    · rw [hE'pos j (by omega)] at hx hy
      have hδe : δ ≤ ε / 2 := min_le_left _ _
      exact (hEmesh _ x hx y hy).trans_le (by linarith)
  have hp_E'0 : p ∈ E'.link ⟨0, by omega⟩ := hE'0 ▸ Or.inl hp_in_0
  have hp_not_cl1 : p ∉ closure (E'.link ⟨1, by omega⟩) := by
    rw [hE'pos ⟨1, by omega⟩ le_rfl]
    intro hp2
    have := E.taut ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨p, subset_closure hp_in_0, hp2⟩
    dsimp only at this; omega
  have hq_not_E'0 : q ∉ E'.link ⟨0, by omega⟩ := by
    rw [hE'0]
    rintro (h | h)
    · exact hq_not_0 h
    · exact hq_not_1 h
  have hE'tip : E'.tipLast.Nonempty := by
    obtain ⟨y, hy⟩ := hEtip
    refine ⟨y, ?_⟩
    rw [TautCoverChain.tipLast, mem_compl_iff]
    intro hmem
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hmem
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq, hE'0] at hyj
      rcases hyj with h0 | h1
      · exact hy (mem_iUnion₂.mpr ⟨⟨0, by omega⟩, by dsimp only; omega, h0⟩)
      · exact hy (mem_iUnion₂.mpr ⟨⟨1, by omega⟩, by dsimp only; omega, h1⟩)
    · rw [hE'pos j (by omega)] at hyj
      exact hy (mem_iUnion₂.mpr ⟨⟨j.val + 1, by have := j.isLt; omega⟩, by dsimp only; omega, hyj⟩)
  by_cases hqM : q ∈ E'.link ⟨E'.length - 1, by omega⟩
  · have hE'rev_len : E'.rev.length = E'.length := rfl
    have hq_rev0 : q ∈ E'.rev.link ⟨0, by omega⟩ := by simpa [TautCoverChain.rev] using hqM
    obtain ⟨R, hRlen, hRsub, _, hRq⟩ := E'.rev.make_exclusive_zero (by omega) hq_rev0
    have hRrev_len : R.rev.length = R.length := rfl
    refine ⟨R.rev, by omega, TautCoverChain.rev_hasMesh (fun i x hx y hy ↦
      TautCoverChain.rev_hasMesh hE'mesh ⟨i.val, by have := i.isLt; omega⟩ x
        (hRsub i hx) y (hRsub i hy)), ?_, ?_⟩
    · intro s hs
      have hsLt : s.val < E'.length := by have := s.isLt; omega
      have hs_old : p ∈ E'.link ⟨s.val, hsLt⟩ := by
        have h1 : p ∈ R.link ⟨R.length - 1 - s.val, by omega⟩ := hs
        have h2 := hRsub ⟨R.length - 1 - s.val, by omega⟩ h1
        have hidx : E'.length - 1 - (R.length - 1 - s.val) = s.val := by omega
        simpa [TautCoverChain.rev, hidx] using h2
      by_contra hs0
      have h0s := (E'.inter_nonempty ⟨0, by omega⟩ ⟨s.val, hsLt⟩).mp ⟨p, hp_E'0, hs_old⟩
      have hs1 : s.val = 1 := by dsimp only at h0s; omega
      exact hp_not_cl1 (subset_closure ((Fin.ext (by dsimp only; omega) :
        (⟨s.val, hsLt⟩ : Fin E'.length) = ⟨1, by omega⟩) ▸ hs_old))
    · intro s hs
      have hsLt : s.val < R.length := by have := s.isLt; omega
      have h1 := hRq ⟨R.length - 1 - s.val, by omega⟩ hs
      dsimp only at h1; omega
  · have hE'3 : 3 ≤ E'.length := by
      obtain ⟨s, hs⟩ := E'.exists_mem q
      have h0 : s.val ≠ 0 := fun h ↦ hq_not_E'0 ((Fin.ext h : s = ⟨0, by omega⟩) ▸ hs)
      have hl : s.val ≠ E'.length - 1 :=
        fun h ↦ hqM ((Fin.ext h : s = ⟨E'.length - 1, by omega⟩) ▸ hs)
      have := s.isLt; omega
    obtain ⟨V_M, hVMo, hWMVM, hclVM⟩ := exists_open_closure_subset E'.isClosed_tipLast
      ((E'.isOpen_link ⟨E'.length - 1, by omega⟩).sdiff isClosed_singleton)
      (fun x hx ↦ ⟨E'.tipLast_subset_link_last hx, fun hxq ↦ by
        have hxl := E'.tipLast_subset_link_last hx
        rw [mem_singleton_iff.mp hxq] at hxl; exact hqM hxl⟩)
    have hqVMc : q ∈ V_Mᶜ := fun h ↦ (hclVM (subset_closure h)).2 rfl
    let A := connectedComponentIn V_Mᶜ q
    have hAc : IsCompact A :=
      (isClosed_connectedComponentIn_of_isClosed hVMo.isClosed_compl q).isCompact
    have hAp : p ∉ A := fun hpA ↦ hpq ⟨A, hAc, isPreconnected_connectedComponentIn, fun he ↦ by
      obtain ⟨y, hy⟩ := hE'tip
      have hyA : y ∈ A := he ▸ mem_univ y
      exact connectedComponentIn_subset V_Mᶜ q hyA (hWMVM hy), hpA,
      mem_connectedComponentIn hqVMc⟩
    have hUopen : IsOpen (E'.link ⟨0, by omega⟩ \ (A ∪ closure (E'.link ⟨1, by omega⟩))) :=
      (E'.isOpen_link _).sdiff (hAc.isClosed.union isClosed_closure)
    obtain ⟨U_p, hUpo, hpUp_sub, hclUp⟩ := exists_open_closure_subset isClosed_singleton hUopen
      (singleton_subset_iff.mpr ⟨hp_E'0, fun h ↦ h.elim hAp hp_not_cl1⟩)
    have hpUp : p ∈ U_p := hpUp_sub rfl
    have hclUp0 : closure U_p ⊆ E'.link ⟨0, by omega⟩ := hclUp.trans sdiff_subset
    have hclUp1 : Disjoint (closure U_p) (closure (E'.link ⟨1, by omega⟩)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ (hclUp hx1).2 (Or.inr hx2)
    have hA_disj_Up : A ⊆ U_pᶜ := fun x hxA hxUp ↦ (hclUp (subset_closure hxUp)).2 (Or.inl hxA)
    obtain ⟨E'', hE''len, hE''mesh, _, hE''last, hE''tip0, hE''tipL⟩ :=
      E'.prepend_singleton_cap (by omega) hp_E'0 hUpo hpUp hclUp0 hclUp1
    have hE''rev_len : E''.rev.length = E''.length := rfl
    have hclVM_rev : closure V_M ⊆ E''.rev.link ⟨0, by omega⟩ := by
      have : E''.rev.link ⟨0, by omega⟩ = E'.link ⟨E'.length - 1, by omega⟩ := by
        simpa [TautCoverChain.rev] using hE''last
      rw [this]; exact hclVM.trans sdiff_subset
    obtain ⟨F, hF2, hFmesh, hqF, hFexcl, _⟩ := unfold_from_disjoint_tip
      PseudoArcConstruction.hasNestedSubcontinua E''.rev (by omega)
      (by rw [E''.tipZero_rev, hE''tipL]; exact hE'tip)
      (by rw [E''.tipLast_rev, hE''tip0]; exact singleton_nonempty p)
      hVMo (by rw [E''.tipZero_rev, hE''tipL]; exact hWMVM) hclVM_rev
      (by rw [E''.tipLast_rev, hE''tip0]; exact singleton_subset_iff.mpr hpUp) hqVMc hA_disj_Up
    obtain ⟨G, hGlen, hGsub, _, hGq⟩ := F.make_exclusive_zero hF2 hqF
    have hGrev_len : G.rev.length = G.length := rfl
    refine ⟨G.rev, by omega, TautCoverChain.rev_hasMesh (fun i x hx y hy ↦
      hFmesh ε (TautCoverChain.rev_hasMesh (hE''mesh ε hE'mesh))
        ⟨i.val, by have := i.isLt; omega⟩ x (hGsub i hx) y (hGsub i hy)), ?_, ?_⟩
    · intro s hs
      have hsLt : s.val < G.length := by have := s.isLt; omega
      have h1 : p ∈ F.link ⟨G.length - 1 - s.val, by omega⟩ :=
        hGsub ⟨G.length - 1 - s.val, by omega⟩ hs
      have hp_tip : p ∈ E''.rev.tipLast := by rw [E''.tipLast_rev, hE''tip0]; rfl
      have h2 := hFexcl p hp_tip ⟨G.length - 1 - s.val, by omega⟩ h1
      dsimp only at h2; omega
    · intro s hs
      have hsLt : s.val < G.length := by have := s.isLt; omega
      have h1 := hGq ⟨G.length - 1 - s.val, by omega⟩ hs
      dsimp only at h1; omega

/-! ### 6. Cantor back-and-forth and homogeneity of the pseudo-arc -/

/-- If a set `U` has pairwise distance `< μ`, then every point of `closure U` is within `≤ μ` of
every point of `U`. -/
private theorem dist_le_of_mem_closure_hasMesh {X : Type*} [MetricSpace X] {U : Set X} {μ : ℝ}
    (hU : ∀ a ∈ U, ∀ b ∈ U, dist a b < μ) {y z : X} (hy : y ∈ closure U) (hz : z ∈ U) :
    dist y z ≤ μ := by
  by_contra hlt
  push Not at hlt
  have hδ : 0 < dist y z - μ := sub_pos.mpr hlt
  obtain ⟨w, hwU, hwy⟩ := Metric.mem_closure_iff.mp hy (dist y z - μ) hδ
  have hwz := hU w hwU z hz
  linarith [dist_triangle y w z]

/-- Continuous limit map induced by a matching system of refining taut covering chains. -/
private theorem exists_chainSystem_map {X : Type*} [MetricSpace X] [CompactSpace X]
    (C D : ℕ → TautCoverChain X)
    (hlen : ∀ m, (C m).length = (D m).length)
    (hDmesh : ∀ m, (D m).HasMesh (1 / (m + 1 : ℝ)))
    (r : ∀ m, Fin (C (m + 1)).length → Fin (C m).length)
    (hCref : ∀ m (j : Fin (C (m + 1)).length),
      closure ((C (m + 1)).link j) ⊆ (C m).link (r m j))
    (hDref : ∀ m (j : Fin (C (m + 1)).length),
      closure ((D (m + 1)).link (finCongr (hlen (m + 1)) j)) ⊆
        (D m).link (finCongr (hlen m) (r m j))) :
    ∃ f : X → X, Continuous f ∧
      (∀ m x, f x ∈ ⋃ (i : Fin (C m).length), ⋃ (_ : x ∈ (C m).link i),
        closure ((D m).link (finCongr (hlen m) i))) ∧
      (∀ x y, (∀ m, y ∈ ⋃ (i : Fin (C m).length), ⋃ (_ : x ∈ (C m).link i),
        closure ((D m).link (finCongr (hlen m) i))) → y = f x) := by
  let K : ℕ → X → Set X := fun m x ↦
    ⋃ (i : Fin (C m).length), ⋃ (_ : x ∈ (C m).link i),
      closure ((D m).link (finCongr (hlen m) i))
  have hK_closed : ∀ m x, IsClosed (K m x) := fun m x ↦
    isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
  have hK_nonempty : ∀ m x, (K m x).Nonempty := fun m x ↦ by
    obtain ⟨i, hi⟩ := (C m).exists_mem x
    obtain ⟨y, hy⟩ := (D m).nonempty_link (finCongr (hlen m) i)
    exact ⟨y, mem_iUnion₂.mpr ⟨i, hi, subset_closure hy⟩⟩
  have hK_anti : ∀ x, Antitone (fun m ↦ K m x) := fun x ↦ antitone_nat_of_succ_le fun m y hy ↦ by
    obtain ⟨j, hxj, hyj⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨r m j, hCref m j (subset_closure hxj),
      subset_closure (hDref m j hyj)⟩
  have hK_diam : ∀ m x y₁ y₂, y₁ ∈ K m x → y₂ ∈ K m x → dist y₁ y₂ ≤ 2 / (m + 1 : ℝ) := by
    intro m x y₁ y₂ hy₁ hy₂
    obtain ⟨i₁, hxi₁, hyi₁⟩ := mem_iUnion₂.mp hy₁
    obtain ⟨i₂, hxi₂, hyi₂⟩ := mem_iUnion₂.mp hy₂
    have hadj := ((C m).inter_nonempty i₁ i₂).mp ⟨x, hxi₁, hxi₂⟩
    obtain ⟨z, hz₁, hz₂⟩ := ((D m).inter_nonempty (finCongr (hlen m) i₁)
      (finCongr (hlen m) i₂)).mpr hadj
    have h1 := dist_le_of_mem_closure_hasMesh (hDmesh m _) hyi₁ hz₁
    have h2 := dist_le_of_mem_closure_hasMesh (hDmesh m _) hyi₂ hz₂
    rw [dist_comm] at h2
    have h2m : (1 : ℝ) / (m + 1 : ℝ) + 1 / (m + 1 : ℝ) = 2 / (m + 1 : ℝ) := by ring
    linarith [dist_triangle y₁ z y₂]
  have hex : ∀ x : X, ∃ y : X, ∀ m : ℕ, y ∈ K m x := fun x ↦ by
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun m ↦ K m x) (fun m ↦ hK_anti x (Nat.le_succ m)) (fun m ↦ hK_nonempty m x)
      (hK_closed 0 x).isCompact (fun m ↦ hK_closed m x)
    exact ⟨y, mem_iInter.mp hy⟩
  choose f hf using hex
  have huniq : ∀ x y, (∀ m, y ∈ K m x) → y = f x := by
    intro x y hy
    apply eq_of_dist_eq_zero
    by_contra hne
    have hpos : 0 < dist y (f x) := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hpos)
    have hle := hK_diam m x y (f x) (hy m) (hf x m)
    have h2m : (2 : ℝ) / (m + 1 : ℝ) = 2 * (1 / (m + 1 : ℝ)) := by ring
    linarith
  have hcont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x₀ ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by linarith)
    obtain ⟨i, hxi⟩ := (C m).exists_mem x₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ((C m).isOpen_link i) x₀ hxi
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hxi' : x ∈ (C m).link i := hball hx
    obtain ⟨i₀, hxi₀, hfi₀⟩ := mem_iUnion₂.mp (hf x₀ m)
    obtain ⟨i₁, hxi₁, hfi₁⟩ := mem_iUnion₂.mp (hf x m)
    have hadj0 := ((C m).inter_nonempty i i₀).mp ⟨x₀, hxi, hxi₀⟩
    have hadj1 := ((C m).inter_nonempty i i₁).mp ⟨x, hxi', hxi₁⟩
    obtain ⟨z₀, hz₀i, hz₀0⟩ := ((D m).inter_nonempty (finCongr (hlen m) i)
      (finCongr (hlen m) i₀)).mpr hadj0
    obtain ⟨z₁, hz₁i, hz₁1⟩ := ((D m).inter_nonempty (finCongr (hlen m) i)
      (finCongr (hlen m) i₁)).mpr hadj1
    have hd0 := dist_le_of_mem_closure_hasMesh (hDmesh m _) hfi₀ hz₀0
    have hd1 := dist_le_of_mem_closure_hasMesh (hDmesh m _) hfi₁ hz₁1
    have hdz := hDmesh m (finCongr (hlen m) i) z₁ hz₁i z₀ hz₀i
    have htri1 := dist_triangle (f x) z₁ (f x₀)
    have htri2 := dist_triangle z₁ z₀ (f x₀)
    rw [dist_comm] at hd0
    linarith
  exact ⟨f, hcont, fun m x ↦ hf x m, huniq⟩

/-- A symmetric refining system of matching taut covering chains induces an autohomeomorphism
carrying the exclusive endpoints of `C` to those of `D`. -/
private theorem homeomorph_of_chain_system {X : Type*} [MetricSpace X] [CompactSpace X]
    (C D : ℕ → TautCoverChain X)
    (hlen : ∀ m, (C m).length = (D m).length)
    (hCmesh : ∀ m, (C m).HasMesh (1 / (m + 1 : ℝ)))
    (hDmesh : ∀ m, (D m).HasMesh (1 / (m + 1 : ℝ)))
    (r : ∀ m, Fin (C (m + 1)).length → Fin (C m).length)
    (hCref : ∀ m (j : Fin (C (m + 1)).length),
      closure ((C (m + 1)).link j) ⊆ (C m).link (r m j))
    (hDref : ∀ m (j : Fin (C (m + 1)).length),
      closure ((D (m + 1)).link (finCongr (hlen (m + 1)) j)) ⊆
        (D m).link (finCongr (hlen m) (r m j)))
    {p q p' q' : X}
    (hp : ∀ m (s : Fin (C m).length), p ∈ (C m).link s → s.val = 0)
    (hq : ∀ m (s : Fin (C m).length), q ∈ (C m).link s → s.val = (C m).length - 1)
    (hp' : ∀ m (s : Fin (D m).length), p' ∈ (D m).link s → s.val = 0)
    (hq' : ∀ m (s : Fin (D m).length), q' ∈ (D m).link s → s.val = (D m).length - 1) :
    ∃ h : X ≃ₜ X, h p = p' ∧ h q = q' := by
  obtain ⟨f, hf_cont, hf_mem, hf_uniq⟩ :=
    exists_chainSystem_map C D hlen hDmesh r hCref hDref
  let r' : ∀ m, Fin (D (m + 1)).length → Fin (D m).length :=
    fun m j ↦ finCongr (hlen m) (r m (finCongr (hlen (m + 1)).symm j))
  have hDref' : ∀ m (j : Fin (D (m + 1)).length),
      closure ((D (m + 1)).link j) ⊆ (D m).link (r' m j) := fun m j ↦ by
    have h := hDref m (finCongr (hlen (m + 1)).symm j)
    simpa [r'] using h
  have hCref' : ∀ m (j : Fin (D (m + 1)).length),
      closure ((C (m + 1)).link (finCongr (hlen (m + 1)).symm j)) ⊆
        (C m).link (finCongr (hlen m).symm (r' m j)) := fun m j ↦ by
    have h := hCref m (finCongr (hlen (m + 1)).symm j)
    simpa [r'] using h
  obtain ⟨g, hg_cont, hg_mem, hg_uniq⟩ :=
    exists_chainSystem_map D C (fun m ↦ (hlen m).symm) hCmesh r' hDref' hCref'
  have hgf : ∀ x, g (f x) = x := fun x ↦ by
    symm
    apply hg_uniq (f x) x
    intro m
    obtain ⟨j, hxj, hfj⟩ := mem_iUnion₂.mp (hf_mem (m + 1) x)
    refine mem_iUnion₂.mpr ⟨finCongr (hlen m) (r m j), hDref m j hfj, ?_⟩
    simpa using subset_closure (hCref m j (subset_closure hxj))
  have hfg : ∀ y, f (g y) = y := fun y ↦ by
    symm
    apply hf_uniq (g y) y
    intro m
    obtain ⟨j, hyj, hgj⟩ := mem_iUnion₂.mp (hg_mem (m + 1) y)
    refine mem_iUnion₂.mpr ⟨finCongr (hlen m).symm (r' m j), hCref' m j hgj, ?_⟩
    simpa using subset_closure (hDref' m j (subset_closure hyj))
  let h : X ≃ₜ X :=
    { toFun := f
      invFun := g
      left_inv := hgf
      right_inv := hfg
      continuous_toFun := hf_cont
      continuous_invFun := hg_cont }
  refine ⟨h, ?_, ?_⟩
  · symm
    apply hf_uniq p p'
    intro m
    obtain ⟨s, hs⟩ := (C m).exists_mem p
    obtain ⟨t, ht⟩ := (D m).exists_mem p'
    have hst : finCongr (hlen m) s = t := Fin.ext (by
      change s.val = t.val; rw [hp m s hs, hp' m t ht])
    exact mem_iUnion₂.mpr ⟨s, hs, hst ▸ subset_closure ht⟩
  · symm
    apply hf_uniq q q'
    intro m
    obtain ⟨s, hs⟩ := (C m).exists_mem q
    obtain ⟨t, ht⟩ := (D m).exists_mem q'
    have hst : finCongr (hlen m) s = t := Fin.ext (by
      change s.val = t.val; rw [hq m s hs, hq' m t ht, hlen m])
    exact mem_iUnion₂.mpr ⟨s, hs, hst ▸ subset_closure ht⟩

/-- Data carried at stage `m` of the back-and-forth construction between `(p, q)` and `(p', q')`. -/
private structure BackAndForthStage (p q p' q' : PseudoArcConstruction.Space) (m : ℕ) where
  C : TautCoverChain PseudoArcConstruction.Space
  D : TautCoverChain PseudoArcConstruction.Space
  len_ge : 2 ≤ C.length
  len_eq : C.length = D.length
  C_mesh : C.HasMesh (1 / (m + 1 : ℝ))
  D_mesh : D.HasMesh (1 / (m + 1 : ℝ))
  p_excl : ∀ s : Fin C.length, p ∈ C.link s → s.val = 0
  q_excl : ∀ s : Fin C.length, q ∈ C.link s → s.val = C.length - 1
  p'_excl : ∀ s : Fin D.length, p' ∈ D.link s → s.val = 0
  q'_excl : ∀ s : Fin D.length, q' ∈ D.link s → s.val = D.length - 1

/-- Base stage (`m = 0`) of the back-and-forth construction: equalize lengths of two mesh-`< 1`
endpoint chains by monotone subdivision. -/
private theorem exists_backAndForth_base {p q p' q' : PseudoArcConstruction.Space}
    (hpq : q ∉ composant p) (hp'q' : q' ∉ composant p') :
    Nonempty (BackAndForthStage p q p' q' 0) := by
  obtain ⟨C0, hC02, hC0m, hC0p, hC0q⟩ :=
    exists_tautCoverChain_endpoints hpq (by norm_num : (0 : ℝ) < 1)
  obtain ⟨D0, hD02, hD0m, hD0p, hD0q⟩ :=
    exists_tautCoverChain_endpoints hp'q' (by norm_num : (0 : ℝ) < 1)
  let M := max C0.length D0.length
  have hM2 : 2 ≤ M := le_trans hC02 (le_max_left _ _)
  let sC : Fin M → Fin C0.length := fun i ↦ ⟨min i.val (C0.length - 1), by omega⟩
  have hsC_mono : Monotone sC := fun a b hab ↦ by
    change min a.val (C0.length - 1) ≤ min b.val (C0.length - 1)
    have : a.val ≤ b.val := hab; omega
  have hsC_walk : IsWalk sC := fun i hi ↦ by dsimp [sC]; omega
  obtain ⟨C, hClen, hCp, hCq, hCsub⟩ := C0.exists_monotone_subdivision hC02 hC0p hC0q hM2 sC
    hsC_mono hsC_walk (by simp [sC]) (by dsimp [sC]; omega)
  let sD : Fin M → Fin D0.length := fun i ↦ ⟨min i.val (D0.length - 1), by omega⟩
  have hsD_mono : Monotone sD := fun a b hab ↦ by
    change min a.val (D0.length - 1) ≤ min b.val (D0.length - 1)
    have : a.val ≤ b.val := hab; omega
  have hsD_walk : IsWalk sD := fun i hi ↦ by dsimp [sD]; omega
  obtain ⟨D, hDlen, hDp, hDq, hDsub⟩ := D0.exists_monotone_subdivision hD02 hD0p hD0q hM2 sD
    hsD_mono hsD_walk (by simp [sD]) (by dsimp [sD]; omega)
  refine ⟨⟨C, D, by omega, by omega, ?_, ?_, hCp, hCq, hDp, hDq⟩⟩
  · intro i x hx y hy
    have h1 := hC0m _ x (hCsub i (subset_closure hx)) y (hCsub i (subset_closure hy))
    simpa using h1
  · intro i x hx y hy
    have h1 := hD0m _ x (hDsub i (subset_closure hx)) y (hDsub i (subset_closure hy))
    simpa using h1

/-- Inductive step (`m → m + 1`) of the back-and-forth construction: refine `C`, realize in `D`,
then refine `D'`, realize in `C'`. -/
private theorem exists_backAndForth_step {p q p' q' : PseudoArcConstruction.Space}
    (hpq : q ∉ composant p) (hp'q' : q' ∉ composant p') {m : ℕ}
    (S : BackAndForthStage p q p' q' m) :
    ∃ (S' : BackAndForthStage p q p' q' (m + 1))
      (r : Fin S'.C.length → Fin S.C.length),
      (∀ j : Fin S'.C.length, closure (S'.C.link j) ⊆ S.C.link (r j)) ∧
      (∀ j : Fin S'.C.length,
        closure (S'.D.link (finCongr S'.len_eq j)) ⊆
          S.D.link (finCongr S.len_eq (r j))) := by
  have hchain_pq : ∀ ε > 0, ∃ E : TautCoverChain PseudoArcConstruction.Space, E.HasMesh ε ∧
      (∀ s : Fin E.length, p ∈ E.link s → s.val = 0) ∧
      (∀ s : Fin E.length, q ∈ E.link s → s.val = E.length - 1) := fun ε hε ↦ by
    obtain ⟨E, _, h1, h2, h3⟩ := exists_tautCoverChain_endpoints hpq hε; exact ⟨E, h1, h2, h3⟩
  have hchain_p'q' : ∀ ε > 0, ∃ E : TautCoverChain PseudoArcConstruction.Space, E.HasMesh ε ∧
      (∀ s : Fin E.length, p' ∈ E.link s → s.val = 0) ∧
      (∀ s : Fin E.length, q' ∈ E.link s → s.val = E.length - 1) := fun ε hε ↦ by
    obtain ⟨E, _, h1, h2, h3⟩ := exists_tautCoverChain_endpoints hp'q' hε; exact ⟨E, h1, h2, h3⟩
  let μ : ℝ := 1 / ((m + 1 : ℕ) + 1 : ℝ)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  -- Half-step 1: refine S.C to C' of mesh < min μ δ_C, realize pattern in S.D to get D'.
  obtain ⟨δC, hδC, hrefC⟩ := S.C.exists_fine_refinement_walk
  obtain ⟨C', hC'2, hC'm, hC'p, hC'q⟩ :=
    exists_tautCoverChain_endpoints hpq (lt_min hμ hδC)
  have hC'm_μ : C'.HasMesh μ := fun i x hx y hy ↦ (hC'm i x hx y hy).trans_le (min_le_left _ _)
  have hC'm_δ : C'.HasMesh δC := fun i x hx y hy ↦ (hC'm i x hx y hy).trans_le (min_le_right _ _)
  obtain ⟨r₁, hr₁_walk, hr₁_sub, hr₁_uniq⟩ := hrefC C' hC'm_δ
  have hr₁_0 : (r₁ ⟨0, by omega⟩).val = 0 := by
    obtain ⟨s, hs⟩ := C'.exists_mem p
    have hs0 : s = ⟨0, by omega⟩ := Fin.ext (hC'p s hs)
    have h0 := hr₁_uniq p s ⟨0, by have := S.len_ge; omega⟩ hs
      (fun t ht ↦ Fin.ext (S.p_excl t ht))
    rw [← hs0, h0]
  have hr₁_last : (r₁ ⟨C'.length - 1, by omega⟩).val = S.C.length - 1 := by
    obtain ⟨s, hs⟩ := C'.exists_mem q
    have hsl : s = ⟨C'.length - 1, by omega⟩ := Fin.ext (hC'q s hs)
    have hl := hr₁_uniq q s ⟨S.C.length - 1, by have := S.len_ge; omega⟩ hs
      (fun t ht ↦ Fin.ext (S.q_excl t ht))
    rw [← hsl, hl]
  let r₁D : Fin C'.length → Fin S.D.length := fun j ↦ finCongr S.len_eq (r₁ j)
  obtain ⟨D', hD'len, hD'p', hD'q', hD'sub⟩ :=
    TautCoverChain.exists_pattern_realization PseudoArcConstruction.hasNestedSubcontinua hchain_p'q'
      (C'.length - S.D.length) S.D (by have := S.len_ge; have := S.len_eq; omega)
      S.p'_excl S.q'_excl hC'2 r₁D rfl hr₁_walk hr₁_0 (by
        change (r₁ ⟨C'.length - 1, by omega⟩).val = S.D.length - 1
        rw [hr₁_last, S.len_eq])
  -- Half-step 2: refine D' to D'' of mesh < min μ δ_D', realize pattern in C' to get C''.
  obtain ⟨δD', hδD', hrefD'⟩ := D'.exists_fine_refinement_walk
  obtain ⟨D'', hD''2, hD''m, hD''p', hD''q'⟩ :=
    exists_tautCoverChain_endpoints hp'q' (lt_min hμ hδD')
  have hD''m_μ : D''.HasMesh μ := fun i x hx y hy ↦ (hD''m i x hx y hy).trans_le (min_le_left _ _)
  have hD''m_δ : D''.HasMesh δD' := fun i x hx y hy ↦
    (hD''m i x hx y hy).trans_le (min_le_right _ _)
  obtain ⟨r₂, hr₂_walk, hr₂_sub, hr₂_uniq⟩ := hrefD' D'' hD''m_δ
  have hr₂_0 : (r₂ ⟨0, by omega⟩).val = 0 := by
    obtain ⟨s, hs⟩ := D''.exists_mem p'
    have hs0 : s = ⟨0, by omega⟩ := Fin.ext (hD''p' s hs)
    have h0 := hr₂_uniq p' s ⟨0, by omega⟩ hs (fun t ht ↦ Fin.ext (hD'p' t ht))
    rw [← hs0, h0]
  have hr₂_last : (r₂ ⟨D''.length - 1, by omega⟩).val = D'.length - 1 := by
    obtain ⟨s, hs⟩ := D''.exists_mem q'
    have hsl : s = ⟨D''.length - 1, by omega⟩ := Fin.ext (hD''q' s hs)
    have hl := hr₂_uniq q' s ⟨D'.length - 1, by omega⟩ hs (fun t ht ↦ Fin.ext (hD'q' t ht))
    rw [← hsl, hl]
  let r₂C : Fin D''.length → Fin C'.length := fun j ↦ finCongr hD'len (r₂ j)
  obtain ⟨C'', hC''len, hC''p, hC''q, hC''sub⟩ :=
    TautCoverChain.exists_pattern_realization PseudoArcConstruction.hasNestedSubcontinua hchain_pq
      (D''.length - C'.length) C' hC'2 hC'p hC'q hD''2 r₂C rfl hr₂_walk hr₂_0 (by
        change (r₂ ⟨D''.length - 1, by omega⟩).val = C'.length - 1
        rw [hr₂_last, hD'len])
  have hC''m_μ : C''.HasMesh μ := fun j x hx y hy ↦
    hC'm_μ _ x (hC''sub j (subset_closure hx)) y (hC''sub j (subset_closure hy))
  let S' : BackAndForthStage p q p' q' (m + 1) :=
    ⟨C'', D'', by omega, hC''len, hC''m_μ, hD''m_μ, hC''p, hC''q, hD''p', hD''q'⟩
  let r : Fin S'.C.length → Fin S.C.length := fun j ↦ r₁ (r₂C (finCongr hC''len j))
  refine ⟨S', r, ?_, ?_⟩
  · intro j
    have hjLt : j.val < C''.length := j.isLt
    have hsub := hC''sub j
    have heq : (⟨j.val, by omega⟩ : Fin D''.length) = finCongr hC''len j := rfl
    exact hsub.trans (subset_closure.trans (heq ▸ hr₁_sub (r₂C ⟨j.val, by omega⟩)))
  · intro j
    have h1 : closure (D''.link (finCongr hC''len j)) ⊆ D'.link (r₂ (finCongr hC''len j)) :=
      hr₂_sub (finCongr hC''len j)
    have hr2lt : (r₂ (finCongr hC''len j)).val < C'.length := by
      have := (r₂ (finCongr hC''len j)).isLt; omega
    have h2 : D'.link (r₂ (finCongr hC''len j)) ⊆
        S.D.link (r₁D ⟨(r₂ (finCongr hC''len j)).val, hr2lt⟩) :=
      subset_closure.trans (hD'sub (r₂ (finCongr hC''len j)))
    have hidx : r₁D ⟨(r₂ (finCongr hC''len j)).val, hr2lt⟩ = finCongr S.len_eq (r j) := by
      apply Fin.ext; rfl
    exact h1.trans (hidx ▸ h2)

/-- Any pair of points in distinct composants of the pseudo-arc can be sent to any other pair of
points in distinct composants by an autohomeomorphism. -/
theorem pseudoArc_homeomorph_of_not_mem_composant
    {p q p' q' : PseudoArcConstruction.Space}
    (hpq : q ∉ composant p) (hp'q' : q' ∉ composant p') :
    ∃ h : PseudoArcConstruction.Space ≃ₜ PseudoArcConstruction.Space,
      h p = p' ∧ h q = q' := by
  let S0 : BackAndForthStage p q p' q' 0 := Classical.choice (exists_backAndForth_base hpq hp'q')
  let step : ∀ m, BackAndForthStage p q p' q' m → BackAndForthStage p q p' q' (m + 1) :=
    fun _ S ↦ Classical.choose (exists_backAndForth_step hpq hp'q' S)
  let S : ∀ m, BackAndForthStage p q p' q' m := Nat.rec S0 step
  have hstep : ∀ m, ∃ r : Fin (S (m + 1)).C.length → Fin (S m).C.length,
      (∀ j, closure ((S (m + 1)).C.link j) ⊆ (S m).C.link (r j)) ∧
      (∀ j, closure ((S (m + 1)).D.link (finCongr (S (m + 1)).len_eq j)) ⊆
        (S m).D.link (finCongr (S m).len_eq (r j))) := fun m ↦
    Classical.choose_spec (exists_backAndForth_step hpq hp'q' (S m))
  choose r hCref hDref using hstep
  exact homeomorph_of_chain_system (fun m ↦ (S m).C) (fun m ↦ (S m).D)
    (fun m ↦ (S m).len_eq) (fun m ↦ (S m).C_mesh) (fun m ↦ (S m).D_mesh) r hCref hDref
    (fun m ↦ (S m).p_excl) (fun m ↦ (S m).q_excl) (fun m ↦ (S m).p'_excl) (fun m ↦ (S m).q'_excl)

/-- Bing's theorem (1948): the pseudo-arc is homogeneous. -/
theorem pseudoArc_homogeneous : HomogeneousSpace PseudoArcConstruction.Space := by
  refine ⟨fun x y ↦ ?_⟩
  have hne_x : composant x ≠ univ := pseudoArc_indecomposable.composant_ne_univ x
  have hne_y : composant y ≠ univ := pseudoArc_indecomposable.composant_ne_univ y
  obtain ⟨z, hz⟩ : ∃ z, z ∉ composant x := by
    by_contra hall; push Not at hall
    exact hne_x (eq_univ_of_forall hall)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ composant y := by
    by_contra hall; push Not at hall
    exact hne_y (eq_univ_of_forall hall)
  obtain ⟨h, hxy, _⟩ := pseudoArc_homeomorph_of_not_mem_composant hz hw
  exact ⟨h, hxy⟩

/-- Since the pseudo-arc is nontrivial and homogeneous, it is not rigid. -/
theorem pseudoArc_not_rigid : ¬RigidSpace PseudoArcConstruction.Space := by
  intro hrig
  obtain ⟨x, y, hxy⟩ := exists_pair_ne PseudoArcConstruction.Space
  obtain ⟨h, hmem⟩ := pseudoArc_homogeneous.out x y
  have hid := hrig.out h
  rw [hid] at hmem
  exact hxy hmem

end TopologyByExample.PolishSpaces
