/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.UrysohnsLemma
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore

/-!
# Compactness, punctiformity, dimension, CDH, and discrete groups for Polish spaces

This file proves six structural theorems for the Polish spaces study:

* `connected_t2_punctiform_not_nowhereLocallyCompact_subsingleton`: a connected Hausdorff
  punctiform space that is not nowhere locally compact has at most one point.
* `locallyCompact_t2_punctiform_totallyDisconnected`: every locally compact Hausdorff punctiform
  space is totally disconnected.
* `sigmaCompact_regular_t1_punctiform_zeroDimensional`: every σ-compact regular T₁ punctiform
  space is zero-dimensional (via the countable sum theorem for `dim = 0` in normal spaces).
* `sigmaCompact_regular_t1_hasCountableDispersionSet_dimAtMostOne`: every σ-compact regular T₁
  space with a countable dispersion set has covering dimension at most `1`.
* `sigmaCompact_secondCountable_t2_baire_cdh_locallyCompact`: every σ-compact second-countable
  Hausdorff Baire countable-dense-homogeneous space is locally compact.
* `discrete_countable_nonempty_admitsTopologicalGroupStructure`: every nonempty countable discrete
  space admits a topological group structure.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.PolishSpaces

universe u

variable {X : Type u} [TopologicalSpace X]

/-! ### Private helpers -/

/-- Every subspace of a punctiform space is punctiform. -/
private theorem punctiform_subtype [PunctiformSpace X] (S : Set X) : PunctiformSpace S := by
  refine ⟨fun K hKcmp hKconn a ha b hb ↦ ?_⟩
  have hsub : (Subtype.val '' K).Subsingleton :=
    PunctiformSpace.out _ (hKcmp.image continuous_subtype_val)
      (hKconn.image Subtype.val continuous_subtype_val.continuousOn)
  exact Subtype.ext (hsub ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)

/-- A closed subspace of a σ-compact space is σ-compact. -/
private theorem sigmaCompact_of_isClosed [SigmaCompactSpace X] {F : Set X} (hFc : IsClosed F) :
    SigmaCompactSpace F := by
  refine ⟨⟨fun n ↦ Subtype.val ⁻¹' (compactCovering X n), fun n ↦ ?_, ?_⟩⟩
  · have hcmp : IsCompact (F ∩ compactCovering X n) :=
      (isCompact_compactCovering X n).inter_left hFc
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have himg : Subtype.val '' (Subtype.val ⁻¹' compactCovering X n : Set F) =
        F ∩ compactCovering X n := by
      ext x
      simp only [mem_image, mem_preimage, mem_inter_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
      · rintro ⟨hxF, hxK⟩; exact ⟨⟨x, hxF⟩, hxK, rfl⟩
    rwa [himg]
  · ext x
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    have hx : x.val ∈ ⋃ n, compactCovering X n := (iUnion_compactCovering X) ▸ trivial
    exact mem_iUnion.1 hx

/-- An open subspace of a Baire space is a Baire space. -/
private theorem baireSpace_of_isOpen [BaireSpace X] {U : Set X} (hUo : IsOpen U) :
    BaireSpace U := by
  refine ⟨fun f hfo hfd ↦ ?_⟩
  let g : ℕ → Set X := fun n ↦ (Subtype.val '' f n) ∪ (closure U)ᶜ
  have hgo : ∀ n, IsOpen (g n) := fun n ↦
    (hUo.isOpenMap_subtype_val _ (hfo n)).union isClosed_closure.isOpen_compl
  have hgd : ∀ n, Dense (g n) := fun n ↦ by
    rw [dense_iff_inter_open]
    intro W hWo hWne
    by_cases hWU : (W ∩ U).Nonempty
    · obtain ⟨x, hxW, hxU⟩ := hWU
      obtain ⟨y, hyW, hyf⟩ := (hfd n).inter_open_nonempty (Subtype.val ⁻¹' W)
        (hWo.preimage continuous_subtype_val) ⟨⟨x, hxU⟩, hxW⟩
      exact ⟨y.val, hyW, Or.inl ⟨y, hyf, rfl⟩⟩
    · rw [not_nonempty_iff_eq_empty] at hWU
      obtain ⟨x, hxW⟩ := hWne
      have hxcl : x ∉ closure U := fun hx ↦ by
        obtain ⟨z, hzW, hzU⟩ := mem_closure_iff.1 hx W hWo hxW
        have : z ∈ W ∩ U := ⟨hzW, hzU⟩
        rw [hWU] at this
        exact this
      exact ⟨x, hxW, Or.inr hxcl⟩
  have hdense : Dense (⋂ n, g n) := dense_iInter_of_isOpen hgo hgd
  rw [dense_iff_inter_open]
  intro V hVo hVne
  obtain ⟨y₀, hy₀⟩ := hVne
  have hV'o : IsOpen (Subtype.val '' V) := hUo.isOpenMap_subtype_val _ hVo
  obtain ⟨x, ⟨y, hyV, rfl⟩, hxint⟩ := hdense.inter_open_nonempty (Subtype.val '' V) hV'o
    ⟨y₀.val, y₀, hy₀, rfl⟩
  refine ⟨y, hyV, mem_iInter.2 fun n ↦ ?_⟩
  rcases mem_iInter.1 hxint n with ⟨z, hzf, hzy⟩ | hnotcl
  · exact (Subtype.ext hzy) ▸ hzf
  · exact (hnotcl (subset_closure y.property)).elim

/-! ### Punctiformity and local compactness -/

/-- A connected Hausdorff punctiform space that is not nowhere locally compact has at most one
point. -/
theorem connected_t2_punctiform_not_nowhereLocallyCompact_subsingleton
    [PreconnectedSpace X] [T2Space X] [PunctiformSpace X]
    (hnlc : ¬NowhereLocallyCompactSpace X) : Subsingleton X := by
  by_contra hsub
  have _ : Nontrivial X := not_subsingleton_iff_nontrivial.1 hsub
  rw [nowhereLocallyCompactSpace_iff_no_compact_nhds] at hnlc
  push Not at hnlc
  obtain ⟨x, K, hKnhds, hKcmp⟩ := hnlc
  obtain ⟨y, hyx⟩ := exists_ne x
  let V : Set X := interior K \ {y}
  have hVo : IsOpen V := isOpen_interior.sdiff isClosed_singleton
  have hxV : x ∈ V := ⟨mem_interior_iff_mem_nhds.2 hKnhds, fun h ↦ hyx h.symm⟩
  have hVK : V ⊆ K := sdiff_subset.trans interior_subset
  have _ : CompactSpace K := isCompact_iff_compactSpace.1 hKcmp
  have _ : RegularSpace K := inferInstance
  let xK : K := ⟨x, hVK hxV⟩
  have hV'o : IsOpen (Subtype.val ⁻¹' V : Set K) := hVo.preimage continuous_subtype_val
  obtain ⟨F', hxF'nhds, hF'c, hF'V'⟩ :=
    exists_mem_nhds_isClosed_subset (hV'o.mem_nhds (show xK ∈ Subtype.val ⁻¹' V from hxV))
  let U' : Set K := interior F'
  have hU'o : IsOpen U' := isOpen_interior
  have hxU' : xK ∈ U' := mem_interior_iff_mem_nhds.2 hxF'nhds
  let U : Set X := Subtype.val '' U'
  let F : Set X := Subtype.val '' F'
  have hUo : IsOpen U := by
    obtain ⟨G, hGo, hGpre⟩ := isOpen_induced_iff.1 hU'o
    have hUV : U = G ∩ V := by
      ext z
      constructor
      · rintro ⟨w, hwU', rfl⟩
        have hwG : w.val ∈ G := by
          have : w ∈ Subtype.val ⁻¹' G := hGpre.symm ▸ hwU'
          exact this
        exact ⟨hwG, hF'V' (interior_subset hwU')⟩
      · rintro ⟨hzG, hzV⟩
        refine ⟨⟨z, hVK hzV⟩, ?_, rfl⟩
        rw [← hGpre]
        exact hzG
    rw [hUV]
    exact hGo.inter hVo
  have hFcmp : IsCompact F := hF'c.isCompact.image continuous_subtype_val
  have hFV : F ⊆ V := by
    rintro z ⟨w, hw, rfl⟩
    exact hF'V' hw
  have hUF : U ⊆ F := image_mono interior_subset
  have hxU : x ∈ U := ⟨xK, hxU', rfl⟩
  have hxF : x ∈ F := hUF hxU
  have hyF : y ∉ F := fun hy ↦ (hFV hy).2 rfl
  have _ : CompactSpace F := isCompact_iff_compactSpace.1 hFcmp
  have _ : PunctiformSpace F := punctiform_subtype F
  have _ : TotallyDisconnectedSpace F := compact_t2_punctiform_totallyDisconnected
  let xF : F := ⟨x, hxF⟩
  have hU_Fo : IsOpen (Subtype.val ⁻¹' U : Set F) := hUo.preimage continuous_subtype_val
  obtain ⟨W', hW'cl, hxW', hW'U⟩ := exists_clopen_of_closed_subset_open (X := F)
    (isClosed_singleton (x := xF)) hU_Fo (singleton_subset_iff.2 hxU)
  let W : Set X := Subtype.val '' W'
  have hWc : IsClosed W :=
    (hW'cl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hWo : IsOpen W := by
    obtain ⟨G, hGo, hGpre⟩ := isOpen_induced_iff.1 hW'cl.isOpen
    have hWU : W = G ∩ U := by
      ext z
      constructor
      · rintro ⟨w, hwW', rfl⟩
        have hwG : w.val ∈ G := by
          have : w ∈ Subtype.val ⁻¹' G := hGpre.symm ▸ hwW'
          exact this
        exact ⟨hwG, hW'U hwW'⟩
      · rintro ⟨hzG, hzU⟩
        refine ⟨⟨z, hUF hzU⟩, ?_, rfl⟩
        rw [← hGpre]
        exact hzG
    rw [hWU]
    exact hGo.inter hUo
  have hWclopen : IsClopen W := ⟨hWc, hWo⟩
  have hxW : x ∈ W := ⟨xF, hxW' rfl, rfl⟩
  have hWuniv : W = univ := hWclopen.eq_univ ⟨x, hxW⟩
  have hyW : y ∈ W := hWuniv ▸ trivial
  obtain ⟨w, _, hwy⟩ := hyW
  exact hyF (hwy ▸ w.property)

/-- Every locally compact Hausdorff punctiform space is totally disconnected. -/
theorem locallyCompact_t2_punctiform_totallyDisconnected
    [LocallyCompactSpace X] [T2Space X] [PunctiformSpace X] : TotallyDisconnectedSpace X := by
  refine ⟨fun s _ hs ↦ ?_⟩
  by_cases hsne : s.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hsne
    let Y := (closure s : Set X)
    have _ : PreconnectedSpace Y := isPreconnected_iff_preconnectedSpace.1 hs.closure
    have _ : PunctiformSpace Y := punctiform_subtype (closure s)
    have _ : LocallyCompactSpace Y := isClosed_closure.locallyCompactSpace
    have hnlc : ¬NowhereLocallyCompactSpace Y := fun _ ↦
      (locallyCompact_nowhereLocallyCompact_isEmpty (X := Y)).false ⟨x₀, subset_closure hx₀⟩
    have _ : Subsingleton Y :=
      connected_t2_punctiform_not_nowhereLocallyCompact_subsingleton hnlc
    intro a ha b hb
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨a, subset_closure ha⟩ : Y) ⟨b, subset_closure hb⟩)
  · rw [not_nonempty_iff_eq_empty.1 hsne]
    exact subsingleton_empty

/-! ### Countable sum theorem for zero-dimensionality of σ-compact punctiform spaces -/

/-- A pair of disjoint closed sets used in the inductive separation construction. -/
private structure ClosedDisjointPair (X : Type u) [TopologicalSpace X] where
  left : Set X
  right : Set X
  closed_left : IsClosed left
  closed_right : IsClosed right
  disjoint : Disjoint left right

/-- Inductive extension step across a compact punctiform subset of a normal Hausdorff space. -/
private theorem extend_closed_pair_punctiform [NormalSpace X] [T2Space X] [PunctiformSpace X]
    (p : ClosedDisjointPair X) (D : Set X) (hD : IsCompact D) :
    ∃ q : ClosedDisjointPair X, p.left ⊆ interior q.left ∧
      p.right ⊆ interior q.right ∧ D ⊆ interior q.left ∪ interior q.right := by
  have _ : CompactSpace D := isCompact_iff_compactSpace.1 hD
  have _ : PunctiformSpace D := punctiform_subtype D
  have _ : TotallyDisconnectedSpace D := compact_t2_punctiform_totallyDisconnected
  obtain ⟨C, hC, hAC, hCB⟩ := exists_clopen_of_closed_subset_open (X := D)
    (p.closed_left.preimage continuous_subtype_val)
    (p.closed_right.preimage continuous_subtype_val).isOpen_compl
    (fun y hy hz ↦ p.disjoint.le_bot ⟨hy, hz⟩)
  let L : Set X := p.left ∪ (Subtype.val '' C)
  let R : Set X := p.right ∪ (Subtype.val '' Cᶜ)
  have hL : IsClosed L := p.closed_left.union
    (hC.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hR : IsClosed R := p.closed_right.union
    (hC.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hdis : Disjoint L R := by
    refine Set.disjoint_left.2 fun x hx hy ↦ ?_
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact p.disjoint.le_bot ⟨hx, hy⟩
    · obtain ⟨y, hy, rfl⟩ := hy
      exact hy (hAC hx)
    · obtain ⟨y, hx, rfl⟩ := hx
      exact hCB hx hy
    · obtain ⟨y, hCy, hye⟩ := hx
      obtain ⟨z, hz, hze⟩ := hy
      exact hz ((Subtype.ext (hye.trans hze.symm)) ▸ hCy)
  obtain ⟨U, V, hU, hV, hLU, hRV, hUV⟩ := normal_separation hL hR hdis
  obtain ⟨U', hU', hLU', hU'U⟩ := normal_exists_closure_subset hL hU hLU
  obtain ⟨V', hV', hRV', hV'V⟩ := normal_exists_closure_subset hR hV hRV
  refine ⟨⟨closure U', closure V', isClosed_closure, isClosed_closure,
    hUV.mono hU'U hV'V⟩, ?_, ?_, ?_⟩
  · exact subset_union_left.trans (hLU'.trans hU'.subset_interior_closure)
  · exact subset_union_left.trans (hRV'.trans hV'.subset_interior_closure)
  · intro x hx
    by_cases hxc : (⟨x, hx⟩ : D) ∈ C
    · exact Or.inl (hU'.subset_interior_closure (hLU' (Or.inr ⟨⟨x, hx⟩, hxc, rfl⟩)))
    · exact Or.inr (hV'.subset_interior_closure (hRV' (Or.inr ⟨⟨x, hx⟩, hxc, rfl⟩)))

/-- In a normal Hausdorff σ-compact punctiform space, any two disjoint closed sets are separated
by a clopen set. -/
private theorem exists_isClopen_separator_of_sigmaCompact_punctiform
    [SigmaCompactSpace X] [NormalSpace X] [T2Space X] [PunctiformSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint U B := by
  classical
  let D : ℕ → Set X := compactCovering X
  have hD : ∀ n, IsCompact (D n) := isCompact_compactCovering X
  have hcover : (⋃ n, D n) = univ := iUnion_compactCovering X
  choose next hnext using fun (n : ℕ) (p : ClosedDisjointPair X) ↦
    extend_closed_pair_punctiform p (D n) (hD n)
  let S : ℕ → ClosedDisjointPair X := Nat.rec ⟨A, B, hA, hB, hAB⟩ next
  have hstep : ∀ n : ℕ, (S n).left ⊆ interior (S (n + 1)).left ∧
      (S n).right ⊆ interior (S (n + 1)).right ∧
      D n ⊆ interior (S (n + 1)).left ∪ interior (S (n + 1)).right := fun n ↦ hnext n (S n)
  have hmonoL : Monotone (fun n ↦ (S n).left) :=
    monotone_nat_of_le_succ fun n ↦ (hstep n).1.trans interior_subset
  have hmonoR : Monotone (fun n ↦ (S n).right) :=
    monotone_nat_of_le_succ fun n ↦ (hstep n).2.1.trans interior_subset
  let U : Set X := ⋃ n, interior (S n).left
  let V : Set X := ⋃ n, interior (S n).right
  have hUV : Disjoint U V := by
    refine Set.disjoint_left.2 fun x hxU hxV ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 hxU
    obtain ⟨m, hm⟩ := mem_iUnion.1 hxV
    exact (S (max n m)).disjoint.le_bot
      ⟨hmonoL (le_max_left _ _) (interior_subset hn),
        hmonoR (le_max_right _ _) (interior_subset hm)⟩
  have hfull : U ∪ V = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ ⋃ n, D n := hcover.symm ▸ mem_univ x
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    rcases (hstep n).2.2 hn with h | h
    · exact Or.inl (mem_iUnion.2 ⟨n + 1, h⟩)
    · exact Or.inr (mem_iUnion.2 ⟨n + 1, h⟩)
  have hcomp : Uᶜ = V := by
    ext x
    have hf : x ∈ U ∪ V := hfull.symm ▸ mem_univ x
    exact ⟨fun hx ↦ hf.resolve_left hx, fun hx hxu ↦ hUV.le_bot ⟨hxu, hx⟩⟩
  have hBU : B ⊆ V := fun x hx ↦ mem_iUnion.2 ⟨1, (hstep 0).2.1 hx⟩
  refine ⟨U, ⟨?_, isOpen_iUnion fun _ ↦ isOpen_interior⟩, ?_, hUV.mono_right hBU⟩
  · rw [← isOpen_compl_iff, hcomp]
    exact isOpen_iUnion fun _ ↦ isOpen_interior
  · exact fun x hx ↦ mem_iUnion.2 ⟨1, (hstep 0).1 hx⟩

/-- Every σ-compact regular T₁ punctiform space is zero-dimensional. -/
theorem sigmaCompact_regular_t1_punctiform_zeroDimensional
    [SigmaCompactSpace X] [RegularSpace X] [T1Space X] [PunctiformSpace X] :
    ZeroDimensionalSpace X := by
  have _ : LindelofSpace X := inferInstance
  have _ : T2Space X := inferInstance
  have _ : NormalSpace X := inferInstance
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ IsClopen.isOpen h) fun x U hx hU ↦ ?_
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isClopen_separator_of_sigmaCompact_punctiform
    (isClosed_singleton (x := x)) hU.isClosed_compl (by simpa using hx)
  refine ⟨V, hV, hxV (mem_singleton x), fun y hy ↦ ?_⟩
  by_contra hyU
  exact hVU.le_bot ⟨hy, hyU⟩

/-! ### Covering dimension ≤ 1 from a countable dispersion set -/

/-- Finite shrinking lemma in normal spaces: every finite open cover `(U i)_{i : Fin m}` shrinks
to an open cover `(V i)` with `closure (V i) ⊆ U i`. -/
private theorem normal_finite_shrinking [NormalSpace X] {m : ℕ} (U : Fin m → Set X)
    (hUo : ∀ i, IsOpen (U i)) (hUcov : (⋃ i, U i) = univ) :
    ∃ V : Fin m → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, closure (V i) ⊆ U i) ∧
      (⋃ i, V i) = univ := by
  have hstep : ∀ k ≤ m, ∃ W : Fin m → Set X,
      (∀ i, IsOpen (W i)) ∧ (⋃ i, W i) = univ ∧
      (∀ i : Fin m, i.val < k → closure (W i) ⊆ U i) ∧
      (∀ i : Fin m, k ≤ i.val → W i = U i) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨U, hUo, hUcov, fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro hkm
      have hklt : k < m := Nat.lt_of_succ_le hkm
      obtain ⟨W, hWo, hWcov, hWlt, hWge⟩ := ih (Nat.le_of_succ_le hkm)
      let i₀ : Fin m := ⟨k, hklt⟩
      let F : Set X := (⋃ (j : Fin m) (_ : j ≠ i₀), W j)ᶜ
      have hFc : IsClosed F :=
        (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hWo j).isClosed_compl
      have hFW : F ⊆ W i₀ := by
        intro x hxF
        have hx : x ∈ ⋃ j, W j := hWcov ▸ trivial
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        by_cases hji : j = i₀
        · exact hji ▸ hj
        · exact (hxF (mem_iUnion₂.2 ⟨j, hji, hj⟩)).elim
      obtain ⟨V₀, hV₀o, hFV₀, hclV₀⟩ := normal_exists_closure_subset hFc (hWo i₀) hFW
      classical
      let W' : Fin m → Set X := fun j ↦ if j = i₀ then V₀ else W j
      refine ⟨W', fun j ↦ ?_, ?_, ?_, ?_⟩
      · by_cases hji : j = i₀ <;> simp [W', hji, hV₀o, hWo j]
      · refine eq_univ_of_forall fun x ↦ ?_
        by_cases hxF : x ∈ F
        · exact mem_iUnion.2 ⟨i₀, by simp [W', hFV₀ hxF]⟩
        · simp only [F, mem_compl_iff, not_not] at hxF
          obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hxF
          exact mem_iUnion.2 ⟨j, by simp [W', hji, hj]⟩
      · intro j hjlt
        by_cases hji : j = i₀
        · subst hji
          simpa [W', hWge i₀ le_rfl] using hclV₀
        · have hjlt' : j.val < k := by
            have hne : j.val ≠ k := fun h ↦ hji (Fin.ext h)
            omega
          simpa [W', hji] using hWlt j hjlt'
      · intro j hjge
        have hji : j ≠ i₀ := fun h ↦ by
          have : j.val = k := congrArg Fin.val h
          omega
        simp [W', hji, hWge j (Nat.le_of_succ_le hjge)]
  obtain ⟨V, hVo, hVcov, hVlt, _⟩ := hstep m le_rfl
  exact ⟨V, hVo, fun i ↦ hVlt i i.isLt, hVcov⟩

/-- Thickening finitely many pairwise-disjoint closed sets inside open neighbourhoods in a normal
space to pairwise-disjoint open sets. -/
private theorem normal_disjoint_open_thickening [NormalSpace X] :
    ∀ {m : ℕ} (C U : Fin m → Set X),
      (∀ i, IsClosed (C i)) → Pairwise (Disjoint on C) →
      (∀ i, IsOpen (U i)) → (∀ i, C i ⊆ U i) →
      ∃ G : Fin m → Set X, (∀ i, IsOpen (G i)) ∧ Pairwise (Disjoint on G) ∧
        (∀ i, C i ⊆ G i) ∧ (∀ i, G i ⊆ U i)
  | 0, _, _, _, _, _, _ =>
    ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | m + 1, C, U, hCc, hCdisj, hUo, hCU => by
    let F : Set X := ⋃ j : Fin m, C j.succ
    have hFc : IsClosed F := isClosed_iUnion_of_finite fun j ↦ hCc j.succ
    have hdis0 : Disjoint (C 0) F := by
      refine Set.disjoint_left.2 fun x hx0 hxF ↦ ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 hxF
      exact Set.disjoint_left.1 (hCdisj (Fin.succ_ne_zero j).symm) hx0 hj
    obtain ⟨G₀, H, hG₀o, hHo, hC0G₀, hFH, hG₀H⟩ := normal_separation (hCc 0) hFc hdis0
    have hC'disj : Pairwise (Disjoint on fun j : Fin m ↦ C j.succ) :=
      fun j₁ j₂ hne ↦ hCdisj fun h ↦ hne (Fin.succ_injective m h)
    have hC'U' : ∀ j : Fin m, C j.succ ⊆ U j.succ ∩ H :=
      fun j x hx ↦ ⟨hCU j.succ hx, hFH (mem_iUnion.2 ⟨j, hx⟩)⟩
    obtain ⟨G', hG'o, hG'disj, hCG', hG'U'⟩ := normal_disjoint_open_thickening
      (fun j : Fin m ↦ C j.succ) (fun j : Fin m ↦ U j.succ ∩ H)
      (fun j ↦ hCc j.succ) hC'disj (fun j ↦ (hUo j.succ).inter hHo) hC'U'
    let G : Fin (m + 1) → Set X := Fin.cases (G₀ ∩ U 0) G'
    refine ⟨G, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ((hG₀o).inter (hUo 0)) hG'o i
    · intro i₁ i₂ hne
      cases i₁ using Fin.cases with
      | zero =>
        cases i₂ using Fin.cases with
        | zero => exact (hne rfl).elim
        | succ j₂ => exact hG₀H.mono inter_subset_left ((hG'U' j₂).trans inter_subset_right)
      | succ j₁ =>
        cases i₂ using Fin.cases with
        | zero => exact hG₀H.symm.mono ((hG'U' j₁).trans inter_subset_right) inter_subset_left
        | succ j₂ => exact hG'disj fun h ↦ hne (congrArg Fin.succ h)
    · intro i
      refine Fin.cases (subset_inter hC0G₀ (hCU 0)) hCG' i
    · intro i
      refine Fin.cases inter_subset_right (fun j ↦ (hG'U' j).trans inter_subset_left) i

/-- Helper: given a closed zero-dimensional Lindelöf set `L ⊆ ⋃ i, U i` in a normal space,
there are pairwise-disjoint open sets `G i ⊆ U i` covering `L`. -/
private theorem normal_open_disjoint_cover_of_closed_zd_lindelof [NormalSpace X]
    {m : ℕ} {L : Set X} (hLc : IsClosed L) [LindelofSpace L] [ZeroDimensionalSpace L]
    (U : Fin m → Set X) (hUo : ∀ i, IsOpen (U i)) (hLU : L ⊆ ⋃ i, U i) :
    ∃ G : Fin m → Set X, (∀ i, IsOpen (G i)) ∧ Pairwise (Disjoint on G) ∧
      (∀ i, G i ⊆ U i) ∧ L ⊆ ⋃ i, G i := by
  have hcovL : (⋃ i : Fin m, (Subtype.val ⁻¹' U i : Set L)) = univ := by
    ext y
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.1 (hLU y.property)
  obtain ⟨C', hC'o, hC'sub, hC'cov, hC'ord⟩ := zeroDimensional_lindelof_coveringDimLe_zero (X := L)
    m (fun i ↦ Subtype.val ⁻¹' U i) (fun i ↦ (hUo i).preimage continuous_subtype_val) hcovL
  have hC'disj : Pairwise (Disjoint on C') := by
    intro i₁ i₂ hne
    refine Set.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
    have hsub : ({i₁, i₂} : Set (Fin m)) ⊆ {i : Fin m | y ∈ C' i} := by
      rintro i (rfl | rfl) <;> assumption
    have h2 : ({i₁, i₂} : Set (Fin m)).ncard = 2 := ncard_pair hne
    have hle := hC'ord y
    have hge := ncard_le_ncard hsub (toFinite _)
    omega
  have hC'c : ∀ i, IsClosed (C' i) := fun i ↦ by
    have heq : (C' i)ᶜ = ⋃ (j : Fin m) (_ : j ≠ i), C' j := by
      ext y
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      constructor
      · intro hyi
        have hy : y ∈ ⋃ j, C' j := hC'cov ▸ trivial
        obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        exact ⟨j, fun h ↦ hyi (h ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hyi
        exact Set.disjoint_left.1 (hC'disj hji) hj hyi
    rw [← isOpen_compl_iff, heq]
    exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hC'o j
  let C : Fin m → Set X := fun i ↦ Subtype.val '' C' i
  have hCc : ∀ i, IsClosed (C i) := fun i ↦
    hLc.isClosedEmbedding_subtypeVal.isClosedMap _ (hC'c i)
  have hCdisj : Pairwise (Disjoint on C) := fun i₁ i₂ hne ↦
    Set.disjoint_image_of_injective Subtype.val_injective (hC'disj hne)
  have hCU : ∀ i, C i ⊆ U i := by
    rintro i _ ⟨y, hy, rfl⟩
    exact hC'sub i hy
  obtain ⟨G, hGo, hGdisj, hCG, hGU⟩ := normal_disjoint_open_thickening C U hCc hCdisj hUo hCU
  refine ⟨G, hGo, hGdisj, hGU, fun x hxL ↦ ?_⟩
  have hy : (⟨x, hxL⟩ : L) ∈ ⋃ i, C' i := hC'cov ▸ trivial
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  exact mem_iUnion.2 ⟨i, hCG i ⟨⟨x, hxL⟩, hi, rfl⟩⟩

/-- Every σ-compact regular T₁ space with a countable dispersion set has covering dimension at most
`1`. -/
theorem sigmaCompact_regular_t1_hasCountableDispersionSet_dimAtMostOne
    [SigmaCompactSpace X] [RegularSpace X] [T1Space X] [HasCountableDispersionSet X] :
    DimAtMostOneSpace X := by
  classical
  have _ : LindelofSpace X := inferInstance
  have _ : T2Space X := inferInstance
  have _ : NormalSpace X := inferInstance
  obtain ⟨D, hDc, hDtd⟩ := HasCountableDispersionSet.exists_set (X := X)
  refine ⟨fun m U hUo hUcov ↦ ?_⟩
  obtain ⟨V, hVo, hclVU, hVcov⟩ := normal_finite_shrinking U hUo hUcov
  have hury : ∀ i : Fin m, ∃ f : C(X, ℝ),
      EqOn f 0 (closure (V i)) ∧ EqOn f 1 (U i)ᶜ := fun i ↦ by
    have hdisj : Disjoint (closure (V i)) (U i)ᶜ :=
      Set.disjoint_compl_right_iff_subset.2 (hclVU i)
    obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
      (hUo i).isClosed_compl hdisj
    exact ⟨f, hf0, hf1⟩
  choose f hf0 hf1 using hury
  have hIoo_unc : ¬(Ioo (0 : ℝ) 1).Countable := by
    intro hc
    have h1 : Cardinal.mk (Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 hc
    have h2 : Cardinal.mk (Ioo (0 : ℝ) 1) = Cardinal.continuum :=
      Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)
    rw [h2] at h1
    exact not_lt_of_ge h1 Cardinal.aleph0_lt_continuum
  have hpick_t : ∀ i : Fin m, ∃ t ∈ Ioo (0 : ℝ) 1, t ∉ f i '' D := fun i ↦ by
    by_contra hnone
    push Not at hnone
    exact hIoo_unc ((hDc.image (f i)).mono hnone)
  choose t htIoo htD using hpick_t
  let W : Fin m → Set X := fun i ↦ f i ⁻¹' Iio (t i)
  let L : Fin m → Set X := fun i ↦ f i ⁻¹' {t i}
  let Lall : Set X := ⋃ i, L i
  have hWo : ∀ i, IsOpen (W i) := fun i ↦ isOpen_Iio.preimage (f i).continuous
  have hWLc : ∀ i, IsClosed (W i ∪ L i) := fun i ↦ by
    have heq : W i ∪ L i = f i ⁻¹' Iic (t i) := by
      ext x
      simp only [W, L, mem_union, mem_preimage, mem_Iio, mem_singleton_iff, mem_Iic,
        le_iff_lt_or_eq]
    rw [heq]
    exact isClosed_Iic.preimage (f i).continuous
  have hVW : ∀ i, V i ⊆ W i := fun i x hx ↦ by
    change f i x < t i
    rw [hf0 i (subset_closure hx)]
    exact (htIoo i).1
  have hWLU : ∀ i, W i ∪ L i ⊆ U i := fun i x hx ↦ by
    by_contra hxU
    have hfx : f i x = 1 := hf1 i hxU
    have hle : f i x ≤ t i := by
      rcases hx with hlt | heq
      · exact le_of_lt hlt
      · exact le_of_eq heq
    linarith [(htIoo i).2]
  have hLallc : IsClosed Lall :=
    isClosed_iUnion_of_finite fun i ↦ isClosed_singleton.preimage (f i).continuous
  have hLall_sub_Dc : Lall ⊆ Dᶜ := by
    intro x hx hxD
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact htD i ⟨x, hxD, hi⟩
  have _ : SigmaCompactSpace Lall := sigmaCompact_of_isClosed hLallc
  have _ : LindelofSpace Lall := inferInstance
  have _ : TotallyDisconnectedSpace Lall := by
    refine ⟨fun s _ hs a ha b hb ↦ ?_⟩
    have hsub : Subtype.val '' s ⊆ Dᶜ := by
      rintro _ ⟨y, _, rfl⟩
      exact hLall_sub_Dc y.property
    have hconn : IsPreconnected (Subtype.val '' s) :=
      hs.image Subtype.val continuous_subtype_val.continuousOn
    exact Subtype.ext (hDtd _ hsub hconn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  have _ : PunctiformSpace Lall := totallyDisconnected_punctiform
  have _ : ZeroDimensionalSpace Lall := sigmaCompact_regular_t1_punctiform_zeroDimensional
  obtain ⟨G, hGo, hGdisj, hGU, hLG⟩ := normal_open_disjoint_cover_of_closed_zd_lindelof hLallc
    U hUo (hUcov ▸ subset_univ _)
  let H : Fin m → Set X := fun i ↦ W i \ ⋃ (j : Fin m) (_ : j.val < i.val), (W j ∪ L j)
  have hHo : ∀ i, IsOpen (H i) := fun i ↦
    (hWo i).sdiff (isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ hWLc j)
  have hHU : ∀ i, H i ⊆ U i := fun i ↦ sdiff_subset.trans (subset_union_left.trans (hWLU i))
  have hHdisj : Pairwise (Disjoint on H) := by
    intro i₁ i₂ hne
    have hval : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦
        hx₂.2 (mem_iUnion₂.2 ⟨i₁, hlt, Or.inl hx₁.1⟩)
    · exact Set.disjoint_left.2 fun x hx₁ hx₂ ↦
        hx₁.2 (mem_iUnion₂.2 ⟨i₂, hgt, Or.inl hx₂.1⟩)
  refine ⟨fun i ↦ G i ∪ H i, fun i ↦ (hGo i).union (hHo i),
    fun i ↦ union_subset (hGU i) (hHU i), ?_, ?_⟩
  · refine eq_univ_of_forall fun x ↦ ?_
    by_cases hxL : x ∈ Lall
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hLG hxL)
      exact mem_iUnion.2 ⟨i, Or.inl hi⟩
    · have hex : ∃ k : ℕ, ∃ hk : k < m, x ∈ W ⟨k, hk⟩ := by
        have hx : x ∈ ⋃ i, V i := hVcov ▸ trivial
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact ⟨i.val, i.isLt, hVW i hi⟩
      let k₀ := Nat.find hex
      obtain ⟨hk₀, hxk₀⟩ := Nat.find_spec hex
      refine mem_iUnion.2 ⟨⟨k₀, hk₀⟩, Or.inr ⟨hxk₀, ?_⟩⟩
      intro hmem
      obtain ⟨j, hjlt, hjWL⟩ := mem_iUnion₂.1 hmem
      rcases hjWL with hjW | hjL
      · exact Nat.find_min hex hjlt ⟨j.isLt, hjW⟩
      · exact hxL (mem_iUnion.2 ⟨j, hjL⟩)
  · intro x
    have hsub : {i : Fin m | x ∈ G i ∪ H i} ⊆ {i : Fin m | x ∈ G i} ∪ {i : Fin m | x ∈ H i} :=
      fun _ hi ↦ hi
    have hncard_le_one : ∀ {S : Set (Fin m)}, S.Subsingleton → S.ncard ≤ 1 := by
      intro S hS
      by_cases hne : S.Nonempty
      · obtain ⟨a, ha⟩ := hne
        have hSa : S ⊆ {a} := fun b hb ↦ hS hb ha
        exact (ncard_le_ncard hSa (finite_singleton a)).trans (by simp)
      · rw [not_nonempty_iff_eq_empty.1 hne, ncard_empty]
        exact Nat.zero_le 1
    have hGcard : {i : Fin m | x ∈ G i}.ncard ≤ 1 :=
      hncard_le_one fun i₁ hi₁ i₂ hi₂ ↦ by
        by_contra hne
        exact Set.disjoint_left.1 (hGdisj hne) hi₁ hi₂
    have hHcard : {i : Fin m | x ∈ H i}.ncard ≤ 1 :=
      hncard_le_one fun i₁ hi₁ i₂ hi₂ ↦ by
        by_contra hne
        exact Set.disjoint_left.1 (hHdisj hne) hi₁ hi₂
    calc {i : Fin m | x ∈ G i ∪ H i}.ncard
        ≤ ({i : Fin m | x ∈ G i} ∪ {i : Fin m | x ∈ H i}).ncard :=
          ncard_le_ncard hsub (toFinite _)
      _ ≤ {i : Fin m | x ∈ G i}.ncard + {i : Fin m | x ∈ H i}.ncard :=
          ncard_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hGcard hHcard

/-! ### Local compactness of σ-compact Baire CDH spaces -/

/-- In a second-countable countable-dense-homogeneous space, every autohomeomorphism-invariant
subset is closed. -/
private theorem isClosed_of_homeomorph_invariant
    [SecondCountableTopology X] [CountableDenseHomogeneousSpace X]
    {U : Set X} (hUinv : ∀ h : X ≃ₜ X, h '' U = U) : IsClosed U := by
  obtain ⟨D₁, hD₁c, hD₁d⟩ := exists_countable_dense U
  obtain ⟨D₂, hD₂c, hD₂d⟩ := exists_countable_dense ((closure U)ᶜ : Set X)
  let D : Set X := (Subtype.val '' D₁) ∪ (Subtype.val '' D₂)
  have hDc : D.Countable := (hD₁c.image _).union (hD₂c.image _)
  have hDd : Dense D := by
    rw [dense_iff_closure_eq]
    have h1 : closure U ⊆ closure (Subtype.val '' D₁) := by
      refine closure_minimal (fun z hz ↦ ?_) isClosed_closure
      rw [mem_closure_iff]
      intro W hWo hzW
      obtain ⟨⟨w, hwU⟩, hwW, hwD₁⟩ := hD₁d.inter_open_nonempty (Subtype.val ⁻¹' W)
        (hWo.preimage continuous_subtype_val) ⟨⟨z, hz⟩, hzW⟩
      exact ⟨w, hwW, ⟨w, hwU⟩, hwD₁, rfl⟩
    have h2 : (closure U)ᶜ ⊆ closure (Subtype.val '' D₂) := by
      intro z hz
      rw [mem_closure_iff]
      intro W hWo hzW
      obtain ⟨⟨w, hwc⟩, hwW, hwD₂⟩ := hD₂d.inter_open_nonempty (Subtype.val ⁻¹' W)
        (hWo.preimage continuous_subtype_val) ⟨⟨z, hz⟩, hzW⟩
      exact ⟨w, hwW, ⟨w, hwc⟩, hwD₂, rfl⟩
    rw [closure_union]
    exact eq_univ_of_forall fun z ↦ by
      by_cases hz : z ∈ closure U
      · exact Or.inl (h1 hz)
      · exact Or.inr (h2 hz)
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_contra hzU
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out (insert z D) D
    (hDc.insert z) (hDd.mono (subset_insert z D)) hDc hDd
  have hhzD : h z ∈ D := hh ▸ ⟨z, mem_insert z D, rfl⟩
  have hhzcl : h z ∈ closure U := by
    have hcl : h '' closure U = closure U := by rw [h.image_closure, hUinv h]
    rw [← hcl]
    exact ⟨z, hz, rfl⟩
  have hhzU : h z ∉ U := fun hmem ↦ by
    rw [← hUinv h] at hmem
    obtain ⟨w, hwU, hweq⟩ := hmem
    exact hzU (h.injective hweq ▸ hwU)
  rcases hhzD with ⟨⟨w, hwU⟩, _, hweq⟩ | ⟨⟨w, hwc⟩, _, hweq⟩
  · exact hhzU (hweq ▸ hwU)
  · exact hwc (by rw [show w = h z from hweq]; exact hhzcl)

/-- Every σ-compact second-countable Hausdorff Baire countable-dense-homogeneous space is locally
compact. -/
theorem sigmaCompact_secondCountable_t2_baire_cdh_locallyCompact
    [SigmaCompactSpace X] [SecondCountableTopology X] [T2Space X] [BaireSpace X]
    [CountableDenseHomogeneousSpace X] : LocallyCompactSpace X := by
  let L : Set X := {x : X | ∃ K ∈ 𝓝 x, IsCompact K}
  have hLo : IsOpen L := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨K, hKnhds, hKcmp⟩
    refine Filter.mem_of_superset (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hKnhds))
      fun y hy ↦ ⟨K, mem_interior_iff_mem_nhds.1 hy, hKcmp⟩
  have hLinv : ∀ h : X ≃ₜ X, h '' L = L := by
    have hsub : ∀ h : X ≃ₜ X, h '' L ⊆ L := by
      rintro h _ ⟨x, ⟨K, hKnhds, hKcmp⟩, rfl⟩
      refine ⟨h '' K, ?_, hKcmp.image h.continuous⟩
      have hxint : h x ∈ interior (h '' K) := by
        rw [← h.image_interior]
        exact ⟨x, mem_interior_iff_mem_nhds.2 hKnhds, rfl⟩
      exact mem_interior_iff_mem_nhds.1 hxint
    intro h
    refine Subset.antisymm (hsub h) fun y hy ↦ ?_
    exact ⟨h.symm y, hsub h.symm ⟨y, hy, rfl⟩, h.apply_symm_apply y⟩
  have hLc : IsClosed L := isClosed_of_homeomorph_invariant hLinv
  let F : Set X := Lᶜ
  have hFc : IsClosed F := hLo.isClosed_compl
  have hFo : IsOpen F := hLc.isOpen_compl
  have _ : SigmaCompactSpace F := sigmaCompact_of_isClosed hFc
  have _ : BaireSpace F := baireSpace_of_isOpen hFo
  have _ : NowhereLocallyCompactSpace F := by
    rw [nowhereLocallyCompactSpace_iff_no_compact_nhds]
    rintro x ⟨K', hK'nhds, hK'cmp⟩
    have hKcmp : IsCompact (Subtype.val '' K') := hK'cmp.image continuous_subtype_val
    have hKnhds : Subtype.val '' K' ∈ 𝓝 x.val :=
      hFo.isOpenMap_subtype_val.image_mem_nhds hK'nhds
    exact x.property ⟨Subtype.val '' K', hKnhds, hKcmp⟩
  have hFemp : IsEmpty F := sigmaCompact_t2_baire_nowhereLocallyCompact_isEmpty
  have _ : WeaklyLocallyCompactSpace X := by
    refine ⟨fun x ↦ ?_⟩
    have hxL : x ∈ L := by
      by_contra hxF
      exact hFemp.false ⟨x, hxF⟩
    obtain ⟨K, hKnhds, hKcmp⟩ := hxL
    exact ⟨K, hKcmp, hKnhds⟩
  exact inferInstance

/-! ### Topological group structures on countable discrete spaces -/

/-- Any discrete space equivalent to an additive group admits a topological group structure. -/
private theorem admitsTopologicalGroupStructure_of_discrete_equiv_addGroup
    {G : Type*} [AddGroup G] [DiscreteTopology X] (e : G ≃ X) :
    AdmitsTopologicalGroupStructure X := by
  let g : Group X :=
    { mul := fun a b ↦ e (e.symm a + e.symm b)
      one := e 0
      inv := fun a ↦ e (-e.symm a)
      mul_assoc := fun a b c ↦ by
        change e (e.symm (e (e.symm a + e.symm b)) + e.symm c) =
          e (e.symm a + e.symm (e (e.symm b + e.symm c)))
        simp [add_assoc]
      one_mul := fun a ↦ by
        change e (e.symm (e 0) + e.symm a) = a
        simp
      mul_one := fun a ↦ by
        change e (e.symm a + e.symm (e 0)) = a
        simp
      inv_mul_cancel := fun a ↦ by
        change e (e.symm (e (-e.symm a)) + e.symm a) = e 0
        simp }
  exact ⟨g, { continuous_mul := continuous_of_discreteTopology
              continuous_inv := continuous_of_discreteTopology }⟩

/-- Every nonempty countable discrete space admits a topological group structure. -/
theorem discrete_countable_nonempty_admitsTopologicalGroupStructure
    [DiscreteTopology X] [Countable X] [Nonempty X] : AdmitsTopologicalGroupStructure X := by
  by_cases hfin : Finite X
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := X)).ne'
    let e : ZMod (k + 1) ≃ X := (Finite.equivFinOfCardEq hk).symm
    exact admitsTopologicalGroupStructure_of_discrete_equiv_addGroup e
  · have _ : Infinite X := not_finite_iff_infinite.1 hfin
    have _ : Encodable X := Encodable.ofCountable X
    let _ : Denumerable X := Denumerable.ofEncodableOfInfinite X
    let e : ℤ ≃ X := Equiv.intEquivNat.trans (Denumerable.eqv X).symm
    exact admitsTopologicalGroupStructure_of_discrete_equiv_addGroup e

end TopologyByExample.PolishSpaces
