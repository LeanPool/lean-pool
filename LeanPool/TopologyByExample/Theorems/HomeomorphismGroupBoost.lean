/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import LeanPool.TopologyByExample.Spaces.DiscreteReals
public import LeanPool.TopologyByExample.Spaces.HomeomorphismGroupSpaces
public import LeanPool.TopologyByExample.Spaces.Torus
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupExamples2

/-!
# Additional obstruction theorems, operator transfers, and landmark evaluations

This file proves high-impact exclusion theorems, sharper operator transfer rules, and remaining
landmark-space evaluations for the homeomorphism-groups study:

* General obstructions:
  - `countable_not_discrete_not_cdh`: countable non-discrete spaces are not CDH.
  - `separable_t1_cdh_torsion_discrete`: separable `T₁` CDH spaces with torsion `Homeo(X)` are
    discrete.
  - `finiteHomeo_finitelyManyOrbits_finite`: finite `Homeo(X)` and finitely many orbits imply `X`
    is finite.
  - `finiteHomeo_t1_openOrbits_discrete`: finite `Homeo(X)`, `T₁`, and open orbits imply `X` is
    discrete.
  - `locallyCompact_locallyConnected_t2_compactOpenHomeoGroup`: Arens's theorem (1946) that the
    compact-open topology makes `Homeo(X)` a topological group for every locally compact, locally
    connected Hausdorff space `X`.
* Operator transfers:
  - `closedExtension_finite_iff`, `openExtension_finite_iff`.
  - `closedExtension_compactOpenHomeoGroup_iff`, `openExtension_compactOpenHomeoGroup_iff`.
  - `closedExtension_not_cdh`, `openExtension_not_cdh`.
  - `sum_slh`, `prod_not_uniquelyHomogeneous_left`, `prod_not_uniquelyHomogeneous_right`,
    `prod_slh_of_discrete_left`, `prod_slh_of_discrete_right`.
  - `sum_preserves_inl_of_discrete_noIso` and `sum_preserves_inl_of_noIso_discrete`.
* Landmark evaluations:
  - `baire_not_torsion`, `cantor_not_torsion`, `discreteReals_admitsGroup`,
    `dyadicSolenoid_not_uniquelyHomogeneous`, `plane_slh`, `plane_not_torsion`, `plane_not_hfpp`,
    `sphere_slh`, and concrete wrappers for multiple rigid dendrites.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.HomeoGroups

universe u v

/-! ### 1. High-impact general obstruction theorems -/

/-- Every countable non-discrete space fails to be countable dense homogeneous: deleting a
non-isolated point from the whole space yields a proper countable dense subset. -/
theorem countable_not_discrete_not_cdh {X : Type u} [TopologicalSpace X] [Countable X]
    (hnd : ¬DiscreteTopology X) : ¬CountableDenseHomogeneousSpace X := by
  intro hcdh
  have hex : ∃ x₀ : X, ¬IsOpen ({x₀} : Set X) := by
    by_contra h
    push Not at h
    exact hnd (discreteTopology_iff_isOpen_singleton.2 h)
  obtain ⟨x₀, hx₀⟩ := hex
  have hdense : Dense ({x₀}ᶜ : Set X) := by
    rw [dense_iff_inter_open]
    intro U hUo ⟨u, hu⟩
    by_cases hux : u = x₀
    · subst hux
      by_contra hne
      have hsub : U = {u} := by
        ext y
        simp only [mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hu⟩
        by_contra hyu
        exact hne ⟨y, hy, hyu⟩
      exact hx₀ (hsub ▸ hUo)
    · exact ⟨u, hu, hux⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out univ ({x₀}ᶜ)
    (Set.to_countable _) dense_univ (Set.to_countable _) hdense
  have hmem : x₀ ∈ h '' (univ : Set X) := ⟨h.symm x₀, mem_univ _, h.apply_symm_apply x₀⟩
  rw [hh] at hmem
  exact hmem rfl

/-- A separable `T₁` countable dense homogeneous space with torsion homeomorphism group is
discrete. -/
theorem separable_t1_cdh_torsion_discrete {X : Type u} [TopologicalSpace X]
    [SeparableSpace X] [T1Space X] [CountableDenseHomogeneousSpace X]
    [TorsionHomeomorphismGroup X] : DiscreteTopology X := by
  by_contra hnd
  have hex : ∃ x₀ : X, ¬IsOpen ({x₀} : Set X) := by
    by_contra h
    push Not at h
    exact hnd (discreteTopology_iff_isOpen_singleton.2 h)
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨D₀, hD₀c, hD₀d⟩ := SeparableSpace.exists_countable_dense (α := X)
  let D : Set X := insert x₀ D₀
  let D' : Set X := D \ {x₀}
  have hDc : D.Countable := hD₀c.insert x₀
  have hDd : Dense D := hD₀d.mono (subset_insert x₀ D₀)
  have hD'c : D'.Countable := hDc.mono sdiff_subset
  have hD'd : Dense D' := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    have hU'o : IsOpen (U \ {x₀}) := hUo.sdiff isClosed_singleton
    have hU'ne : (U \ {x₀}).Nonempty := by
      obtain ⟨u, hu⟩ := hUne
      by_cases hux : u = x₀
      · subst hux
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : U = {u} := by
          ext y
          simp only [mem_singleton_iff]
          refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hu⟩
          by_contra hyu
          exact Set.notMem_empty y (hemp ▸ ⟨hy, hyu⟩)
        exact hx₀ (hsub ▸ hUo)
      · exact ⟨u, hu, hux⟩
    obtain ⟨y, hyU', hyD⟩ := dense_iff_inter_open.1 hDd (U \ {x₀}) hU'o hU'ne
    exact ⟨y, hyU'.1, hyD, hyU'.2⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D D' hDc hDd hD'c hD'd
  obtain ⟨n, hn, hiter⟩ := TorsionHomeomorphismGroup.out h
  have hsub : ∀ k : ℕ, 0 < k → (h : X → X)^[k] '' D ⊆ D' := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp [hh]
      | succ r =>
        rw [Function.iterate_succ', image_comp]
        have hprev : (h : X → X)^[r + 1] '' D ⊆ D := (ih (Nat.succ_pos r)).trans sdiff_subset
        exact (image_mono hprev).trans (by rw [hh])
  have hx₀D : x₀ ∈ D := mem_insert x₀ D₀
  have hmem : (h : X → X)^[n] x₀ ∈ D' := hsub n hn ⟨x₀, hx₀D, rfl⟩
  rw [congrFun hiter x₀] at hmem
  exact hmem.2 rfl

/-- If `Homeo(X)` is finite and has finitely many orbits on `X`, then `X` is finite. -/
theorem finiteHomeo_finitelyManyOrbits_finite {X : Type u} [TopologicalSpace X]
    [FiniteHomeomorphismGroup X] [FinitelyManyOrbitsSpace X] : Finite X := by
  have _ : Finite (X ≃ₜ X) := FiniteHomeomorphismGroup.out
  obtain ⟨S, hSf, hScov⟩ := finitelyManyOrbitsSpace_iff_exists_finite_set.1
    ‹FinitelyManyOrbitsSpace X›
  have _ : Finite S := hSf.to_subtype
  have hsurj : Surjective (fun p : (X ≃ₜ X) × S ↦ p.1 p.2.val) := fun x ↦ by
    obtain ⟨s, hs, h, hhs⟩ := hScov x
    exact ⟨(h, ⟨s, hs⟩), hhs⟩
  exact Finite.of_surjective _ hsurj

/-- A `T₁` space with finite homeomorphism group and open orbits is discrete. -/
theorem finiteHomeo_t1_openOrbits_discrete {X : Type u} [TopologicalSpace X]
    [FiniteHomeomorphismGroup X] [T1Space X] [OpenOrbitsSpace X] : DiscreteTopology X := by
  have _ : Finite (X ≃ₜ X) := FiniteHomeomorphismGroup.out
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  let O : Set X := {y | ∃ h : X ≃ₜ X, h x = y}
  have hOo : IsOpen O := OpenOrbitsSpace.out x
  have hOf : O.Finite := (Set.finite_univ.image fun h : X ≃ₜ X ↦ h x).subset fun y ⟨h, hh⟩ ↦
    ⟨h, mem_univ _, hh⟩
  have hdiff_cl : IsClosed (O \ {x}) := (hOf.subset sdiff_subset).isClosed
  have heq : ({x} : Set X) = O \ (O \ {x}) := by
    ext y
    simp only [mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun hy ↦ ⟨⟨Homeomorph.refl X, hy.symm⟩, fun _ ↦ hy⟩, fun ⟨h1, h2⟩ ↦ h2 h1⟩
  rw [heq]
  exact hOo.sdiff hdiff_cl

/-- Arens's theorem (1946): for every locally compact, locally connected Hausdorff space `X`,
the compact-open topology makes `Homeo(X)` a topological group. -/
theorem locallyCompact_locallyConnected_t2_compactOpenHomeoGroup {X : Type u} [TopologicalSpace X]
    [LocallyCompactSpace X] [LocallyConnectedSpace X] [T2Space X] : CompactOpenHomeoGroup X := by
  let _ : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  have hcomp : Continuous (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ p.1.trans p.2) := by
    rw [continuous_induced_rng]
    change Continuous (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ (p.1.trans p.2).asContinuousMap)
    have hfun : (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ (p.1.trans p.2).asContinuousMap) =
        fun p ↦ p.2.asContinuousMap.comp p.1.asContinuousMap := by
      ext ⟨f, g⟩ x; rfl
    rw [hfun]
    have hcomp_c : Continuous (fun p : C(X, X) × C(X, X) ↦ p.2.comp p.1) :=
      ContinuousMap.continuous_comp'
    have hcoe : Continuous (Homeomorph.asContinuousMap : (X ≃ₜ X) → C(X, X)) :=
      continuous_induced_dom
    exact hcomp_c.comp ((hcoe.comp continuous_fst).prodMk (hcoe.comp continuous_snd))
  have hinv_refl : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ W : Set (X ≃ₜ X), IsOpen W ∧ Homeomorph.refl X ∈ W ∧
        ∀ h ∈ W, MapsTo h.symm K U := by
    intro K U hKc hUo hKU
    have hVex : ∀ x : K, ∃ N : Set X, IsCompact N ∧ x.val ∈ interior N ∧ N ⊆ U := fun x ↦
      exists_compact_subset hUo (hKU x.property)
    choose N hNc hNint hNU using hVex
    have hKcov : K ⊆ ⋃ x : K, interior (N x) := fun x hx ↦
      mem_iUnion.2 ⟨⟨x, hx⟩, hNint ⟨x, hx⟩⟩
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun x : K ↦ interior (N x))
      (fun _ ↦ isOpen_interior) hKcov
    let V : Set X := ⋃ x ∈ t, interior (N x)
    have hVo : IsOpen V := isOpen_biUnion fun _ _ ↦ isOpen_interior
    have hKV : K ⊆ V := ht
    have hVcl_sub : closure V ⊆ ⋃ x ∈ t, N x :=
      closure_minimal (iUnion₂_mono fun _ _ ↦ interior_subset)
        (t.finite_toSet.isClosed_biUnion fun a _ ↦ (hNc a).isClosed)
    have hVcl_c : IsCompact (closure V) :=
      (t.isCompact_biUnion fun a _ ↦ hNc a).of_isClosed_subset isClosed_closure hVcl_sub
    have hVcl_U : closure V ⊆ U := hVcl_sub.trans (iUnion₂_subset fun a _ ↦ hNU a)
    let B : Set X := frontier V
    have hBc : IsCompact B :=
      hVcl_c.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hCex : ∀ x : K, ∃ C : Set X, x.val ∈ C ∧ IsOpen C ∧ IsConnected C ∧
        IsCompact (closure C) ∧ closure C ⊆ V := fun x ↦ by
      obtain ⟨L, hLc, hLint, hLV⟩ := exists_compact_subset hVo (hKV x.property)
      let C : Set X := connectedComponentIn (interior L) x.val
      have hCo : IsOpen C := isOpen_interior.connectedComponentIn
      have hxC : x.val ∈ C := mem_connectedComponentIn hLint
      have hCc : IsConnected C := ⟨⟨x.val, hxC⟩, isPreconnected_connectedComponentIn⟩
      have hCL : C ⊆ L := (connectedComponentIn_subset (interior L) x.val).trans interior_subset
      have hCcl_L : closure C ⊆ L := closure_minimal hCL hLc.isClosed
      exact ⟨C, hxC, hCo, hCc, hLc.of_isClosed_subset isClosed_closure hCcl_L,
        hCcl_L.trans hLV⟩
    choose C hxC hCo hCc hCcl_c hCcl_V using hCex
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover C hCo
      (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxC ⟨x, hx⟩⟩)
    let K' : Set X := ⋃ a ∈ s, closure (C a)
    have hK'c : IsCompact K' := s.isCompact_biUnion fun a _ ↦ hCcl_c a
    have hK'V : K' ⊆ V := iUnion₂_subset fun a _ ↦ hCcl_V a
    let W₀ : Set (X ≃ₜ X) :=
      Homeomorph.asContinuousMap ⁻¹' {f : C(X, X) | MapsTo f B K'ᶜ}
    let W₁ : Set (X ≃ₜ X) :=
      ⋂ a ∈ s, Homeomorph.asContinuousMap ⁻¹' {f : C(X, X) | MapsTo f {a.val} (C a)}
    refine ⟨W₀ ∩ W₁, ?_, ?_, ?_⟩
    · refine IsOpen.inter ?_ ?_
      · exact (ContinuousMap.isOpen_setOfPred_mapsTo hBc hK'c.isClosed.isOpen_compl).preimage
          continuous_induced_dom
      · exact s.finite_toSet.isOpen_biInter fun a _ ↦
          (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton (hCo a)).preimage
            continuous_induced_dom
    · refine ⟨?_, ?_⟩
      · intro b hb hmem
        exact hb.2 (hVo.interior_eq.symm ▸ hK'V hmem)
      · simp only [W₁, mem_iInter, mem_preimage, mem_ofPred_eq, MapsTo, mem_singleton_iff,
          Homeomorph.coe_asContinuousMap, Homeomorph.refl_apply]
        intro a _ y hy
        exact hy ▸ hxC a
    · intro h ⟨hW₀, hW₁⟩ y hyK
      obtain ⟨a, has, hyC⟩ := mem_iUnion₂.1 (hs hyK)
      have hha : h a.val ∈ C a := (mem_iInter₂.1 hW₁ a has) rfl
      have hSconn : IsPreconnected (h.symm '' C a) :=
        (hCc a).isPreconnected.image h.symm h.symm.continuous.continuousOn
      have hS_no_fr : Disjoint (h.symm '' C a) (frontier V) := by
        rw [disjoint_left]
        rintro z ⟨w, hwC, rfl⟩ hzB
        have hmemK' : w ∈ K' := mem_iUnion₂.2 ⟨a, has, subset_closure hwC⟩
        have hnot := hW₀ hzB
        change h (h.symm w) ∉ K' at hnot
        rw [h.apply_symm_apply] at hnot
        exact hnot hmemK'
      have hS_sub : h.symm '' C a ⊆ V ∪ (closure V)ᶜ := by
        intro z hz
        by_cases hzcl : z ∈ closure V
        · left
          by_contra hzV
          exact disjoint_left.1 hS_no_fr hz ⟨hzcl, by rwa [hVo.interior_eq]⟩
        · exact Or.inr hzcl
      have hS_meet : ((h.symm '' C a) ∩ V).Nonempty :=
        ⟨a.val, ⟨h a.val, hha, h.symm_apply_apply a.val⟩, hKV a.property⟩
      have hS_in_V : h.symm '' C a ⊆ V := by
        intro z hz
        rcases hS_sub hz with hzV | hzout
        · exact hzV
        · exfalso
          have hsep := hSconn V (closure V)ᶜ hVo isClosed_closure.isOpen_compl hS_sub hS_meet
            ⟨z, hz, hzout⟩
          obtain ⟨w, _, hwV, hwout⟩ := hsep
          exact hwout (subset_closure hwV)
      exact hVcl_U (subset_closure (hS_in_V ⟨y, hyC, rfl⟩))
  have hsymm : Continuous (fun h : X ≃ₜ X ↦ h.symm) := by
    rw [continuous_induced_rng, ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hKc, U, hUo, rfl⟩
    rw [isOpen_iff_mem_nhds]
    intro h₀ hh₀
    have hsub' : h₀.symm '' K ⊆ U := image_subset_iff.2 hh₀
    obtain ⟨W, hWo, hreflW, hWmap⟩ :=
      hinv_refl (h₀.symm '' K) U (hKc.image h₀.symm.continuous) hUo hsub'
    have hpre_o : IsOpen ((fun h : X ≃ₜ X ↦ h.trans h₀.symm) ⁻¹' W) :=
      hWo.preimage (hcomp.comp (continuous_id.prodMk continuous_const))
    refine Filter.mem_of_superset (hpre_o.mem_nhds ?_) ?_
    · change h₀.trans h₀.symm ∈ W
      simpa [Homeomorph.self_trans_symm] using hreflW
    · intro h hh x hxK
      have h1 := hWmap (h.trans h₀.symm) hh ⟨x, hxK, rfl⟩
      change (h.trans h₀.symm).symm (h₀.symm x) ∈ U at h1
      simpa [Homeomorph.symm_trans_apply] using h1
  exact { continuous_comp := hcomp, continuous_symm := hsymm }

/-! ### 2. High-yield operator transfers -/

/-- `ClosedExtension X` is finite iff `X` is finite. -/
theorem closedExtension_finite_iff {X : Type u} :
    Finite (ClosedExtension X) ↔ Finite X := by
  let e : ClosedExtension X ≃ Option X :=
    { toFun := fun z ↦ ClosedExtension.rec none some z
      invFun := fun o ↦ Option.rec ClosedExtension.point ClosedExtension.some o
      left_inv := fun z ↦ by cases z <;> rfl
      right_inv := fun o ↦ by cases o <;> rfl }
  exact ⟨fun _ ↦ Finite.of_injective ClosedExtension.some ClosedExtension.some_injective,
    fun _ ↦ Finite.of_equiv (Option X) e.symm⟩

/-- `OpenExtension X` is finite iff `X` is finite. -/
theorem openExtension_finite_iff {X : Type u} :
    Finite (OpenExtension X) ↔ Finite X := by
  let e : OpenExtension X ≃ Option X :=
    { toFun := fun z ↦ OpenExtension.rec none some z
      invFun := fun o ↦ Option.rec OpenExtension.point OpenExtension.some o
      left_inv := fun z ↦ by cases z <;> rfl
      right_inv := fun o ↦ by cases o <;> rfl }
  exact ⟨fun _ ↦ Finite.of_injective OpenExtension.some OpenExtension.some_injective,
    fun _ ↦ Finite.of_equiv (Option X) e.symm⟩

/-- For any `X`, `CompactOpenHomeoGroup (ClosedExtension X) ↔ CompactOpenHomeoGroup X`. -/
theorem closedExtension_compactOpenHomeoGroup_iff {X : Type u} [TopologicalSpace X] :
    CompactOpenHomeoGroup (ClosedExtension X) ↔ CompactOpenHomeoGroup X := by
  let _ : TopologicalSpace (ClosedExtension X ≃ₜ ClosedExtension X) :=
    compactOpenHomeoTopology (ClosedExtension X)
  let _ : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  let e : (ClosedExtension X ≃ₜ ClosedExtension X) ≃ (X ≃ₜ X) := closedExtensionHomeoEquiv
  have he_apply : ∀ (h : ClosedExtension X ≃ₜ ClosedExtension X) (x : X),
      ClosedExtension.some (e h x) = h (ClosedExtension.some x) := fun h x ↦
    congrArg (fun k : ClosedExtension X ≃ₜ ClosedExtension X ↦ k (ClosedExtension.some x))
      (e.symm_apply_apply h)
  have hcont_to : Continuous e := by
    rw [continuous_induced_rng]
    change Continuous (fun h : ClosedExtension X ≃ₜ ClosedExtension X ↦ (e h).asContinuousMap)
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hKc, U, hUo, rfl⟩
    have hUo' : IsOpen (insert ClosedExtension.point (ClosedExtension.some '' U) :
        Set (ClosedExtension X)) := by
      refine ClosedExtension.isOpen_iff.2 ⟨?_, fun _ ↦ mem_insert _ _⟩
      have hpre : ClosedExtension.some ⁻¹'
          (insert ClosedExtension.point (ClosedExtension.some '' U) : Set (ClosedExtension X)) =
          U := by
        ext x
        simp only [mem_preimage, mem_insert_iff, mem_image, ClosedExtension.some_ne_point,
          false_or]
        exact ⟨fun ⟨a, ha, hax⟩ ↦ ClosedExtension.some_injective hax ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
      rwa [hpre]
    have heq : (fun h : ClosedExtension X ≃ₜ ClosedExtension X ↦ (e h).asContinuousMap) ⁻¹'
        {f : C(X, X) | MapsTo f K U} =
        Homeomorph.asContinuousMap ⁻¹'
          {g : C(ClosedExtension X, ClosedExtension X) |
            MapsTo g (ClosedExtension.some '' K)
              (insert ClosedExtension.point (ClosedExtension.some '' U))} := by
      ext h
      simp only [mem_preimage, mem_ofPred_eq, MapsTo, Homeomorph.coe_asContinuousMap]
      constructor
      · rintro hh _ ⟨x, hxK, rfl⟩
        right
        exact ⟨e h x, hh hxK, he_apply h x⟩
      · intro hh x hxK
        rcases hh ⟨x, hxK, rfl⟩ with hp | ⟨y, hyU, hy⟩
        · exact False.elim (ClosedExtension.some_ne_point (e h x) ((he_apply h x).trans hp))
        · exact ClosedExtension.some_injective ((he_apply h x).trans hy.symm) ▸ hyU
    rw [heq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo
      (hKc.image ClosedExtension.isClosedEmbedding_some.continuous) hUo').preimage
      continuous_induced_dom
  have hcont_inv : Continuous e.symm := by
    rw [continuous_induced_rng]
    change Continuous (fun f : X ≃ₜ X ↦ (e.symm f).asContinuousMap)
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hKc, U, hUo, rfl⟩
    by_cases hU : U = ∅
    · subst hU
      by_cases hK : K = ∅
      · subst hK
        have huniv : (fun f : X ≃ₜ X ↦ (e.symm f).asContinuousMap) ⁻¹'
            {g : C(ClosedExtension X, ClosedExtension X) | MapsTo g ∅ ∅} = univ := by
          ext f; simp [MapsTo]
        rw [huniv]; exact isOpen_univ
      · obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hK
        have hemp : (fun f : X ≃ₜ X ↦ (e.symm f).asContinuousMap) ⁻¹'
            {g : C(ClosedExtension X, ClosedExtension X) | MapsTo g K ∅} = ∅ := by
          ext f
          simp only [mem_preimage, mem_ofPred_eq, MapsTo, mem_empty_iff_false, iff_false,
            not_forall]
          exact ⟨z, hz, fun h ↦ h⟩
        rw [hemp]; exact isOpen_empty
    · have hU_ne : U.Nonempty := Set.nonempty_iff_ne_empty.2 hU
      obtain ⟨hU₀o, hptU⟩ := ClosedExtension.isOpen_iff.1 hUo
      have hpt : ClosedExtension.point ∈ U := hptU hU_ne
      have hK₀c : IsCompact (ClosedExtension.some ⁻¹' K) :=
        ClosedExtension.isClosedEmbedding_some.isCompact_preimage hKc
      have heq : (fun f : X ≃ₜ X ↦ (e.symm f).asContinuousMap) ⁻¹'
          {g : C(ClosedExtension X, ClosedExtension X) | MapsTo g K U} =
          Homeomorph.asContinuousMap ⁻¹'
            {f : C(X, X) | MapsTo f (ClosedExtension.some ⁻¹' K) (ClosedExtension.some ⁻¹' U)} := by
        ext f
        simp only [mem_preimage, mem_ofPred_eq, MapsTo, Homeomorph.coe_asContinuousMap]
        constructor
        · intro hf x hx
          exact hf hx
        · intro hf z hz
          cases z with
          | point => exact hpt
          | coe x => exact hf hz
      rw [heq]
      exact (ContinuousMap.isOpen_setOfPred_mapsTo hK₀c hU₀o).preimage continuous_induced_dom
  have he_trans : ∀ a b : ClosedExtension X ≃ₜ ClosedExtension X,
      e (a.trans b) = (e a).trans (e b) := fun a b ↦ by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change a.trans b = closedExtensionLift ((e a).trans (e b))
    rw [closedExtensionLift_trans]
    exact congrArg₂ Homeomorph.trans (e.symm_apply_apply a).symm (e.symm_apply_apply b).symm
  have he_symm_op : ∀ a : ClosedExtension X ≃ₜ ClosedExtension X,
      e a.symm = (e a).symm := fun a ↦ by
    ext x
    apply ClosedExtension.some_injective
    rw [he_apply]
    have h1 := he_apply a ((e a).symm x)
    rw [Homeomorph.apply_symm_apply] at h1
    exact a.symm_apply_eq.2 h1
  constructor
  · intro hco
    refine ⟨?_, ?_⟩
    · have h1 : (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ p.1.trans p.2) =
          e ∘ (fun q : (ClosedExtension X ≃ₜ ClosedExtension X) ×
            (ClosedExtension X ≃ₜ ClosedExtension X) ↦ q.1.trans q.2) ∘
            (fun p ↦ (e.symm p.1, e.symm p.2)) := by
        ext ⟨a, b⟩ x; simp [he_trans]
      rw [h1]
      exact hcont_to.comp (hco.continuous_comp.comp
        ((hcont_inv.comp continuous_fst).prodMk (hcont_inv.comp continuous_snd)))
    · have h1 : (fun f : X ≃ₜ X ↦ f.symm) = e ∘ (fun g ↦ g.symm) ∘ e.symm := by
        ext f x; simp [he_symm_op]
      rw [h1]
      exact hcont_to.comp (hco.continuous_symm.comp hcont_inv)
  · intro hco
    refine ⟨?_, ?_⟩
    · have h1 : (fun q : (ClosedExtension X ≃ₜ ClosedExtension X) ×
          (ClosedExtension X ≃ₜ ClosedExtension X) ↦ q.1.trans q.2) =
          e.symm ∘ (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ p.1.trans p.2) ∘
            (fun q ↦ (e q.1, e q.2)) := by
        ext ⟨a, b⟩ z
        simp only [comp_apply, ← he_trans, Equiv.symm_apply_apply]
      rw [h1]
      exact hcont_inv.comp (hco.continuous_comp.comp
        ((hcont_to.comp continuous_fst).prodMk (hcont_to.comp continuous_snd)))
    · have h1 : (fun g : ClosedExtension X ≃ₜ ClosedExtension X ↦ g.symm) =
          e.symm ∘ (fun f ↦ f.symm) ∘ e := by
        ext g z
        simp only [comp_apply, ← he_symm_op, Equiv.symm_apply_apply]
      rw [h1]
      exact hcont_inv.comp (hco.continuous_symm.comp hcont_to)

/-- For any `X`, `CompactOpenHomeoGroup (OpenExtension X) ↔ CompactOpenHomeoGroup X`. -/
theorem openExtension_compactOpenHomeoGroup_iff {X : Type u} [TopologicalSpace X] :
    CompactOpenHomeoGroup (OpenExtension X) ↔ CompactOpenHomeoGroup X := by
  let _ : TopologicalSpace (OpenExtension X ≃ₜ OpenExtension X) :=
    compactOpenHomeoTopology (OpenExtension X)
  let _ : TopologicalSpace (X ≃ₜ X) := compactOpenHomeoTopology X
  let e : (OpenExtension X ≃ₜ OpenExtension X) ≃ (X ≃ₜ X) := openExtensionHomeoEquiv
  have he_apply : ∀ (h : OpenExtension X ≃ₜ OpenExtension X) (x : X),
      OpenExtension.some (e h x) = h (OpenExtension.some x) := fun h x ↦
    congrArg (fun k : OpenExtension X ≃ₜ OpenExtension X ↦ k (OpenExtension.some x))
      (e.symm_apply_apply h)
  have hcont_to : Continuous e := by
    rw [continuous_induced_rng]
    change Continuous (fun h : OpenExtension X ≃ₜ OpenExtension X ↦ (e h).asContinuousMap)
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hKc, U, hUo, rfl⟩
    have hUo' : IsOpen (OpenExtension.some '' U : Set (OpenExtension X)) :=
      OpenExtension.isOpenEmbedding_some.isOpenMap U hUo
    have heq : (fun h : OpenExtension X ≃ₜ OpenExtension X ↦ (e h).asContinuousMap) ⁻¹'
        {f : C(X, X) | MapsTo f K U} =
        Homeomorph.asContinuousMap ⁻¹'
          {g : C(OpenExtension X, OpenExtension X) |
            MapsTo g (OpenExtension.some '' K) (OpenExtension.some '' U)} := by
      ext h
      simp only [mem_preimage, mem_ofPred_eq, MapsTo, Homeomorph.coe_asContinuousMap]
      constructor
      · rintro hh _ ⟨x, hxK, rfl⟩
        exact ⟨e h x, hh hxK, he_apply h x⟩
      · intro hh x hxK
        obtain ⟨y, hyU, hy⟩ := hh ⟨x, hxK, rfl⟩
        exact OpenExtension.some_injective ((he_apply h x).trans hy.symm) ▸ hyU
    rw [heq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo
      (hKc.image OpenExtension.isOpenEmbedding_some.continuous) hUo').preimage
      continuous_induced_dom
  have hcont_inv : Continuous e.symm := by
    rw [continuous_induced_rng]
    change Continuous (fun f : X ≃ₜ X ↦ (e.symm f).asContinuousMap)
    rw [ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hKc, U, hUo, rfl⟩
    by_cases hptU : OpenExtension.point ∈ U
    · have hunivU : U = univ := (OpenExtension.isOpen_iff.1 hUo).2 hptU
      subst hunivU
      have huniv : (fun f : X ≃ₜ X ↦ (e.symm f).asContinuousMap) ⁻¹'
          {g : C(OpenExtension X, OpenExtension X) | MapsTo g K univ} = univ := by
        ext f; simp [MapsTo]
      rw [huniv]; exact isOpen_univ
    · by_cases hptK : OpenExtension.point ∈ K
      · have hemp : (fun f : X ≃ₜ X ↦ (e.symm f).asContinuousMap) ⁻¹'
            {g : C(OpenExtension X, OpenExtension X) | MapsTo g K U} = ∅ := by
          ext f
          simp only [mem_preimage, mem_ofPred_eq, MapsTo, mem_empty_iff_false, iff_false,
            not_forall]
          exact ⟨OpenExtension.point, hptK, fun hmem ↦ hptU hmem⟩
        rw [hemp]; exact isOpen_empty
      · have hKsub : K = OpenExtension.some '' (OpenExtension.some ⁻¹' K) := by
          ext z
          cases z with
          | point => simp [hptK]
          | coe x => simp [OpenExtension.some_injective.eq_iff]
        have hK₀c : IsCompact (OpenExtension.some ⁻¹' K) := by
          have hKc' : IsCompact (OpenExtension.some '' (OpenExtension.some ⁻¹' K)) := hKsub ▸ hKc
          exact OpenExtension.isOpenEmbedding_some.isInducing.isCompact_iff.2 hKc'
        have hU₀o : IsOpen (OpenExtension.some ⁻¹' U) := (OpenExtension.isOpen_iff.1 hUo).1
        have heq : (fun f : X ≃ₜ X ↦ (e.symm f).asContinuousMap) ⁻¹'
            {g : C(OpenExtension X, OpenExtension X) | MapsTo g K U} =
            Homeomorph.asContinuousMap ⁻¹'
              {f : C(X, X) | MapsTo f (OpenExtension.some ⁻¹' K) (OpenExtension.some ⁻¹' U)} := by
          ext f
          simp only [mem_preimage, mem_ofPred_eq, MapsTo, Homeomorph.coe_asContinuousMap]
          constructor
          · intro hf x hx
            exact hf hx
          · intro hf z hz
            cases z with
            | point => exact False.elim (hptK hz)
            | coe x => exact hf hz
        rw [heq]
        exact (ContinuousMap.isOpen_setOfPred_mapsTo hK₀c hU₀o).preimage continuous_induced_dom
  have he_trans : ∀ a b : OpenExtension X ≃ₜ OpenExtension X,
      e (a.trans b) = (e a).trans (e b) := fun a b ↦ by
    apply e.symm.injective
    rw [e.symm_apply_apply]
    change a.trans b = openExtensionLift ((e a).trans (e b))
    rw [openExtensionLift_trans]
    exact congrArg₂ Homeomorph.trans (e.symm_apply_apply a).symm (e.symm_apply_apply b).symm
  have he_symm_op : ∀ a : OpenExtension X ≃ₜ OpenExtension X, e a.symm = (e a).symm := fun a ↦ by
    ext x
    apply OpenExtension.some_injective
    rw [he_apply]
    have h1 := he_apply a ((e a).symm x)
    rw [Homeomorph.apply_symm_apply] at h1
    exact a.symm_apply_eq.2 h1
  constructor
  · intro hco
    refine ⟨?_, ?_⟩
    · have h1 : (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ p.1.trans p.2) =
          e ∘ (fun q : (OpenExtension X ≃ₜ OpenExtension X) ×
            (OpenExtension X ≃ₜ OpenExtension X) ↦ q.1.trans q.2) ∘
            (fun p ↦ (e.symm p.1, e.symm p.2)) := by
        ext ⟨a, b⟩ x; simp [he_trans]
      rw [h1]
      exact hcont_to.comp (hco.continuous_comp.comp
        ((hcont_inv.comp continuous_fst).prodMk (hcont_inv.comp continuous_snd)))
    · have h1 : (fun f : X ≃ₜ X ↦ f.symm) = e ∘ (fun g ↦ g.symm) ∘ e.symm := by
        ext f x; simp [he_symm_op]
      rw [h1]
      exact hcont_to.comp (hco.continuous_symm.comp hcont_inv)
  · intro hco
    refine ⟨?_, ?_⟩
    · have h1 : (fun q : (OpenExtension X ≃ₜ OpenExtension X) ×
          (OpenExtension X ≃ₜ OpenExtension X) ↦ q.1.trans q.2) =
          e.symm ∘ (fun p : (X ≃ₜ X) × (X ≃ₜ X) ↦ p.1.trans p.2) ∘
            (fun q ↦ (e q.1, e q.2)) := by
        ext ⟨a, b⟩ z
        simp only [comp_apply, ← he_trans, Equiv.symm_apply_apply]
      rw [h1]
      exact hcont_inv.comp (hco.continuous_comp.comp
        ((hcont_to.comp continuous_fst).prodMk (hcont_to.comp continuous_snd)))
    · have h1 : (fun g : OpenExtension X ≃ₜ OpenExtension X ↦ g.symm) =
          e.symm ∘ (fun f ↦ f.symm) ∘ e := by
        ext g z
        simp only [comp_apply, ← he_symm_op, Equiv.symm_apply_apply]
      rw [h1]
      exact hcont_inv.comp (hco.continuous_symm.comp hcont_to)

/-- The closed extension of any nonempty space is not countable dense homogeneous. -/
theorem closedExtension_not_cdh {X : Type u} [TopologicalSpace X] [Nonempty X] :
    ¬CountableDenseHomogeneousSpace (ClosedExtension X) := by
  intro hcdh
  obtain ⟨x⟩ := ‹Nonempty X›
  have hD₁d : Dense ({ClosedExtension.point} : Set (ClosedExtension X)) := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    exact ⟨ClosedExtension.point, (ClosedExtension.isOpen_iff.1 hUo).2 hUne, rfl⟩
  let D₂ : Set (ClosedExtension X) := {ClosedExtension.point, ClosedExtension.some x}
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out {ClosedExtension.point} D₂
    (Set.countable_singleton _) hD₁d
    ((Set.countable_singleton _).insert _)
    (hD₁d.mono fun z hz ↦ Or.inl hz)
  have hm1 : ClosedExtension.point ∈ h '' {ClosedExtension.point} := hh.symm ▸ Or.inl rfl
  have hm2 : ClosedExtension.some x ∈ h '' {ClosedExtension.point} := hh.symm ▸ Or.inr rfl
  obtain ⟨_, rfl, h1⟩ := hm1
  obtain ⟨_, rfl, h2⟩ := hm2
  exact ClosedExtension.point_ne_some x (h1.symm.trans h2)

/-- The open extension of any nonempty separable space is not countable dense homogeneous. -/
theorem openExtension_not_cdh {X : Type u} [TopologicalSpace X] [SeparableSpace X] [Nonempty X] :
    ¬CountableDenseHomogeneousSpace (OpenExtension X) := by
  intro hcdh
  obtain ⟨D₀, hD₀c, hD₀d⟩ := SeparableSpace.exists_countable_dense (α := X)
  let D₁ : Set (OpenExtension X) := OpenExtension.some '' D₀
  let D₂ : Set (OpenExtension X) := insert OpenExtension.point D₁
  have hD₁d : Dense D₁ := by
    rw [dense_iff_inter_open]
    intro U hUo hUne
    by_cases hpt : OpenExtension.point ∈ U
    · have huniv : U = univ := (OpenExtension.isOpen_iff.1 hUo).2 hpt
      obtain ⟨x⟩ := ‹Nonempty X›
      obtain ⟨y, _, hyD₀⟩ := dense_iff_inter_open.1 hD₀d univ isOpen_univ ⟨x, mem_univ x⟩
      exact ⟨OpenExtension.some y, huniv ▸ mem_univ _, ⟨y, hyD₀, rfl⟩⟩
    · have hU₀ne : (OpenExtension.some ⁻¹' U).Nonempty := by
        obtain ⟨z, hz⟩ := hUne
        cases z with
        | point => exact False.elim (hpt hz)
        | coe x => exact ⟨x, hz⟩
      obtain ⟨x, hxU₀, hxD₀⟩ := dense_iff_inter_open.1 hD₀d (OpenExtension.some ⁻¹' U)
        (OpenExtension.isOpen_iff.1 hUo).1 hU₀ne
      exact ⟨OpenExtension.some x, hxU₀, ⟨x, hxD₀, rfl⟩⟩
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D₁ D₂
    (hD₀c.image _) hD₁d ((hD₀c.image _).insert _) (hD₁d.mono (subset_insert _ _))
  have hmem : (OpenExtension.point : OpenExtension X) ∈ h '' D₁ := hh.symm ▸ mem_insert _ _
  obtain ⟨z, ⟨x, _, rfl⟩, hz⟩ := hmem
  have hfix := openExtension_fixes_point h
  exact OpenExtension.some_ne_point x (h.injective (hz.trans hfix.symm))

/-- Strongly locally homogeneous spaces are closed under disjoint sums. -/
theorem sum_slh {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [StronglyLocallyHomogeneousSpace X] [StronglyLocallyHomogeneousSpace Y] :
    StronglyLocallyHomogeneousSpace (X ⊕ Y) := by
  refine ⟨fun z W hWo hzW ↦ ?_⟩
  cases z with
  | inl x =>
    obtain ⟨U, hUo, hxU, hUW, hact⟩ :=
      StronglyLocallyHomogeneousSpace.out x (Sum.inl ⁻¹' W) (hWo.preimage continuous_inl) hzW
    refine ⟨Sum.inl '' U, IsOpenEmbedding.inl.isOpenMap U hUo, ⟨x, hxU, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨a, haU, rfl⟩; exact hUW haU
    · rintro _ ⟨a, haU, rfl⟩ _ ⟨b, hbU, rfl⟩
      obtain ⟨f, hfa, hsupp⟩ := hact a haU b hbU
      refine ⟨Homeomorph.sumCongr f (Homeomorph.refl Y), congrArg Sum.inl hfa, fun w hw ↦ ?_⟩
      cases w with
      | inl c =>
        have hcU : c ∉ U := fun hc ↦ hw ⟨c, hc, rfl⟩
        exact congrArg Sum.inl (hsupp c hcU)
      | inr d => rfl
  | inr y =>
    obtain ⟨U, hUo, hyU, hUW, hact⟩ :=
      StronglyLocallyHomogeneousSpace.out y (Sum.inr ⁻¹' W) (hWo.preimage continuous_inr) hzW
    refine ⟨Sum.inr '' U, IsOpenEmbedding.inr.isOpenMap U hUo, ⟨y, hyU, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨a, haU, rfl⟩; exact hUW haU
    · rintro _ ⟨a, haU, rfl⟩ _ ⟨b, hbU, rfl⟩
      obtain ⟨g, hga, hsupp⟩ := hact a haU b hbU
      refine ⟨Homeomorph.sumCongr (Homeomorph.refl X) g, congrArg Sum.inr hga, fun w hw ↦ ?_⟩
      cases w with
      | inl c => rfl
      | inr d =>
        have hdU : d ∉ U := fun hd ↦ hw ⟨d, hd, rfl⟩
        exact congrArg Sum.inr (hsupp d hdU)

/-- If `X` is homogeneous but not uniquely homogeneous and `Y` is nonempty, then `X × Y` is not
uniquely homogeneous. -/
theorem prod_not_uniquelyHomogeneous_left {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [HomogeneousSpace X] [Nonempty Y]
    (h : ¬UniquelyHomogeneousSpace X) : ¬UniquelyHomogeneousSpace (X × Y) := by
  intro huh
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hex : ∃ (x : X) (f : X ≃ₜ X), f x = x ∧ f ≠ Homeomorph.refl X := by
    by_contra hno
    push Not at hno
    apply h
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨f, hfa⟩ := HomogeneousSpace.out a b
    refine ⟨f, hfa, fun g hga ↦ ?_⟩
    have hfix : (f.trans g.symm) a = a := by
      change g.symm (f a) = a
      rw [hfa, ← hga, g.symm_apply_apply]
    have heq := hno a (f.trans g.symm) hfix
    ext z
    have hz : g.symm (f z) = z := congrArg (fun k : X ≃ₜ X ↦ k z) heq
    exact (g.symm_apply_eq.1 hz).symm
  obtain ⟨x, f, hfx, hfne⟩ := hex
  have hne_prod : f.prodCongr (Homeomorph.refl Y) ≠ Homeomorph.refl (X × Y) := fun heq ↦ by
    apply hfne
    ext z
    exact congrArg Prod.fst (congrArg (fun k : (X × Y) ≃ₜ (X × Y) ↦ k (z, y₀)) heq)
  obtain ⟨_, _, huniq⟩ := UniquelyHomogeneousSpace.out (x, y₀) (x, y₀)
  have h1 := huniq (f.prodCongr (Homeomorph.refl Y)) (by simp [hfx])
  have h2 := huniq (Homeomorph.refl (X × Y)) rfl
  exact hne_prod (h1.trans h2.symm)

/-- Symmetric version of `prod_not_uniquelyHomogeneous_left`. -/
theorem prod_not_uniquelyHomogeneous_right {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [HomogeneousSpace Y]
    (h : ¬UniquelyHomogeneousSpace Y) : ¬UniquelyHomogeneousSpace (X × Y) := by
  rw [Homeomorph.uniquelyHomogeneousSpace_iff (Homeomorph.prodComm X Y)]
  exact prod_not_uniquelyHomogeneous_left h

/-- The product of a discrete space with a strongly locally homogeneous space is strongly locally
homogeneous. -/
theorem prod_slh_of_discrete_left {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology X] [StronglyLocallyHomogeneousSpace Y] :
    StronglyLocallyHomogeneousSpace (X × Y) := by
  classical
  refine ⟨fun ⟨x, y⟩ W hWo hxyW ↦ ?_⟩
  let Wy : Set Y := {b | (x, b) ∈ W}
  have hWyo : IsOpen Wy := hWo.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨U, hUo, hyU, hUW, hact⟩ := StronglyLocallyHomogeneousSpace.out y Wy hWyo hxyW
  refine ⟨{x} ×ˢ U, (isOpen_discrete _).prod hUo, ⟨rfl, hyU⟩, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hbU⟩
    rw [mem_singleton_iff] at ha
    dsimp only at ha hbU
    subst a
    exact hUW hbU
  · rintro ⟨a₁, a⟩ ⟨ha₁, haU⟩ ⟨b₁, b⟩ ⟨hb₁, hbU⟩
    rw [mem_singleton_iff] at ha₁ hb₁
    dsimp only at ha₁ haU hb₁ hbU
    subst a₁
    subst b₁
    obtain ⟨g, hga, hsupp⟩ := hact a haU b hbU
    let f : (X × Y) ≃ₜ (X × Y) :=
      { toEquiv :=
          { toFun := fun p ↦ if p.1 = x then (p.1, g p.2) else p
            invFun := fun p ↦ if p.1 = x then (p.1, g.symm p.2) else p
            left_inv := fun ⟨a', b'⟩ ↦ by by_cases ha : a' = x <;> simp [ha]
            right_inv := fun ⟨a', b'⟩ ↦ by by_cases ha : a' = x <;> simp [ha] }
        continuous_toFun := by
          rw [continuous_def]
          intro V hVo
          have heq : (fun p : X × Y ↦ if p.1 = x then (p.1, g p.2) else p) ⁻¹' V =
              (({x} ×ˢ (univ : Set Y)) ∩ ((fun p : X × Y ↦ (p.1, g p.2)) ⁻¹' V)) ∪
                (({x}ᶜ ×ˢ (univ : Set Y)) ∩ V) := by
            ext ⟨a', b'⟩
            by_cases ha : a' = x <;> simp [ha]
          rw [heq]
          exact (((isOpen_discrete _).prod isOpen_univ).inter
            (hVo.preimage (continuous_fst.prodMk (g.continuous.comp continuous_snd)))).union
            (((isOpen_discrete _).prod isOpen_univ).inter hVo)
        continuous_invFun := by
          rw [continuous_def]
          intro V hVo
          have heq : (fun p : X × Y ↦ if p.1 = x then (p.1, g.symm p.2) else p) ⁻¹' V =
              (({x} ×ˢ (univ : Set Y)) ∩ ((fun p : X × Y ↦ (p.1, g.symm p.2)) ⁻¹' V)) ∪
                (({x}ᶜ ×ˢ (univ : Set Y)) ∩ V) := by
            ext ⟨a', b'⟩
            by_cases ha : a' = x <;> simp [ha]
          rw [heq]
          exact (((isOpen_discrete _).prod isOpen_univ).inter
            (hVo.preimage (continuous_fst.prodMk (g.symm.continuous.comp continuous_snd)))).union
            (((isOpen_discrete _).prod isOpen_univ).inter hVo) }
    refine ⟨f, ?_, fun ⟨a', b'⟩ hab ↦ ?_⟩
    · change (if x = x then (x, g a) else (x, a)) = (x, b)
      simp [hga]
    · change (if a' = x then (a', g b') else (a', b')) = (a', b')
      by_cases ha : a' = x
      · subst ha
        have hbU : b' ∉ U := fun hb ↦ hab ⟨rfl, hb⟩
        simp [hsupp b' hbU]
      · simp [ha]

/-- Symmetric version of `prod_slh_of_discrete_left`. -/
theorem prod_slh_of_discrete_right {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [StronglyLocallyHomogeneousSpace X] [DiscreteTopology Y] :
    StronglyLocallyHomogeneousSpace (X × Y) := by
  rw [Homeomorph.stronglyLocallyHomogeneousSpace_iff (Homeomorph.prodComm X Y)]
  exact prod_slh_of_discrete_left

/-- If `X` is discrete and `Y` has no isolated points, then every autohomeomorphism of `X ⊕ Y`
preserves `range Sum.inl` (the set of isolated points). -/
theorem sum_preserves_inl_of_discrete_noIso {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology X] (hno : ¬HasIsolatedPoint Y) :
    ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl := by
  have hmap : ∀ (h : (X ⊕ Y) ≃ₜ (X ⊕ Y)) (x : X), h (Sum.inl x) ∈ range Sum.inl := fun h x ↦ by
    cases hx : h (Sum.inl x) with
    | inl x' => exact ⟨x', rfl⟩
    | inr y =>
      exfalso
      apply hno
      refine ⟨y, ?_⟩
      have hsing : IsOpen ({Sum.inl x} : Set (X ⊕ Y)) := by
        have : ({Sum.inl x} : Set (X ⊕ Y)) = Sum.inl '' {x} := by ext z; cases z <;> simp
        rw [this]
        exact IsOpenEmbedding.inl.isOpenMap _ (isOpen_discrete _)
      have himg : IsOpen ({Sum.inr y} : Set (X ⊕ Y)) := by
        have : ({Sum.inr y} : Set (X ⊕ Y)) = h '' {Sum.inl x} := by
          ext z
          simp only [mem_singleton_iff, mem_image, exists_eq_left]
          rw [hx]
          exact eq_comm
        rw [this]
        exact h.isOpenMap _ hsing
      have hpre : ({y} : Set Y) = (Sum.inr : Y → X ⊕ Y) ⁻¹' {Sum.inr y} := by ext b; simp
      rw [hpre]
      exact himg.preimage continuous_inr
  intro h
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact hmap h x
  · rintro ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ := hmap h.symm x
    exact ⟨Sum.inl x', ⟨x', rfl⟩, by rw [hx', h.apply_symm_apply]⟩

/-- Symmetric version: if `X` has no isolated points and `Y` is discrete, then every
autohomeomorphism of `X ⊕ Y` preserves `range Sum.inl`. -/
theorem sum_preserves_inl_of_noIso_discrete {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hno : ¬HasIsolatedPoint X) [DiscreteTopology Y] :
    ∀ h : (X ⊕ Y) ≃ₜ (X ⊕ Y), h '' range Sum.inl = range Sum.inl := by
  let sw : (X ⊕ Y) ≃ₜ (Y ⊕ X) := Homeomorph.sumComm X Y
  have hmap : ∀ (k : (X ⊕ Y) ≃ₜ (X ⊕ Y)) (y : Y), k (Sum.inr y) ∈ range Sum.inr := fun k y ↦ by
    have h1 := sum_preserves_inl_of_discrete_noIso hno (sw.symm.trans (k.trans sw))
    have hm : (sw.symm.trans (k.trans sw)) (Sum.inl y) ∈ range (Sum.inl : Y → Y ⊕ X) := by
      rw [← h1]
      exact ⟨Sum.inl y, ⟨y, rfl⟩, rfl⟩
    obtain ⟨y', hy'⟩ := hm
    have h2 : k (Sum.inr y) = Sum.inr y' := by
      have := congrArg sw.symm hy'
      simpa [sw] using this.symm
    exact ⟨y', h2.symm⟩
  intro h
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    cases hx : h (Sum.inl x) with
    | inl x' => exact ⟨x', rfl⟩
    | inr y =>
      exfalso
      obtain ⟨y', hy'⟩ := hmap h.symm y
      have h1 : h.symm (Sum.inr y) = Sum.inl x := h.symm_apply_eq.2 hx.symm
      rw [h1] at hy'
      exact Sum.inr_ne_inl hy'
  · rintro ⟨x, rfl⟩
    cases hx : h.symm (Sum.inl x) with
    | inl x' => exact ⟨Sum.inl x', ⟨x', rfl⟩, by rw [← hx, h.apply_symm_apply]⟩
    | inr y =>
      exfalso
      obtain ⟨y', hy'⟩ := hmap h y
      have h1 : h (Sum.inr y) = Sum.inl x := by rw [← hx, h.apply_symm_apply]
      rw [h1] at hy'
      exact Sum.inr_ne_inl hy'

/-! ### 3. Landmark space evaluations -/

/-- Baire space `ℕ → ℕ` has an infinite-order autohomeomorphism (shifting coordinate 0 via
`ℕ ≃ ℤ`), so its homeomorphism group is not torsion. -/
theorem baire_not_torsion : ¬TorsionHomeomorphismGroup (ℕ → ℕ) := by
  intro htor
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  let shift0 : ℕ ≃ ℕ := e.trans ((Equiv.addRight (1 : ℤ)).trans e.symm)
  let h : (ℕ → ℕ) ≃ₜ (ℕ → ℕ) :=
    { toEquiv :=
        { toFun := fun f n ↦ if n = 0 then shift0 (f 0) else f n
          invFun := fun f n ↦ if n = 0 then shift0.symm (f 0) else f n
          left_inv := fun f ↦ by ext n; by_cases hn : n = 0 <;> simp [hn]
          right_inv := fun f ↦ by ext n; by_cases hn : n = 0 <;> simp [hn] }
      continuous_toFun := continuous_pi fun n ↦ by
        by_cases hn : n = 0
        · subst hn
          simp only [↓reduceIte]
          exact (continuous_of_discreteTopology (f := shift0)).comp (continuous_apply 0)
        · simpa only [hn, ↓reduceIte] using continuous_apply n
      continuous_invFun := continuous_pi fun n ↦ by
        by_cases hn : n = 0
        · subst hn
          simp only [↓reduceIte]
          exact (continuous_of_discreteTopology (f := shift0.symm)).comp (continuous_apply 0)
        · simpa only [hn, ↓reduceIte] using continuous_apply n }
  obtain ⟨k, hk, hiter⟩ := TorsionHomeomorphismGroup.out h
  let f₀ : ℕ → ℕ := fun _ ↦ e.symm 0
  have hpow : ∀ m : ℕ, e (((h : (ℕ → ℕ) → (ℕ → ℕ))^[m] f₀) 0) = (m : ℤ) := by
    intro m
    induction m with
    | zero => simp [f₀]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change e (shift0 (((h : _)^[m] f₀) 0)) = (m + 1 : ℕ)
      simp only [shift0, Equiv.trans_apply, Equiv.coe_addRight, Equiv.apply_symm_apply, ih]
      push_cast
      rfl
  have h0 := congrArg (fun g : ℕ → ℕ ↦ e (g 0)) (congrFun hiter f₀)
  rw [hpow k] at h0
  simp only [id_eq, f₀, Equiv.apply_symm_apply] at h0
  omega

/-- Cantor space `ℕ → Bool` has an infinite-order shift autohomeomorphism (shifting coordinates via
`ℕ ≃ ℤ`), so its homeomorphism group is not torsion. -/
theorem cantor_not_torsion : ¬TorsionHomeomorphismGroup (ℕ → Bool) := by
  intro htor
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  let σ : ℕ ≃ ℕ := e.trans ((Equiv.addRight (1 : ℤ)).trans e.symm)
  let h : (ℕ → Bool) ≃ₜ (ℕ → Bool) :=
    { toEquiv :=
        { toFun := fun f n ↦ f (σ.symm n)
          invFun := fun f n ↦ f (σ n)
          left_inv := fun f ↦ by ext n; simp
          right_inv := fun f ↦ by ext n; simp }
      continuous_toFun := continuous_pi fun n ↦ continuous_apply (σ.symm n)
      continuous_invFun := continuous_pi fun n ↦ continuous_apply (σ n) }
  obtain ⟨k, hk, hiter⟩ := TorsionHomeomorphismGroup.out h
  let x₀ : ℕ → Bool := fun n ↦ decide (e n = 0)
  have hpow : ∀ (m : ℕ) (n : ℕ), ((h : (ℕ → Bool) → (ℕ → Bool))^[m] x₀) n =
      decide (e n = (m : ℤ)) := by
    intro m
    induction m with
    | zero => intro n; simp [x₀]
    | succ m ih =>
      intro n
      rw [Function.iterate_succ_apply']
      change ((h : _)^[m] x₀) (σ.symm n) = decide (e n = (m + 1 : ℕ))
      rw [ih (σ.symm n)]
      have hsymm : e (σ.symm n) = e n - 1 := by
        simp [σ, sub_eq_add_neg]
      rw [hsymm]
      simp only [decide_eq_decide]
      omega
  have h0 := congrFun (congrFun hiter x₀) (e.symm 0)
  rw [hpow k (e.symm 0)] at h0
  simp only [id_eq, x₀, Equiv.apply_symm_apply, decide_true] at h0
  have h1 : (0 : ℤ) = (k : ℤ) := of_decide_eq_true h0
  omega

/-- The discrete real line `WithDiscreteTopology ℝ` admits a topological group structure. -/
theorem discreteReals_admitsGroup : AdmitsTopologicalGroupStructure (WithDiscreteTopology ℝ) := by
  let e : WithDiscreteTopology ℝ ≃ Multiplicative ℝ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (WithTopology.ofTopology x)
      invFun := fun y ↦ WithTopology.toTopology ⊥ (Multiplicative.toAdd y)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Group (WithDiscreteTopology ℝ) := e.group
  exact ⟨inferInstance,
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }⟩

/-- The dyadic solenoid is not uniquely homogeneous: group inversion `g ↦ g⁻¹` fixes the identity
element and does not fix an element of infinite order. -/
theorem dyadicSolenoid_not_uniquelyHomogeneous :
    ¬UniquelyHomogeneousSpace DyadicSolenoid.Space := by
  intro huh
  let invH : DyadicSolenoid.Space ≃ₜ DyadicSolenoid.Space := Homeomorph.inv DyadicSolenoid.Space
  have hfix : invH 1 = 1 := inv_one
  obtain ⟨_, _, huniq⟩ := UniquelyHomogeneousSpace.out (1 : DyadicSolenoid.Space) 1
  have heq : invH = Homeomorph.refl DyadicSolenoid.Space :=
    (huniq invH hfix).trans (huniq (Homeomorph.refl _) rfl).symm
  let g : DyadicSolenoid.Space :=
    ⟨fun n ↦ Circle.exp (Real.pi / (2 : ℝ) ^ (n + 1)), fun n ↦ by
      change (Circle.exp (Real.pi / (2 : ℝ) ^ (n + 2))) ^ 2 =
        Circle.exp (Real.pi / (2 : ℝ) ^ (n + 1))
      rw [sq, ← Circle.exp_add]
      congr 1
      have h2 : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by ring
      rw [h2]
      ring⟩
  have hinv_eq : invH g = g := congrArg (fun f : DyadicSolenoid.Space ≃ₜ DyadicSolenoid.Space ↦ f g)
    heq
  have h0 : ((g⁻¹ : DyadicSolenoid.Space).val 0 : ℂ) = (g.val 0 : ℂ) :=
    congrArg (fun x : DyadicSolenoid.Space ↦ (x.val 0 : ℂ)) hinv_eq
  have hg0 : (g.val 0 : ℂ) = Complex.I := by
    change Complex.exp (((Real.pi / (2 : ℝ) ^ (0 + 1) : ℝ) : ℂ) * Complex.I) = Complex.I
    norm_num [Complex.exp_pi_div_two_mul_I]
  have hginv0 : ((g⁻¹ : DyadicSolenoid.Space).val 0 : ℂ) = -Complex.I := by
    change ((g.val 0)⁻¹ : ℂ) = -Complex.I
    rw [hg0, Complex.inv_I]
  rw [hginv0, hg0] at h0
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination -h0
  have : Complex.I = 0 := (mul_eq_zero.1 h2I).resolve_left two_ne_zero
  exact Complex.I_ne_zero this

/-! ### 4. Piecewise-linear 2D bump homeomorphisms and SLH for `ℝ²` and `S²` -/

/-- Piecewise-linear 1D homeomorphism of `ℝ` supported on `[-a, a]` sending `0 ↦ c` (for `|c| < a`),
continuous jointly in `(c, x)`. -/
private def plBump1D (a : ℝ) (c x : ℝ) : ℝ :=
  if x ≤ -a then x
  else if x ≤ 0 then c + ((a + c) / a) * x
  else if x ≤ a then c + ((a - c) / a) * x
  else x

/-- Inverse of `plBump1D a c`: sends `c ↦ 0` and fixes `(-a, a)ᶜ`. -/
private def plBump1DInv (a : ℝ) (c y : ℝ) : ℝ :=
  if y ≤ -a then y
  else if y ≤ c then (a / (a + c)) * (y - c)
  else if y ≤ a then (a / (a - c)) * (y - c)
  else y

private theorem plBump1D_left_inv {a c : ℝ} (ha : 0 < a) (hc : |c| < a) (x : ℝ) :
    plBump1DInv a c (plBump1D a c x) = x := by
  have hc1 : -a < c := (abs_lt.1 hc).1
  have hc2 : c < a := (abs_lt.1 hc).2
  have hap : 0 < a + c := by linarith
  have ham : 0 < a - c := by linarith
  unfold plBump1D plBump1DInv
  by_cases h1 : x ≤ -a
  · simp [h1]
  · by_cases h2 : x ≤ 0
    · simp only [h1, h2, ↓reduceIte]
      have hle : c + ((a + c) / a) * x ≤ c := by
        have : ((a + c) / a) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
        linarith
      have hgt : -a < c + ((a + c) / a) * x := by
        have hmul : ((a + c) / a) * (-a) < ((a + c) / a) * x :=
          mul_lt_mul_of_pos_left (not_le.1 h1) (by positivity)
        have heq : ((a + c) / a) * (-a) = -(a + c) := by field_simp
        linarith
      simp only [not_le.2 hgt, hle, ↓reduceIte]
      field_simp
      ring
    · by_cases h3 : x ≤ a
      · simp only [h1, h2, h3, ↓reduceIte]
        have hgt1 : c < c + ((a - c) / a) * x := by
          have : 0 < ((a - c) / a) * x := mul_pos (by positivity) (not_le.1 h2)
          linarith
        have hgt0 : -a < c + ((a - c) / a) * x := by linarith
        have hle : c + ((a - c) / a) * x ≤ a := by
          have hmul : ((a - c) / a) * x ≤ ((a - c) / a) * a :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          have heq : ((a - c) / a) * a = a - c := by field_simp
          linarith
        simp only [not_le.2 hgt0, not_le.2 hgt1, hle, ↓reduceIte]
        field_simp
        ring
      · have hgt1 : a < x := not_le.1 h3
        simp only [h1, h2, h3, show ¬x ≤ c by linarith, ↓reduceIte]

private theorem plBump1D_right_inv {a c : ℝ} (ha : 0 < a) (hc : |c| < a) (y : ℝ) :
    plBump1D a c (plBump1DInv a c y) = y := by
  have hc1 : -a < c := (abs_lt.1 hc).1
  have hc2 : c < a := (abs_lt.1 hc).2
  have hap : 0 < a + c := by linarith
  have ham : 0 < a - c := by linarith
  unfold plBump1D plBump1DInv
  by_cases h1 : y ≤ -a
  · simp [h1]
  · by_cases h2 : y ≤ c
    · simp only [h1, h2, ↓reduceIte]
      have hle : (a / (a + c)) * (y - c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hgt : -a < (a / (a + c)) * (y - c) := by
        have hmul : (a / (a + c)) * (-a - c) < (a / (a + c)) * (y - c) :=
          mul_lt_mul_of_pos_left (by linarith [not_le.1 h1]) (by positivity)
        have heq : (a / (a + c)) * (-a - c) = -a := by field_simp; ring
        linarith
      simp only [not_le.2 hgt, hle, ↓reduceIte]
      field_simp
      ring
    · by_cases h3 : y ≤ a
      · simp only [h1, h2, h3, ↓reduceIte]
        have hgt : 0 < (a / (a - c)) * (y - c) :=
          mul_pos (by positivity) (by linarith [not_le.1 h2])
        have hle : (a / (a - c)) * (y - c) ≤ a := by
          have hmul : (a / (a - c)) * (y - c) ≤ (a / (a - c)) * (a - c) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have heq : (a / (a - c)) * (a - c) = a := by field_simp
          linarith
        simp only [show ¬(a / (a - c)) * (y - c) ≤ -a by linarith, not_le.2 hgt, hle, ↓reduceIte]
        field_simp
        ring
      · have hgt : a < y := not_le.1 h3
        simp only [h1, h2, h3, show ¬y ≤ 0 by linarith, ↓reduceIte]

private theorem continuous_plBump1D {a : ℝ} (ha : 0 < a) {Y : Type*} [TopologicalSpace Y]
    {g : Y → ℝ} (hg : Continuous g) :
    Continuous (fun p : Y × ℝ ↦ plBump1D a (g p.1) p.2) := by
  have h1 : Continuous (fun p : Y × ℝ ↦
      if p.2 ≤ 0 then g p.1 + ((a + g p.1) / a) * p.2
      else g p.1 + ((a - g p.1) / a) * p.2) := by
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun p hp ↦ ?_
    · fun_prop
    · fun_prop
    · simp [hp]
  have h2 : Continuous (fun p : Y × ℝ ↦
      if p.2 ≤ a then (if p.2 ≤ 0 then g p.1 + ((a + g p.1) / a) * p.2
        else g p.1 + ((a - g p.1) / a) * p.2) else p.2) := by
    refine Continuous.if_le h1 continuous_snd continuous_snd continuous_const fun p hp ↦ ?_
    rw [hp]
    simp only [not_le.2 ha, ↓reduceIte]
    field_simp
    ring
  have h3 : Continuous (fun p : Y × ℝ ↦
      if p.2 ≤ -a then p.2
      else if p.2 ≤ a then (if p.2 ≤ 0 then g p.1 + ((a + g p.1) / a) * p.2
        else g p.1 + ((a - g p.1) / a) * p.2) else p.2) := by
    refine Continuous.if_le continuous_snd h2 continuous_snd continuous_const fun p hp ↦ ?_
    rw [hp]
    simp only [show -a ≤ a by linarith, show -a ≤ 0 by linarith, ↓reduceIte]
    field_simp
    ring
  refine h3.congr fun ⟨y, x⟩ ↦ ?_
  unfold plBump1D
  by_cases hA : x ≤ -a
  · simp [hA]
  · by_cases hB : x ≤ 0
    · simp [hA, hB, show x ≤ a by linarith]
    · by_cases hC : x ≤ a <;> simp [hA, hB, hC]

private theorem continuous_plBump1DInv {a : ℝ} (ha : 0 < a) {Y : Type*} [TopologicalSpace Y]
    {g : Y → ℝ} (hg : Continuous g) (hgb : ∀ y, |g y| < a) :
    Continuous (fun p : Y × ℝ ↦ plBump1DInv a (g p.1) p.2) := by
  have hpos1 : ∀ y, a + g y ≠ 0 := fun y ↦ by linarith [(abs_lt.1 (hgb y)).1]
  have hpos2 : ∀ y, a - g y ≠ 0 := fun y ↦ by linarith [(abs_lt.1 (hgb y)).2]
  have h1 : Continuous (fun p : Y × ℝ ↦
      if p.2 ≤ g p.1 then (a / (a + g p.1)) * (p.2 - g p.1)
      else (a / (a - g p.1)) * (p.2 - g p.1)) := by
    refine Continuous.if_le ?_ ?_ continuous_snd (hg.comp continuous_fst) fun p hp ↦ ?_
    · exact (continuous_const.div (continuous_const.add (hg.comp continuous_fst))
        fun p ↦ hpos1 p.1).mul (continuous_snd.sub (hg.comp continuous_fst))
    · exact (continuous_const.div (continuous_const.sub (hg.comp continuous_fst))
        fun p ↦ hpos2 p.1).mul (continuous_snd.sub (hg.comp continuous_fst))
    · simp [hp]
  have h2 : Continuous (fun p : Y × ℝ ↦
      if p.2 ≤ a then (if p.2 ≤ g p.1 then (a / (a + g p.1)) * (p.2 - g p.1)
        else (a / (a - g p.1)) * (p.2 - g p.1)) else p.2) := by
    refine Continuous.if_le h1 continuous_snd continuous_snd continuous_const fun p hp ↦ ?_
    have hlt : g p.1 < a := (abs_lt.1 (hgb p.1)).2
    rw [hp]
    simp only [not_le.2 hlt, ↓reduceIte]
    have hne := hpos2 p.1
    field_simp
  have h3 : Continuous (fun p : Y × ℝ ↦
      if p.2 ≤ -a then p.2
      else if p.2 ≤ a then (if p.2 ≤ g p.1 then (a / (a + g p.1)) * (p.2 - g p.1)
        else (a / (a - g p.1)) * (p.2 - g p.1)) else p.2) := by
    refine Continuous.if_le continuous_snd h2 continuous_snd continuous_const fun p hp ↦ ?_
    have hgt : -a < g p.1 := (abs_lt.1 (hgb p.1)).1
    rw [hp]
    simp only [show -a ≤ a by linarith, show -a ≤ g p.1 by linarith, ↓reduceIte]
    have hne := hpos1 p.1
    field_simp
    ring
  refine h3.congr fun ⟨y, x⟩ ↦ ?_
  unfold plBump1DInv
  have hlt := (abs_lt.1 (hgb y)).2
  by_cases hA : x ≤ -a
  · simp [hA]
  · by_cases hB : x ≤ g y
    · simp [hA, hB, show x ≤ a by linarith]
    · by_cases hC : x ≤ a <;> simp [hA, hB, hC]

/-- Construct a homeomorphism of `ℝ × ℝ` supported inside `(-a, a) × (-a, a)` moving `(0, 0)` to
any `(u, v) ∈ (-a, a) × (-a, a)`. -/
private def planeOriginBump {a u v : ℝ} (ha : 0 < a) (hu : |u| < a) (hv : |v| < a) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  let φ₁ : ℝ → ℝ := fun y ↦ max 0 (1 - |y| / a) * u
  have hφ₁_cont : Continuous φ₁ := by fun_prop
  have hφ₁_bd : ∀ y, |φ₁ y| < a := fun y ↦ by
    have h0 : 0 ≤ max 0 (1 - |y| / a) := le_max_left _ _
    have h1 : max 0 (1 - |y| / a) ≤ 1 := max_le (by norm_num) (by
      have : 0 ≤ |y| / a := div_nonneg (abs_nonneg y) ha.le
      linarith)
    rw [abs_mul, abs_of_nonneg h0]
    calc max 0 (1 - |y| / a) * |u| ≤ 1 * |u| := mul_le_mul_of_nonneg_right h1 (abs_nonneg u)
      _ < a := by linarith
  let F₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toEquiv :=
        { toFun := fun p ↦ (plBump1D a (φ₁ p.2) p.1, p.2)
          invFun := fun p ↦ (plBump1DInv a (φ₁ p.2) p.1, p.2)
          left_inv := fun ⟨x, y⟩ ↦ Prod.ext (plBump1D_left_inv ha (hφ₁_bd y) x) rfl
          right_inv := fun ⟨x, y⟩ ↦ Prod.ext (plBump1D_right_inv ha (hφ₁_bd y) x) rfl }
      continuous_toFun :=
        ((continuous_plBump1D ha hφ₁_cont).comp (continuous_snd.prodMk continuous_fst)).prodMk
          continuous_snd
      continuous_invFun :=
        ((continuous_plBump1DInv ha hφ₁_cont hφ₁_bd).comp
          (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd }
  let δ : ℝ := a - |u|
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let φ₂ : ℝ → ℝ := fun x ↦ max 0 (1 - |x - u| / δ) * v
  have hφ₂_cont : Continuous φ₂ := by fun_prop
  have hφ₂_bd : ∀ x, |φ₂ x| < a := fun x ↦ by
    have h0 : 0 ≤ max 0 (1 - |x - u| / δ) := le_max_left _ _
    have h1 : max 0 (1 - |x - u| / δ) ≤ 1 := max_le (by norm_num) (by
      have : 0 ≤ |x - u| / δ := div_nonneg (abs_nonneg _) hδ.le
      linarith)
    rw [abs_mul, abs_of_nonneg h0]
    calc max 0 (1 - |x - u| / δ) * |v| ≤ 1 * |v| := mul_le_mul_of_nonneg_right h1 (abs_nonneg v)
      _ < a := by linarith
  let F₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toEquiv :=
        { toFun := fun p ↦ (p.1, plBump1D a (φ₂ p.1) p.2)
          invFun := fun p ↦ (p.1, plBump1DInv a (φ₂ p.1) p.2)
          left_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (plBump1D_left_inv ha (hφ₂_bd x) y)
          right_inv := fun ⟨x, y⟩ ↦ Prod.ext rfl (plBump1D_right_inv ha (hφ₂_bd x) y) }
      continuous_toFun := continuous_fst.prodMk (continuous_plBump1D ha hφ₂_cont)
      continuous_invFun := continuous_fst.prodMk (continuous_plBump1DInv ha hφ₂_cont hφ₂_bd) }
  F₁.trans F₂

private theorem planeOriginBump_apply {a u v : ℝ} (ha : 0 < a) (hu : |u| < a) (hv : |v| < a)
    (p : ℝ × ℝ) :
    planeOriginBump ha hu hv p =
      (plBump1D a (max 0 (1 - |p.2| / a) * u) p.1,
       plBump1D a (max 0 (1 - |plBump1D a (max 0 (1 - |p.2| / a) * u) p.1 - u| / (a - |u|)) * v)
         p.2) :=
  rfl

private theorem planeOriginBump_zero {a u v : ℝ} (ha : 0 < a) (hu : |u| < a) (hv : |v| < a) :
    planeOriginBump ha hu hv (0, 0) = (u, v) := by
  have hpl0 : ∀ c : ℝ, plBump1D a c 0 = c := fun c ↦ by
    unfold plBump1D
    simp only [show ¬(0 : ℝ) ≤ -a by linarith, le_rfl, ↓reduceIte]
    ring
  rw [planeOriginBump_apply]
  have h1 : max (0 : ℝ) (1 - |(0 : ℝ)| / a) * u = u := by simp
  have h2 : max (0 : ℝ) (1 - |u - u| / (a - |u|)) * v = v := by simp
  rw [h1, hpl0, h2, hpl0]

private theorem planeOriginBump_eq_self {a u v : ℝ} (ha : 0 < a) (hu : |u| < a) (hv : |v| < a)
    {p : ℝ × ℝ} (hp : ¬(|p.1| < a ∧ |p.2| < a)) :
    planeOriginBump ha hu hv p = p := by
  have hpl_id_c0 : ∀ z : ℝ, plBump1D a 0 z = z := fun z ↦ by
    unfold plBump1D
    by_cases h1 : z ≤ -a
    · simp [h1]
    · by_cases h2 : z ≤ 0
      · simp only [h1, h2, ↓reduceIte, add_zero, zero_add, div_self (ne_of_gt ha), one_mul]
      · by_cases h3 : z ≤ a
        · simp only [h1, h2, h3, ↓reduceIte, sub_zero, zero_add, div_self (ne_of_gt ha), one_mul]
        · simp [h1, h2, h3]
  have hpl_out : ∀ c z : ℝ, ¬(|z| < a) → plBump1D a c z = z := fun c z hz ↦ by
    unfold plBump1D
    rcases le_or_gt z (-a) with hle | hgt
    · simp [hle]
    · have hgt' : a ≤ z := by
        rcases le_or_gt a z with h | h
        · exact h
        · exfalso; exact hz (abs_lt.2 ⟨hgt, h⟩)
      rcases lt_or_eq_of_le hgt' with hlt | rfl
      · simp only [not_le.2 hgt, show ¬z ≤ 0 by linarith, not_le.2 hlt, ↓reduceIte]
      · simp only [not_le.2 hgt, show ¬a ≤ 0 by linarith, le_rfl, ↓reduceIte]
        field_simp
        ring
  rw [planeOriginBump_apply]
  by_cases hp2 : |p.2| < a
  · have hp1 : ¬(|p.1| < a) := fun h1 ↦ hp ⟨h1, hp2⟩
    have hF1 : plBump1D a (max 0 (1 - |p.2| / a) * u) p.1 = p.1 := hpl_out _ p.1 hp1
    rw [hF1]
    have hdist : a - |u| ≤ |p.1 - u| := by
      have htri : |p.1| ≤ |p.1 - u| + |u| := by
        have := abs_add_le (p.1 - u) u
        simpa using this
      linarith [not_lt.1 hp1]
    have hφ2 : max (0 : ℝ) (1 - |p.1 - u| / (a - |u|)) * v = 0 := by
      have hdiv : 1 ≤ |p.1 - u| / (a - |u|) := (one_le_div (by linarith)).2 hdist
      rw [max_eq_left (by linarith), zero_mul]
    rw [hφ2, hpl_id_c0]
  · have hφ1 : max (0 : ℝ) (1 - |p.2| / a) * u = 0 := by
      have hdiv : 1 ≤ |p.2| / a := (one_le_div ha).2 (not_lt.1 hp2)
      rw [max_eq_left (by linarith), zero_mul]
    rw [hφ1, hpl_id_c0, hpl_out _ p.2 hp2]

/-- The Euclidean plane `ℝ × ℝ` is strongly locally homogeneous. -/
theorem plane_slh : StronglyLocallyHomogeneousSpace (ℝ × ℝ) := by
  refine ⟨fun ⟨x₀, y₀⟩ W hWo hxyW ↦ ?_⟩
  rw [Metric.isOpen_iff] at hWo
  obtain ⟨ε, hε, hball⟩ := hWo (x₀, y₀) hxyW
  let a : ℝ := ε / 2
  have ha : 0 < a := half_pos hε
  let U : Set (ℝ × ℝ) := {p | |p.1 - x₀| < a ∧ |p.2 - y₀| < a}
  have hUo : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)
  have hUW : U ⊆ W := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    dsimp only [a] at hx hy ⊢
    exact ⟨by rw [Real.dist_eq]; linarith, by rw [Real.dist_eq]; linarith⟩
  have h0_to : ∀ p ∈ U, ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), h (x₀, y₀) = p ∧ ∀ w ∉ U, h w = w := by
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩
    dsimp only at hx₁ hy₁
    let tr : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      (Homeomorph.addRight (-x₀)).prodCongr (Homeomorph.addRight (-y₀))
    let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
      tr.trans ((planeOriginBump ha hx₁ hy₁).trans tr.symm)
    refine ⟨h, ?_, fun ⟨x, y⟩ hxy ↦ ?_⟩
    · have htr0 : tr (x₀, y₀) = (0, 0) := by
        change (x₀ + -x₀, y₀ + -y₀) = (0, 0); simp
      simp only [h, Homeomorph.trans_apply, htr0, planeOriginBump_zero]
      exact Prod.ext
        ((Homeomorph.addRight (-x₀)).symm_apply_eq.2 (by simp [sub_eq_add_neg]))
        ((Homeomorph.addRight (-y₀)).symm_apply_eq.2 (by simp [sub_eq_add_neg]))
    · have htr_out : ¬(|(tr (x, y)).1| < a ∧ |(tr (x, y)).2| < a) := by
        intro hmem
        apply hxy
        exact ⟨by simpa [tr, sub_eq_add_neg] using hmem.1,
               by simpa [tr, sub_eq_add_neg] using hmem.2⟩
      simp only [h, Homeomorph.trans_apply, planeOriginBump_eq_self ha hx₁ hy₁ htr_out,
        Homeomorph.symm_apply_apply]
  refine ⟨U, hUo, ⟨by simp [ha], by simp [ha]⟩, hUW, fun a₁ ha₁ b₁ hb₁ ↦ ?_⟩
  obtain ⟨h₁, hh₁, hsupp₁⟩ := h0_to a₁ ha₁
  obtain ⟨h₂, hh₂, hsupp₂⟩ := h0_to b₁ hb₁
  refine ⟨h₁.symm.trans h₂, ?_, fun w hw ↦ ?_⟩
  · have : h₁.symm a₁ = (x₀, y₀) := h₁.symm_apply_eq.2 hh₁.symm
    simp [this, hh₂]
  · have hw1 : h₁.symm w = w := h₁.symm_apply_eq.2 (hsupp₁ w hw).symm
    simp [hw1, hsupp₂ w hw]

/-- The Euclidean plane `ℝ × ℝ` has a non-torsion homeomorphism group (translation by `(1, 0)`). -/
theorem plane_not_torsion : ¬TorsionHomeomorphismGroup (ℝ × ℝ) := by
  intro htor
  let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (Homeomorph.addRight (1 : ℝ)).prodCongr (Homeomorph.refl ℝ)
  obtain ⟨k, hk, hiter⟩ := TorsionHomeomorphismGroup.out h
  have hpow : ∀ m : ℕ, ((h : (ℝ × ℝ) → (ℝ × ℝ))^[m] (0, 0)).1 = (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change ((h : _)^[m] (0, 0)).1 + 1 = (m + 1 : ℕ)
      rw [ih]; push_cast; rfl
  have h0 := congrArg Prod.fst (congrFun hiter (0, 0))
  rw [hpow k] at h0
  exact (Nat.cast_ne_zero.2 (Nat.ne_of_gt hk)) h0

/-- The Euclidean plane `ℝ × ℝ` fails the homeomorphism fixed-point property. -/
theorem plane_not_hfpp : ¬HomeomorphismFixedPointProperty (ℝ × ℝ) := by
  intro hfpp
  let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (Homeomorph.addRight (1 : ℝ)).prodCongr (Homeomorph.refl ℝ)
  obtain ⟨⟨x, y⟩, hxy⟩ := HomeomorphismFixedPointProperty.out h
  have h1 : x + 1 = x := congrArg Prod.fst hxy
  linarith

/-- The 2-sphere `S²` is strongly locally homogeneous (via stereographic projection and
`plane_slh`). -/
theorem sphere_slh :
    StronglyLocallyHomogeneousSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have _ : StronglyLocallyHomogeneousSpace (ℝ × ℝ) := plane_slh
  obtain ⟨eS⟩ := TopologyByExample.Sphere.nonempty_onePoint_plane_homeomorph
  have hslh_at_some : ∀ (z : ℝ × ℝ) (W : Set (OnePoint (ℝ × ℝ))),
      IsOpen W → OnePoint.some z ∈ W →
      ∃ U, IsOpen U ∧ OnePoint.some z ∈ U ∧ U ⊆ W ∧
        ∀ a ∈ U, ∀ b ∈ U,
          ∃ h : OnePoint (ℝ × ℝ) ≃ₜ OnePoint (ℝ × ℝ),
            h a = b ∧ ∀ w ∉ U, h w = w := by
    intro z W hWo hzW
    let W₀ : Set (ℝ × ℝ) := OnePoint.some ⁻¹' W
    have hW₀o : IsOpen W₀ := hWo.preimage OnePoint.continuous_coe
    obtain ⟨U₀, hU₀o, hzU₀, hU₀W₀, hact⟩ := StronglyLocallyHomogeneousSpace.out z W₀ hW₀o hzW
    refine ⟨OnePoint.some '' U₀, OnePoint.isOpenEmbedding_coe.isOpenMap U₀ hU₀o,
      ⟨z, hzU₀, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨a, haU₀, rfl⟩; exact hU₀W₀ haU₀
    · rintro _ ⟨a, haU₀, rfl⟩ _ ⟨b, hbU₀, rfl⟩
      obtain ⟨f, hfa, hsupp⟩ := hact a haU₀ b hbU₀
      refine ⟨onePointHomeoLift f, congrArg OnePoint.some hfa, fun w hw ↦ ?_⟩
      cases w with
      | infty => rfl
      | coe c =>
        have hcU₀ : c ∉ U₀ := fun hc ↦ hw ⟨c, hc, rfl⟩
        exact congrArg OnePoint.some (hsupp c hcU₀)
  have hx₀_slh : ∀ (W : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      IsOpen W → eS (OnePoint.some (0, 0)) ∈ W →
      ∃ U, IsOpen U ∧ eS (OnePoint.some (0, 0)) ∈ U ∧ U ⊆ W ∧
        ∀ a ∈ U, ∀ b ∈ U,
          ∃ h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            h a = b ∧ ∀ w ∉ U, h w = w := by
    intro W hWo hx₀W
    obtain ⟨U, hUo, h0U, hUW, hact⟩ :=
      hslh_at_some (0, 0) (eS ⁻¹' W) (hWo.preimage eS.continuous) hx₀W
    refine ⟨eS '' U, eS.isOpenMap U hUo, ⟨OnePoint.some (0, 0), h0U, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨a, haU, rfl⟩; exact hUW haU
    · rintro _ ⟨a, haU, rfl⟩ _ ⟨b, hbU, rfl⟩
      obtain ⟨h, hha, hsupp⟩ := hact a haU b hbU
      refine ⟨eS.symm.trans (h.trans eS), by simp [hha], fun w hw ↦ ?_⟩
      have hws : eS.symm w ∉ U := fun hmem ↦ hw ⟨eS.symm w, hmem, eS.apply_symm_apply w⟩
      simp [hsupp (eS.symm w) hws]
  refine ⟨fun x W hWo hxW ↦ ?_⟩
  obtain ⟨g, hgx⟩ := TopologyByExample.PolishSpaces.sphere_homogeneous.out
    (eS (OnePoint.some (0, 0))) x
  obtain ⟨U, hUo, h0U, hUW, hact⟩ :=
    hx₀_slh (g ⁻¹' W) (hWo.preimage g.continuous) (by simpa [hgx] using hxW)
  refine ⟨g '' U, g.isOpenMap U hUo, ⟨eS (OnePoint.some (0, 0)), h0U, hgx⟩, ?_, ?_⟩
  · rintro _ ⟨a, haU, rfl⟩; exact hUW haU
  · rintro _ ⟨a, haU, rfl⟩ _ ⟨b, hbU, rfl⟩
    obtain ⟨h, hha, hsupp⟩ := hact a haU b hbU
    refine ⟨g.symm.trans (h.trans g), by simp [hha], fun w hw ↦ ?_⟩
    have hwg : g.symm w ∉ U := fun hmem ↦ hw ⟨g.symm w, hmem, g.apply_symm_apply w⟩
    simp [hsupp (g.symm w) hwg]

/-! ### 5. Concrete wrappers for rigid-dendrite disjoint sums -/

/-- `RigidDendrite ⊕ RigidDendrite` has finite homeomorphism group (`≅ ℤ/2ℤ`). -/
theorem twoRigidDendrites_finiteHomeo :
    FiniteHomeomorphismGroup (RigidDendrite ⊕ RigidDendrite) := by
  have _ : RigidSpace RigidDendrite := RigidDendrite.rigidSpace
  have _ : PreconnectedSpace RigidDendrite := RigidDendrite.connectedSpace.toPreconnectedSpace
  have _ : Nonempty RigidDendrite := RigidDendrite.connectedSpace.toNonempty
  exact selfSum_finiteHomeo

/-- `RigidDendrite ⊕ RigidDendrite` has abelian homeomorphism group (`≅ ℤ/2ℤ`). -/
theorem twoRigidDendrites_abelian :
    AbelianHomeomorphismGroup (RigidDendrite ⊕ RigidDendrite) := by
  have _ : RigidSpace RigidDendrite := RigidDendrite.rigidSpace
  have _ : PreconnectedSpace RigidDendrite := RigidDendrite.connectedSpace.toPreconnectedSpace
  have _ : Nonempty RigidDendrite := RigidDendrite.connectedSpace.toNonempty
  exact selfSum_abelian

/-- `RigidDendrite ⊕ RigidDendrite` is not rigid. -/
theorem twoRigidDendrites_not_rigid :
    ¬RigidSpace (RigidDendrite ⊕ RigidDendrite) := by
  have _ : Nonempty RigidDendrite := RigidDendrite.connectedSpace.toNonempty
  exact selfSum_not_rigid

/-- `RigidDendrite ⊕ RigidDendrite` fails the homeomorphism fixed-point property. -/
theorem twoRigidDendrites_not_hfpp :
    ¬HomeomorphismFixedPointProperty (RigidDendrite ⊕ RigidDendrite) :=
  selfSum_not_hfpp

/-- `RigidDendrite ⊕ (RigidDendrite ⊕ RigidDendrite)` has finite homeomorphism group (`≅ S₃`). -/
theorem threeRigidDendrites_finiteHomeo :
    FiniteHomeomorphismGroup (RigidDendrite ⊕ (RigidDendrite ⊕ RigidDendrite)) := by
  have _ : RigidSpace RigidDendrite := RigidDendrite.rigidSpace
  have _ : PreconnectedSpace RigidDendrite := RigidDendrite.connectedSpace.toPreconnectedSpace
  have _ : Nonempty RigidDendrite := RigidDendrite.connectedSpace.toNonempty
  exact tripleSum_finiteHomeo

/-- `RigidDendrite ⊕ (RigidDendrite ⊕ RigidDendrite)` has non-abelian homeomorphism group. -/
theorem threeRigidDendrites_not_abelian :
    ¬AbelianHomeomorphismGroup (RigidDendrite ⊕ (RigidDendrite ⊕ RigidDendrite)) := by
  have _ : Nonempty RigidDendrite := RigidDendrite.connectedSpace.toNonempty
  exact tripleSum_not_abelian

/-- `RigidDendrite ⊕ (RigidDendrite ⊕ RigidDendrite)` fails HFPP. -/
theorem threeRigidDendrites_not_hfpp :
    ¬HomeomorphismFixedPointProperty (RigidDendrite ⊕ (RigidDendrite ⊕ RigidDendrite)) :=
  tripleSum_not_hfpp

/-- `OpenRigidDendrite ⊕ OpenRigidDendrite` has finite homeomorphism group (`≅ ℤ/2ℤ`). -/
theorem twoOpenRigidDendrites_finiteHomeo :
    FiniteHomeomorphismGroup (OpenRigidDendrite ⊕ OpenRigidDendrite) := by
  have _ : RigidSpace OpenRigidDendrite := OpenRigidDendrite.rigidSpace
  have _ : PreconnectedSpace OpenRigidDendrite :=
    OpenRigidDendrite.connectedSpace.toPreconnectedSpace
  have _ : Nonempty OpenRigidDendrite := OpenRigidDendrite.connectedSpace.toNonempty
  exact selfSum_finiteHomeo

/-- `OpenRigidDendrite ⊕ OpenRigidDendrite` has abelian homeomorphism group (`≅ ℤ/2ℤ`). -/
theorem twoOpenRigidDendrites_abelian :
    AbelianHomeomorphismGroup (OpenRigidDendrite ⊕ OpenRigidDendrite) := by
  have _ : RigidSpace OpenRigidDendrite := OpenRigidDendrite.rigidSpace
  have _ : PreconnectedSpace OpenRigidDendrite :=
    OpenRigidDendrite.connectedSpace.toPreconnectedSpace
  have _ : Nonempty OpenRigidDendrite := OpenRigidDendrite.connectedSpace.toNonempty
  exact selfSum_abelian

/-- `OpenRigidDendrite ⊕ OpenRigidDendrite` is not rigid. -/
theorem twoOpenRigidDendrites_not_rigid :
    ¬RigidSpace (OpenRigidDendrite ⊕ OpenRigidDendrite) := by
  have _ : Nonempty OpenRigidDendrite := OpenRigidDendrite.connectedSpace.toNonempty
  exact selfSum_not_rigid

/-- `OpenRigidDendrite ⊕ OpenRigidDendrite` fails HFPP. -/
theorem twoOpenRigidDendrites_not_hfpp :
    ¬HomeomorphismFixedPointProperty (OpenRigidDendrite ⊕ OpenRigidDendrite) :=
  selfSum_not_hfpp

/-- `OpenRigidDendrite ⊕ (OpenRigidDendrite ⊕ OpenRigidDendrite)` has finite homeomorphism group. -/
theorem threeOpenRigidDendrites_finiteHomeo :
    FiniteHomeomorphismGroup (OpenRigidDendrite ⊕ (OpenRigidDendrite ⊕ OpenRigidDendrite)) := by
  have _ : RigidSpace OpenRigidDendrite := OpenRigidDendrite.rigidSpace
  have _ : PreconnectedSpace OpenRigidDendrite :=
    OpenRigidDendrite.connectedSpace.toPreconnectedSpace
  have _ : Nonempty OpenRigidDendrite := OpenRigidDendrite.connectedSpace.toNonempty
  exact tripleSum_finiteHomeo

/-- `OpenRigidDendrite ⊕ (OpenRigidDendrite ⊕ OpenRigidDendrite)` has non-abelian `Homeo`. -/
theorem threeOpenRigidDendrites_not_abelian :
    ¬AbelianHomeomorphismGroup (OpenRigidDendrite ⊕ (OpenRigidDendrite ⊕ OpenRigidDendrite)) := by
  have _ : Nonempty OpenRigidDendrite := OpenRigidDendrite.connectedSpace.toNonempty
  exact tripleSum_not_abelian

/-- `OpenRigidDendrite ⊕ (OpenRigidDendrite ⊕ OpenRigidDendrite)` fails HFPP. -/
theorem threeOpenRigidDendrites_not_hfpp :
    ¬HomeomorphismFixedPointProperty
      (OpenRigidDendrite ⊕ (OpenRigidDendrite ⊕ OpenRigidDendrite)) :=
  tripleSum_not_hfpp

end TopologyByExample.HomeoGroups
