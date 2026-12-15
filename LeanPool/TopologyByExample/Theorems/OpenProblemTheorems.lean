/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.KappaDowker
public import LeanPool.TopologyByExample.Theorems.Morita.ConjecturesBC
public import LeanPool.TopologyByExample.Theorems.DeLaVega
public import LeanPool.TopologyByExample.Theorems.FirstCountableWellFilteredSober
public import LeanPool.TopologyByExample.Theorems.CdhSigmaCompactLocallyCompact
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.DomainTheoryCore
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupCore
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupOperators
import Mathlib.Order.Zorn

/-!
# Canonical theorems integrated from solved open problems

This module exposes universe-polymorphic canonical versions of general topological theorems proved
in `TopologyByExample.OpenProblems.Solutions`:

1. **Xu–Shen–Xi–Zhao theorem (`TBE-OP-4890`)**: every first-countable well-filtered $T_0$ space is
   sober (`soberSpace_of_firstCountable_of_wellFiltered`).
2. **σ-compact CDH local compactness without Baire (`TBE-OP-4921`)**: every σ-compact
   second-countable Hausdorff countable dense homogeneous space is locally compact
   (`locallyCompactSpace_of_sigmaCompact_secondCountable_t2_cdh`).
3. **Second-countable CDH spaces have open orbits (`TBE-OP-4916`)**: every second-countable
   countable dense homogeneous space has open homeomorphism orbits
   (`openOrbitsSpace_of_secondCountable_cdh`), whence every connected one is homogeneous.
4. **Compact scattered spaces are sequentially compact (`TBE-OP-4915`)**: without any separation
   assumption (`seqCompactSpace_of_compact_scattered`).
5. **Countable well-filtered locally compact spaces are first countable (`TBE-OP-4914`)**: without
   coherence or $T_0$ (`firstCountableTopology_of_countable_wellFiltered_locallyCompact`), whence
   every countable sober locally compact space is second countable.
6. **Disjoint sum reflects open homeomorphism orbits (`TBE-OP-4941`)**: a clopen subspace of a
   space with open orbits has open orbits, so `X ⊕ Y` has open orbits iff both `X` and `Y` do
   (`openOrbitsSpace_sum_iff`).
7. **Gryzlov's theorem for first-countable compact `T₁` spaces (`TBE-OP-4851`)**: every compact
   first-countable `T₁` space has cardinality at most `𝔠`
   (`gryzlov_compact_firstCountable_t1_card_le_continuum`).
8. **De la Vega's theorem (`TBE-OP-0080`)** and **Morita's conjectures M(a), M(b), M(c)
   (`TBE-OP-0019`, `TBE-OP-0042`, `TBE-OP-0066`)** re-exported as general theorems.

The proofs of (3)–(7) are universe-polymorphic adaptations of the corresponding proofs in
`TopologyByExample.OpenProblems.Solutions` (written under the direction of Lucas Wiman).
This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open Cardinal hiding univ
open scoped Ordinal

universe u

namespace TopologyByExample.OpenProblemTheorems

/-! ### 1. First-countable well-filtered `T₀` spaces are sober (TBE-OP-4890) -/

/-- Every first-countable, well-filtered, `T₀` space is sober (Xu–Shen–Xi–Zhao). -/
theorem soberSpace_of_firstCountable_of_wellFiltered {X : Type u} [TopologicalSpace X]
    [T0Space X] [FirstCountableTopology X] [WellFilteredSpace X] : SoberSpace X :=
  have : QuasiSober X :=
    TopologyByExample.FirstCountableWellFilteredSober.quasiSober_of_firstCountable_of_wellFiltered
  ⟨⟩

/-! ### 2. σ-compact second-countable Hausdorff CDH spaces are locally compact (TBE-OP-4921) -/

/-- Every σ-compact, second-countable, Hausdorff, countable dense homogeneous space is locally
compact, without a Baire hypothesis. -/
theorem locallyCompactSpace_of_sigmaCompact_secondCountable_t2_cdh {X : Type u}
    [TopologicalSpace X] [SigmaCompactSpace X] [SecondCountableTopology X] [T2Space X]
    [CountableDenseHomogeneousSpace X] : LocallyCompactSpace X :=
  TopologyByExample.CdhLocallyCompact.locallyCompactSpace

/-! ### 3. Second-countable CDH spaces have open orbits (TBE-OP-4916) -/

section SecondCountableCdh

private def cdhOrbit {X : Type u} [TopologicalSpace X] (x : X) : Set X :=
  {y | ∃ h : X ≃ₜ X, h x = y}

private theorem isOpen_cdhOrbit_of_nonempty_interior {X : Type u} [TopologicalSpace X]
    {x : X} (hx : (interior (cdhOrbit x)).Nonempty) : IsOpen (cdhOrbit x) := by
  obtain ⟨z, hz⟩ := hx
  obtain ⟨m, rfl⟩ := interior_subset hz
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨k, rfl⟩
  let φ : X ≃ₜ X := m.symm.trans k
  refine ⟨φ '' interior (cdhOrbit x), ?_, φ.isOpenMap _ isOpen_interior, ⟨m x, hz, by simp [φ]⟩⟩
  rintro _ ⟨_, hw, rfl⟩
  obtain ⟨j, rfl⟩ := interior_subset hw
  exact ⟨j.trans φ, rfl⟩

/-- Every second-countable, countable dense homogeneous space has open homeomorphism orbits,
with no Baire or separation hypothesis. -/
theorem openOrbitsSpace_of_secondCountable_cdh {X : Type u} [TopologicalSpace X]
    [SecondCountableTopology X] [CountableDenseHomogeneousSpace X] : OpenOrbitsSpace X := by
  refine ⟨fun x ↦ isOpen_cdhOrbit_of_nonempty_interior ?_⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty, interior_eq_empty_iff_dense_compl] at hne
  obtain ⟨D, hDsub, hDc, hDd⟩ := hne.exists_countable_dense_subset
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out (insert x D) D
    (hDc.insert x) (hDd.mono (subset_insert _ _)) hDc hDd
  have : h x ∈ D := hh ▸ mem_image_of_mem h (mem_insert x D)
  exact hDsub this ⟨h, rfl⟩

end SecondCountableCdh

/-! ### 4. Compact scattered spaces are sequentially compact (TBE-OP-4915) -/

section CompactScattered

private def meetsSubsequences {X : Type u} [TopologicalSpace X] (u : ℕ → X) (K : Set X) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∃ x ∈ K, MapClusterPt x atTop (u ∘ φ)

private theorem exists_minimal_closed {X : Type u} [TopologicalSpace X] [CompactSpace X]
    (u : ℕ → X) : ∃ K, Minimal (fun K ↦ IsClosed K ∧ meetsSubsequences u K) K := by
  let S : Set (Set X) := {K | IsClosed K ∧ meetsSubsequences u K}
  have hu : univ ∈ S := ⟨isClosed_univ, fun φ _ ↦
    isCompact_univ.exists_clusterPt (f := map (u ∘ φ) atTop) (le_principal_iff.2 univ_mem)⟩
  refine (zorn_superset_nonempty S ?_ univ hu).imp fun _ h ↦ h.2
  intro C hCS hchain hne
  have : Nonempty C := hne.to_subtype
  refine ⟨⋂ c : C, (c : Set X), ⟨isClosed_iInter (fun c ↦ (hCS c.property).1), ?_⟩,
    fun c hc ↦ iInter_subset (fun d : C ↦ (d : Set X)) ⟨c, hc⟩⟩
  intro φ hφ
  let L : Set X := {x | MapClusterPt x atTop (u ∘ φ)}
  have hcL (c : C) : IsClosed ((c : Set X) ∩ L) :=
    (hCS c.property).1.inter isClosed_setOfPred_clusterPt
  have hrev : IsChain (· ⊇ ·) C := hchain.symm
  have hd := hrev.directedOn.directed_val
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun c : C ↦ (c : Set X) ∩ L)
    (fun c d ↦ by
      obtain ⟨e, hec, hed⟩ := hd c d
      exact ⟨e, inter_subset_inter_left _ hec, inter_subset_inter_left _ hed⟩)
    (fun c ↦ (hCS c.property).2 φ hφ) (fun c ↦ (hcL c).isCompact) hcL
  exact ⟨x, mem_iInter.2 (fun c ↦ (mem_iInter.1 hx c).1),
    (mem_iInter.1 hx ⟨hne.some, hne.some_mem⟩).2⟩

/-- Every compact scattered space is sequentially compact, with no separation assumption. -/
theorem seqCompactSpace_of_compact_scattered {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [ScatteredSpace X] : SeqCompactSpace X := by
  rw [seqCompactSpace_iff]
  intro u _
  obtain ⟨K, hK⟩ := exists_minimal_closed u
  obtain ⟨a, ha, -⟩ := hK.prop.2 id strictMono_id
  obtain ⟨x, hx, U, hU, hUK⟩ :=
    (scatteredSpace_iff_exists_isolated.1 ‹ScatteredSpace X›) K ⟨a, ha⟩
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  have hremove : ¬ meetsSubsequences u (K \ V) := by
    intro h
    have heq := hK.eq_of_subset ⟨hK.prop.1.sdiff hV, h⟩ sdiff_subset
    exact ((heq.symm ▸ hx : x ∈ K \ V).2 hxV)
  unfold meetsSubsequences at hremove
  push Not at hremove
  obtain ⟨φ, hφ, hav⟩ := hremove
  refine ⟨x, mem_univ x, φ, hφ, ?_⟩
  rw [tendsto_nhds]
  intro W hW hxW
  by_contra h
  obtain ⟨ψ, hψ, hout⟩ := extraction_of_frequently_atTop (not_eventually.1 h)
  obtain ⟨y, hy, hcl⟩ := hK.prop.2 (φ ∘ ψ) (hφ.comp hψ)
  have hcl' : MapClusterPt y atTop ((u ∘ φ) ∘ ψ) := hcl
  have hyV : y ∈ V := by
    by_contra hyV
    exact hav y ⟨hy, hyV⟩ (hcl'.of_comp hψ.tendsto_atTop)
  have hyx : y = x := hUK ⟨hVU hyV, hy⟩
  exact (hW.isClosed_compl.mem_of_mapClusterPt hcl' (Eventually.of_forall hout)) (hyx ▸ hxW)

end CompactScattered

/-! ### 5. Countable well-filtered locally compact spaces are first countable (TBE-OP-4914) -/

/-- Every countable, well-filtered, locally compact space is first countable (and hence second
countable), without coherence or `T₀`. -/
theorem firstCountableTopology_of_countable_wellFiltered_locallyCompact {X : Type u}
    [TopologicalSpace X] [Countable X] [WellFilteredSpace X] [LocallyCompactSpace X] :
    FirstCountableTopology X := by
  classical
  refine ⟨fun x ↦ ?_⟩
  let : Nonempty X := ⟨x⟩
  obtain ⟨e, he⟩ := exists_surjective_nat X
  let V (n : ℕ) : Set X := if e n ⤳ x then univ else (closure {e n})ᶜ
  have hV (n : ℕ) : V n ∈ 𝓝 x := by
    dsimp only [V]
    split_ifs with hn
    · exact univ_mem
    · exact isClosed_closure.isOpen_compl.mem_nhds (fun hx ↦ hn (specializes_iff_mem_closure.2 hx))
  let C := {K : Set X // K ∈ 𝓝 x ∧ IsCompact K ∧ IsSaturated K}
  have shrink (U : Set X) (hU : U ∈ 𝓝 x) : ∃ K : C, K.val ⊆ U := by
    obtain ⟨O, hOU, hO, hx⟩ := mem_nhds_iff.mp hU
    obtain ⟨K, hk, hKO, hc⟩ := LocallyCompactSpace.local_compact_nhds x O (hO.mem_nhds hx)
    refine ⟨⟨saturation K, mem_of_superset hk (subset_saturation K),
      IsCompact.saturation hc, isSaturated_saturation K⟩, ?_⟩
    exact fun y hy ↦ hOU (hy O ⟨hO, hKO⟩)
  let K : ℕ → C :=
    Nat.rec (shrink univ univ_mem).choose fun n prev ↦
      (shrink (prev.val ∩ V n) (inter_mem prev.property.1 (hV n))).choose
  have step (n : ℕ) : (K (n + 1)).val ⊆ (K n).val ∩ V n :=
    (shrink _ (inter_mem (K n).property.1 (hV n))).choose_spec
  have anti : Antitone (fun n ↦ (K n).val) :=
    antitone_nat_of_succ_le fun n ↦ (step n).trans inter_subset_left
  have hb : (𝓝 x).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (K n).val) := by
    refine ⟨fun U ↦ ⟨fun hU ↦ ?_, ?_⟩⟩
    · obtain ⟨O, hOU, hO, hx⟩ := mem_nhds_iff.mp hU
      let 𝒦 : Set (Set X) := range fun n ↦ (K n).val
      have hcap : ⋂₀ 𝒦 ⊆ O := by
        intro y hy
        obtain ⟨n, rfl⟩ := he y
        by_contra hout
        have hn : ¬ e n ⤳ x := fun h ↦ hout (h.mem_open hO hx)
        have hyV := (step n (hy _ ⟨n + 1, rfl⟩)).2
        have hnot : e n ∉ closure {e n} := by simpa [V, hn] using hyV
        exact hnot (subset_closure (mem_singleton _))
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := WellFilteredSpace.exists_subset_of_sInter_subset 𝒦
        (range_nonempty _) anti.directed_ge.directedOn_range
        (fun _ ⟨k, h⟩ ↦ h ▸ (K k).property.2) O hO hcap
      exact ⟨n, trivial, hn.trans hOU⟩
    · rintro ⟨n, -, hn⟩
      exact mem_of_superset (K n).property.1 hn
  exact hb.isCountablyGenerated

/-! ### 6. Disjoint sum reflects open homeomorphism orbits (TBE-OP-4941) -/

section SumOpenOrbits

private theorem localize {X : Type u} [TopologicalSpace X] {C : Set X} (h : X ≃ₜ X)
    {D : Set X} (hD : IsClopen D) (hDC : D ⊆ C) (hinv : ∀ t, t ∈ D ↔ h t ∈ D)
    {x y : C} (hx : ↑x ∈ D) (hxy : h x = y) : ∃ k : C ≃ₜ C, k x = y := by
  classical
  have hsym t : h.symm t ∈ D ↔ t ∈ D := by simpa using hinv (h.symm t)
  let k : X ≃ₜ X :=
    { toFun := D.piecewise h id
      invFun := D.piecewise h.symm id
      left_inv := fun t ↦ by
        by_cases ht : t ∈ D <;> simp [piecewise, ht, (hinv t).1]
      right_inv := fun t ↦ by
        by_cases ht : t ∈ D <;> simp [piecewise, ht, hsym]
      continuous_toFun := h.continuous.piecewise (by simp [hD.frontier_eq]) continuous_id
      continuous_invFun := h.symm.continuous.piecewise (by simp [hD.frontier_eq]) continuous_id }
  have hC (t : X) : t ∈ C ↔ k t ∈ C := by
    change t ∈ C ↔ D.piecewise h id t ∈ C
    by_cases ht : t ∈ D
    · simp [piecewise, ht, hDC ht, hDC ((hinv t).1 ht)]
    · simp [piecewise, ht]
  exact ⟨k.subtype hC, Subtype.ext (by change D.piecewise h id x = ↑y; simp [piecewise, hx, hxy])⟩

private theorem exchange {X : Type u} [TopologicalSpace X] {C : Set X} (hC : IsClopen C)
    {x y : C} (h : X ≃ₜ X) (hxy : h x = y) {S : Set X} (hS : IsClopen S)
    (hx : ↑x ∈ S) (hy : ↑y ∉ S) : ∃ k : C ≃ₜ C, k x = y := by
  classical
  let U := (C ∩ S) ∩ h ⁻¹' (C ∩ Sᶜ)
  let V := h.symm ⁻¹' U
  have hU : IsClopen U := (hC.inter hS).inter ((hC.inter hS.compl).preimage h.continuous)
  have hV : IsClopen V := hU.preimage h.symm.continuous
  have hxU : ↑x ∈ U := ⟨⟨x.property, hx⟩, by simpa [hxy] using And.intro y.property hy⟩
  have hUV (t : X) (ht : t ∈ V) : t ∈ C ∩ Sᶜ := by
    have H : h (h.symm t) ∈ C ∩ Sᶜ := ht.2
    simpa using H
  have disj (t : X) (ht : t ∈ V) : t ∉ U := fun hu ↦ (hUV t ht).2 hu.1.2
  have move (t : X) (ht : t ∈ U) : h t ∈ V := by simpa [V] using ht
  let f := U.piecewise h (V.piecewise h.symm id)
  have cont : Continuous f := h.continuous.piecewise (by simp [hU.frontier_eq])
    (h.symm.continuous.piecewise (by simp [hV.frontier_eq]) continuous_id)
  have invol (t : X) : f (f t) = t := by
    by_cases hu : t ∈ U
    · simp [f, piecewise, hu, disj _ (move _ hu), move _ hu]
    by_cases hv : t ∈ V
    · have hv' : h.symm t ∈ U := hv
      simp [f, piecewise, hu, hv, hv']
    · simp [f, piecewise, hu, hv]
  let k : X ≃ₜ X := ⟨⟨f, f, invol, invol⟩, cont, cont⟩
  have invC (t : X) : t ∈ C ↔ k t ∈ C := by
    change t ∈ C ↔ f t ∈ C
    by_cases hu : t ∈ U
    · simp [f, hu, hu.1.1, (hUV _ (move _ hu)).1]
    by_cases hv : t ∈ V
    · have hv' : h.symm t ∈ U := hv
      simp [f, piecewise, hu, hv, (hUV _ hv).1, hv'.1.1]
    · simp [f, piecewise, hu, hv]
  exact ⟨k.subtype invC, Subtype.ext (by change f x = ↑y; simp [f, hxU, hxy])⟩

private theorem orbit_clopen {X : Type u} [TopologicalSpace X] [OpenOrbitsSpace X] (x : X) :
    IsClopen (cdhOrbit x) := by
  refine ⟨isOpen_compl_iff.mp ?_, OpenOrbitsSpace.out x⟩
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  refine Filter.mem_of_superset ((OpenOrbitsSpace.out y).mem_nhds ⟨Homeomorph.refl X, rfl⟩) ?_
  rintro z ⟨h, rfl⟩ ⟨g, hg⟩
  exact hy ⟨g.trans h.symm, by simp [hg]⟩

private theorem restrictOrbit {X : Type u} [TopologicalSpace X] [OpenOrbitsSpace X]
    {C : Set X} (hC : IsClopen C) (x y : C) (hy : ↑y ∈ cdhOrbit (x : X)) :
    ∃ k : C ≃ₜ C, k x = y := by
  classical
  let D := C ∩ cdhOrbit (x : X)
  have hD : IsClopen D := hC.inter (orbit_clopen _)
  have hxD : ↑x ∈ D := ⟨x.property, Homeomorph.refl X, rfl⟩
  have hyD : ↑y ∈ D := ⟨y.property, hy⟩
  obtain ⟨h, hxy⟩ := hy
  by_cases split : ∃ (S : Set X) (z : X), IsClopen S ∧ z ∈ D ∧ ↑x ∈ S ∧ z ∉ S
  · obtain ⟨S, z, hS, hzD, hxS, hzS⟩ := split
    by_cases hyS : ↑y ∈ S
    · obtain ⟨g, hg⟩ := hzD.2
      let z' : C := ⟨z, hzD.1⟩
      obtain ⟨a, ha⟩ := exchange (x := x) (y := z') hC g hg hS hxS hzS
      obtain ⟨b, hb⟩ := exchange (x := y) (y := z') hC (h.symm.trans g)
        (by simp [← hxy, hg, z']) hS hyS hzS
      exact ⟨a.trans b.symm, by simp [ha, ← hb]⟩
    · exact exchange hC h hxy hS hxS hyS
  · have all_mem {S : Set X} (hs : IsClopen S) (hxS : ↑x ∈ S) : D ⊆ S := by
      intro z hz
      by_contra h
      exact split ⟨S, z, hs, hz, hxS, h⟩
    have same {S : Set X} (hs : IsClopen S) (hyS : ↑y ∈ S) : ↑x ∈ S := by
      by_contra hxS
      exact (all_mem hs.compl hxS hyD) hyS
    have forward : D ⊆ h ⁻¹' D := all_mem (hD.preimage h.continuous) (by simpa [hxy] using hyD)
    have backward : D ⊆ h.symm ⁻¹' D := all_mem (hD.preimage h.symm.continuous)
      (same (hD.preimage h.symm.continuous) (by simpa [← hxy] using hxD))
    exact localize h hD inter_subset_left
      (fun t ↦ ⟨fun ht ↦ forward ht, fun ht ↦ by simpa using backward ht⟩) hxD hxy

/-- A clopen subspace of a space with open homeomorphism orbits has open homeomorphism orbits. -/
theorem openOrbitsSpace_of_isClopen {X : Type u} [TopologicalSpace X] [OpenOrbitsSpace X]
    {C : Set X} (hC : IsClopen C) : OpenOrbitsSpace C := by
  refine ⟨fun x ↦ isOpen_iff_mem_nhds.mpr fun y ⟨h, hxy⟩ ↦ ?_⟩
  have ho := (orbit_clopen (y : X)).isOpen.preimage (continuous_subtype_val (p := (· ∈ C)))
  refine Filter.mem_of_superset (ho.mem_nhds (x := y) ⟨Homeomorph.refl X, rfl⟩) ?_
  intro z hz
  obtain ⟨k, hk⟩ := restrictOrbit hC y z hz
  exact ⟨h.trans k, by simp [hxy, hk]⟩

/-- A disjoint sum `X ⊕ Y` has open homeomorphism orbits if and only if both `X` and `Y` do. -/
theorem openOrbitsSpace_sum_iff {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    OpenOrbitsSpace (X ⊕ Y) ↔ OpenOrbitsSpace X ∧ OpenOrbitsSpace Y := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hX, hY⟩ ↦ TopologyByExample.HomeoGroups.sum_openOrbits⟩
  · exact (Homeomorph.openOrbitsSpace_iff
      (IsOpenEmbedding.inl (Y := Y)).isEmbedding.toHomeomorph).mpr
      (openOrbitsSpace_of_isClopen isClopen_range_inl)
  · exact (Homeomorph.openOrbitsSpace_iff
      (IsOpenEmbedding.inr (X := X)).isEmbedding.toHomeomorph).mpr
      (openOrbitsSpace_of_isClopen isClopen_range_inr)

end SumOpenOrbits

/-! ### 7. Gryzlov's theorem for compact first-countable `T₁` spaces (TBE-OP-4851) -/

section Gryzlov

private theorem eq_univ_of_closed {X : Type u} [TopologicalSpace X] [CompactSpace X] [T1Space X]
    {M : Set X} (B : X → ℕ → Set X) (hBo : ∀ x n, IsOpen (B x n)) (hBx : ∀ x n, x ∈ B x n)
    (hBb : ∀ x, ∀ V ∈ 𝓝 x, ∃ n, B x n ⊆ V)
    (ha : ∀ s : Finset (X × ℕ), (∀ p ∈ s, p.1 ∈ M) → (⋃ p ∈ s, B p.1 p.2) ≠ univ →
      ∃ w ∈ M, w ∉ ⋃ p ∈ s, B p.1 p.2)
    (hb : ∀ f : ℕ → X, (∀ n, f n ∈ M) → ∃ z ∈ M, MapClusterPt z atTop f) : M = univ := by
  classical
  by_contra hne
  obtain ⟨q, hq⟩ := nonempty_compl.2 hne
  have havoid : ∀ y : M, ∃ n, q ∉ B y n := fun y ↦ by
    obtain ⟨n, hn⟩ := hBb y.val {q}ᶜ
      (isOpen_compl_singleton.mem_nhds fun h ↦ hq (h ▸ y.property))
    exact ⟨n, fun h ↦ hn h rfl⟩
  choose idx hidx using havoid
  let g : M → Set X := fun y ↦ (B y (idx y))ᶜ
  let P : Set (Set (Set X)) :=
    {𝒦 | (∀ K ∈ 𝒦, IsClosed K) ∧ ∀ t : Finset (Set X), ↑t ⊆ 𝒦 → (M ∩ ⋂₀ ↑t).Nonempty}
  have hK₀ : range g ∈ P := by
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact (hBo _ _).isClosed_compl
    · rw [← image_univ] at ht
      obtain ⟨t', -, rfl⟩ := Finset.subset_set_image_iff.1 ht
      by_contra hempty
      let s : Finset (X × ℕ) := t'.image fun y ↦ (y.val, idx y)
      have hsM : ∀ p ∈ s, p.1 ∈ M := by
        intro p hp
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hp
        exact y.property
      have hsq : (⋃ p ∈ s, B p.1 p.2) ≠ univ := by
        intro h
        have hqU : q ∈ ⋃ p ∈ s, B p.1 p.2 := h ▸ mem_univ q
        obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hqU
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hp
        exact hidx y hqp
      obtain ⟨w, hwM, hw⟩ := ha s hsM hsq
      refine hempty ⟨w, hwM, ?_⟩
      simp only [Finset.coe_image, sInter_image, mem_iInter₂]
      intro y hy hwy
      exact hw (mem_iUnion₂.2 ⟨(y.val, idx y), Finset.mem_image_of_mem _ hy, hwy⟩)
  obtain ⟨𝒦, h𝒦₀, h𝒦⟩ := zorn_subset_nonempty P (fun c hcP hc hcn ↦ by
    refine ⟨⋃₀ c, ⟨fun K hK ↦ ?_, fun t ht ↦ ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · obtain ⟨𝒦, h𝒦c, hK𝒦⟩ := mem_sUnion.1 hK
      exact (hcP h𝒦c).1 K hK𝒦
    · obtain ⟨𝒦, h𝒦c, ht𝒦⟩ := hc.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hcn
        t.finite_toSet ht
      exact (hcP h𝒦c).2 t ht𝒦) (range g) hK₀
  have h𝒦P : 𝒦 ∈ P := h𝒦.prop
  let ι := {t : Finset (Set X) // ↑t ⊆ 𝒦}
  let F : Filter X := ⨅ t : ι, 𝓟 (M ∩ ⋂₀ ↑t.val)
  have : Nonempty ι := ⟨⟨∅, by simp⟩⟩
  have hF : NeBot F := by
    refine iInf_neBot_of_directed' (fun t₁ t₂ ↦ ?_) fun t ↦ ?_
    · refine ⟨⟨t₁.val ∪ t₂.val, ?_⟩, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact union_subset t₁.property t₂.property
      · refine principal_mono.2 (inter_subset_inter_right _ (sInter_subset_sInter ?_))
        simp
      · refine principal_mono.2 (inter_subset_inter_right _ (sInter_subset_sInter ?_))
        simp
    · exact principal_neBot_iff.2 (h𝒦P.2 t.val t.property)
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace F
  have hyc : ∀ t : Finset (Set X), ↑t ⊆ 𝒦 → y ∈ closure (M ∩ ⋂₀ ↑t) := fun t ht ↦
    hy.mem_closure_of_mem _ (mem_iInf_of_mem (⟨t, ht⟩ : ι) (mem_principal_self _))
  have hnot : ∀ n, (B y n)ᶜ ∉ 𝒦 := by
    intro n hn
    have h1 := hyc {(B y n)ᶜ} (by simpa using hn)
    simp only [Finset.coe_singleton, sInter_singleton] at h1
    exact closure_minimal inter_subset_right (hBo y n).isClosed_compl h1 (hBx y n)
  have hyM : y ∉ M := fun hyM ↦ hnot (idx ⟨y, hyM⟩) (h𝒦₀ ⟨⟨y, hyM⟩, rfl⟩)
  have hsep : ∀ n, ∃ t : Finset (Set X), ↑t ⊆ 𝒦 ∧ M ∩ ⋂₀ ↑t ⊆ B y n := by
    intro n
    by_contra hcon
    push Not at hcon
    refine hnot n (h𝒦.2 ⟨fun K hK ↦ ?_, fun t ht ↦ ?_⟩ (subset_insert _ _) (mem_insert _ _))
    · rcases hK with rfl | hK
      · exact (hBo y n).isClosed_compl
      · exact h𝒦P.1 K hK
    · have ht' : ↑(t.erase (B y n)ᶜ) ⊆ 𝒦 := by
        intro K hK
        rw [Finset.coe_erase] at hK
        exact (ht hK.1).resolve_left hK.2
      obtain ⟨w, ⟨hwM, hw⟩, hwB⟩ := not_subset.1 (hcon _ ht')
      refine ⟨w, hwM, fun K hK ↦ ?_⟩
      by_cases hKe : K = (B y n)ᶜ
      · exact hKe ▸ hwB
      · exact hw K (Finset.mem_erase.2 ⟨hKe, hK⟩)
  choose t ht htB using hsep
  let T : ℕ → Finset (Set X) := fun n ↦ (Finset.range (n + 1)).biUnion t
  have hT : ∀ n, ↑(T n) ⊆ 𝒦 := by
    intro n K hK
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hK
    exact ht k hk
  choose z hzM hzT using fun n ↦ h𝒦P.2 (T n) (hT n)
  obtain ⟨zl, hzlM, hzl⟩ := hb z hzM
  have hzlB : ∀ n, zl ∈ B y n := by
    intro n
    refine htB n ⟨hzlM, fun K hK ↦ ?_⟩
    have hKc : IsClosed K := h𝒦P.1 K (ht n hK)
    have hev : K ∈ map z atTop := by
      refine mem_map.2 (mem_atTop_sets.2 ⟨n, fun m hm ↦ hzT m K ?_⟩)
      exact Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (by omega), hK⟩
    exact hKc.closure_eq ▸ hzl.mem_closure_of_mem _ hev
  have hzy : zl = y := by
    by_contra hne'
    obtain ⟨n, hn⟩ := hBb y {zl}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hne'))
    exact hn (hzlB n) rfl
  exact hyM (hzy ▸ hzlM)

private theorem mk_iUnion_le_mul_u {ι : Type} {α : Type u} (f : ι → Set α) {c : Cardinal.{u}}
    (hc : ∀ i, #(f i) ≤ c) : #(⋃ i, f i) ≤ Cardinal.lift.{u, 0} #ι * c := by
  have h1 : (⋃ i : ι, f i) = ⋃ i : ULift.{u} ι, f i.down := by
    ext x; simp
  rw [h1]
  refine mk_iUnion_le_sum_mk.trans ?_
  calc
    Cardinal.sum (fun i : ULift.{u} ι ↦ #(f i.down)) ≤ Cardinal.sum (fun _ : ULift.{u} ι ↦ c) :=
      Cardinal.sum_le_sum _ _ fun i ↦ hc i.down
    _ = #(ULift.{u} ι) * c := by simp
    _ = Cardinal.lift.{u, 0} #ι * c := by rw [mk_uLift]

private theorem mk_finset_le_continuum_u {α : Type u} (hα : #α ≤ 𝔠) : #(Finset α) ≤ 𝔠 := by
  by_cases hinf : Infinite α
  · rw [mk_finset_of_infinite]
    exact hα
  · have : Finite α := not_infinite_iff_finite.1 hinf
    exact mk_le_aleph0.trans aleph0_lt_continuum.le

private theorem lift_omegaOne_le_continuum : Cardinal.lift.{u, 0} #OmegaOne ≤ 𝔠 := by
  have hmk : #OmegaOne ≤ (𝔠 : Cardinal.{0}) := by
    have h : #OmegaOne = aleph 1 := by
      change #(ω₁ : Ordinal.{0}).ToType = _
      rw [mk_toType, Ordinal.card_omega]
    rw [h]
    exact aleph_one_le_continuum
  have h1 := Cardinal.lift_le.{u, 0}.2 hmk
  rwa [Cardinal.lift_continuum] at h1

/-- **Gryzlov's theorem** for first-countable spaces: every compact, first-countable `T₁` space
has cardinality at most `𝔠`. -/
theorem gryzlov_compact_firstCountable_t1_card_le_continuum {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T1Space X] [FirstCountableTopology X] : #X ≤ 𝔠 := by
  classical
  cases isEmpty_or_nonempty X with
  | inl he => simp
  | inr hn =>
  obtain ⟨x₀⟩ := hn
  have hbase : ∀ x : X, ∃ B : ℕ → Set X, (∀ n, IsOpen (B n) ∧ x ∈ B n) ∧
      ∀ V ∈ 𝓝 x, ∃ n, B n ⊆ V := by
    intro x
    obtain ⟨u, hu⟩ := Filter.exists_antitone_basis (𝓝 x)
    choose B hBu hBo hxB using fun n ↦ mem_nhds_iff.1 (hu.mem n)
    refine ⟨B, fun n ↦ ⟨hBo n, hxB n⟩, fun V hV ↦ ?_⟩
    obtain ⟨n, hn⟩ := hu.mem_iff.1 hV
    exact ⟨n, (hBu n).trans hn⟩
  choose B hB hBb using hbase
  let pick : Finset (X × ℕ) → X := fun s ↦
    if h : (⋃ p ∈ s, B p.1 p.2) ≠ univ then Classical.choose (nonempty_compl.2 h) else x₀
  have hpick : ∀ s : Finset (X × ℕ), (⋃ p ∈ s, B p.1 p.2) ≠ univ →
      pick s ∉ ⋃ p ∈ s, B p.1 p.2 := fun s h ↦ by
    simp only [pick, dite_eq_left_of_eq_true (eq_true h)]
    exact Classical.choose_spec (nonempty_compl.2 h)
  let clu : (ℕ → X) → X := fun f ↦ Classical.choose (exists_clusterPt_of_compactSpace (map f atTop))
  have hclu : ∀ f : ℕ → X, MapClusterPt (clu f) atTop f := fun f ↦
    Classical.choose_spec (exists_clusterPt_of_compactSpace (map f atTop))
  let step : Set X → Set X := fun S ↦
    S ∪ range (fun u : Finset (↥S × ℕ) ↦ pick (u.image fun p ↦ (p.1.val, p.2))) ∪
      range (fun f : ℕ → ↥S ↦ clu fun n ↦ (f n).val)
  let F : OmegaOne → Set X :=
    WellFounded.fix (wellFounded_lt (α := OmegaOne)) fun α rec ↦
      step (⋃ β : Iio α, rec β.val β.property)
  have hF_eq : ∀ α : OmegaOne, F α = step (⋃ β : Iio α, F β.val) := fun α ↦ by
    dsimp only [F]
    rw [WellFounded.fix_eq]
  have hstep_sub : ∀ S : Set X, S ⊆ step S := fun S ↦ subset_union_left.trans subset_union_left
  have hF_sub : ∀ {β α : OmegaOne}, β < α → F β ⊆ F α := fun {β α} hβα ↦ by
    rw [hF_eq α]
    exact (subset_iUnion (fun γ : Iio α ↦ F γ.val) ⟨β, hβα⟩).trans (hstep_sub _)
  have hF_mono : Monotone F := fun β α hle ↦ by
    rcases hle.lt_or_eq with hlt | rfl
    · exact hF_sub hlt
    · exact Subset.rfl
  have hc_add : (𝔠 : Cardinal.{u}) + 𝔠 = 𝔠 := add_eq_self aleph0_lt_continuum.le
  have hc_mul : (𝔠 : Cardinal.{u}) * 𝔠 = 𝔠 := mul_eq_self aleph0_lt_continuum.le
  have hF_card : ∀ α : OmegaOne, #(F α) ≤ 𝔠 := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rw [hF_eq α]
      set S : Set X := ⋃ β : Iio α, F β.val
      have hIio : Cardinal.lift.{u, 0} #(Iio α) ≤ ℵ₀ := by
        have h0 : #(Iio α) ≤ (ℵ₀ : Cardinal.{0}) :=
          le_aleph0_iff_set_countable.2 (OmegaOne.countable_Iio α)
        simpa using Cardinal.lift_le.{u, 0}.2 h0
      have hS : #S ≤ 𝔠 := by
        calc
          #S ≤ Cardinal.lift.{u, 0} #(Iio α) * 𝔠 := mk_iUnion_le_mul_u _ fun β ↦ ih β.val β.property
          _ ≤ ℵ₀ * 𝔠 := mul_le_mul' hIio le_rfl
          _ ≤ 𝔠 * 𝔠 := mul_le_mul' aleph0_lt_continuum.le le_rfl
          _ = 𝔠 := hc_mul
      have hprod : #(↥S × ℕ) ≤ 𝔠 := by
        rw [mk_prod, lift_id', mk_nat, lift_aleph0]
        calc
          #S * ℵ₀ ≤ 𝔠 * 𝔠 := mul_le_mul' hS aleph0_lt_continuum.le
          _ = 𝔠 := hc_mul
      have hseq : #(ℕ → ↥S) ≤ 𝔠 := by
        rw [mk_arrow, lift_id', mk_nat, lift_aleph0]
        calc
          #S ^ ℵ₀ ≤ 𝔠 ^ ℵ₀ := power_le_power_right hS
          _ = 𝔠 := continuum_power_aleph0
      calc
        #(step S) ≤ #((S ∪ range (fun u : Finset (↥S × ℕ) ↦
              pick (u.image fun p ↦ (p.1.val, p.2))) : Set X)) +
            #(range (fun f : ℕ → ↥S ↦ clu fun n ↦ (f n).val)) := mk_union_le _ _
        _ ≤ (#S + #(Finset (↥S × ℕ))) + #(ℕ → ↥S) :=
            add_le_add ((mk_union_le _ _).trans (add_le_add le_rfl mk_range_le)) mk_range_le
        _ ≤ (𝔠 + 𝔠) + 𝔠 := add_le_add (add_le_add hS (mk_finset_le_continuum_u hprod)) hseq
        _ = 𝔠 := by rw [hc_add, hc_add]
  let M : Set X := ⋃ α : OmegaOne, F α
  have hcount : ∀ {ι : Type u} [Countable ι] (x : ι → X), (∀ i, x i ∈ M) →
      ∃ γ : OmegaOne, ∀ i, x i ∈ ⋃ β : Iio (Order.succ γ), F β.val := by
    intro ι _ x hx
    choose α hα using fun i ↦ mem_iUnion.1 (hx i)
    obtain ⟨γ, hγ⟩ := OmegaOne.bddAbove_of_countable (countable_range α)
    exact ⟨γ, fun i ↦ mem_iUnion.2 ⟨⟨γ, Order.lt_succ γ⟩, hF_mono (hγ ⟨i, rfl⟩) (hα i)⟩⟩
  have hMstep : ∀ γ : OmegaOne, step (⋃ β : Iio (Order.succ γ), F β.val) ⊆ M := fun γ ↦ by
    rw [← hF_eq]
    exact subset_iUnion F _
  have hMU : M = univ := by
    refine eq_univ_of_closed B (fun x n ↦ (hB x n).1) (fun x n ↦ (hB x n).2) hBb
      (fun s hs hsU ↦ ?_) (fun f hf ↦ ?_)
    · obtain ⟨γ, hγ⟩ := hcount (fun p : s ↦ p.val.1) fun p ↦ hs p.val p.property
      set S : Set X := ⋃ β : Iio (Order.succ γ), F β.val
      let u : Finset (↥S × ℕ) := s.attach.image fun p ↦ (⟨p.val.1, hγ p⟩, p.val.2)
      have hu : u.image (fun p ↦ (p.1.val, p.2)) = s := by
        ext p
        simp only [u, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
          exact q.property
        · intro hp
          exact ⟨_, ⟨⟨p, hp⟩, rfl⟩, rfl⟩
      refine ⟨pick s, hMstep γ (subset_union_left (subset_union_right ⟨u, ?_⟩)), hpick s hsU⟩
      exact congrArg pick hu
    · obtain ⟨γ, hγ⟩ := hcount (fun n : ULift.{u} ℕ ↦ f n.down) (fun n ↦ hf n.down)
      refine ⟨clu f, hMstep γ (subset_union_right ⟨fun n ↦ ⟨f n, hγ ⟨n⟩⟩, rfl⟩), hclu f⟩
  calc
    #X = #(univ : Set X) := mk_univ.symm
    _ = #M := by rw [hMU]
    _ ≤ Cardinal.lift.{u, 0} #OmegaOne * 𝔠 := mk_iUnion_le_mul_u F hF_card
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' lift_omegaOne_le_continuum le_rfl
    _ = 𝔠 := hc_mul

end Gryzlov

/-! ### 8. Classical general theorems re-exported from solved open problems -/

/-- **De la Vega's theorem** (`TBE-OP-0080`): every compact Hausdorff homogeneous space of
countable tightness has cardinality at most `𝔠`. -/
theorem deLaVega_compact_t2_homogeneous_countablyTight_card_le_continuum
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [CountablyTightSpace X] [HomogeneousSpace X] : #X ≤ 𝔠 :=
  TopologyByExample.OpenProblems.Solutions.TbeOp0080.mk_le_continuum_of_isHomogeneousSpace
    fun x y ↦ HomogeneousSpace.out x y

/-- **Morita's conjecture M(a)** (`TBE-OP-0019`, Atsuji–Rudin): a normal `T₁` space whose product
with every normal `T₁` space is normal must be discrete. -/
theorem morita_M_a :
    TopologyByExample.OpenProblems.SetTheoreticFlagship.MoritaConjectureA :=
  TopologyByExample.OpenProblems.Solutions.TbeOp0019.proved

/-- **Morita's conjecture M(b)** (`TBE-OP-0042`, Balogh–Rudin–Chiba–Przymusiński): a normal `T₁`
space whose product with every normal `T₁` P-space is normal must be metrizable. -/
theorem morita_M_b :
    TopologyByExample.OpenProblems.SetTheoreticFlagship.MoritaConjectureB :=
  TopologyByExample.Morita.moritaConjectureB

/-- **Morita's conjecture M(c)** (`TBE-OP-0066`, Chiba–Przymusiński–Rudin): a normal `T₁` space
whose product with every normal `T₁` countably paracompact space is normal must be metrizable and
σ-locally compact. -/
theorem morita_M_c :
    TopologyByExample.OpenProblems.SetTheoreticFlagship.MoritaConjectureC :=
  TopologyByExample.Morita.moritaConjectureC

end TopologyByExample.OpenProblemTheorems
