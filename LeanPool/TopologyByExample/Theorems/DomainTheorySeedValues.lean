/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.CircleTwoOrigins
public import LeanPool.TopologyByExample.Spaces.CocountableReals
public import LeanPool.TopologyByExample.Spaces.CofiniteNat
public import LeanPool.TopologyByExample.Spaces.CofiniteReal
public import LeanPool.TopologyByExample.Spaces.DiscreteReals
public import LeanPool.TopologyByExample.Spaces.DivisorTopology
public import LeanPool.TopologyByExample.Spaces.DomainTheorySpaces
public import LeanPool.TopologyByExample.Spaces.EitherOr
public import LeanPool.TopologyByExample.Spaces.FreeUltrafilterTopology
public import LeanPool.TopologyByExample.Spaces.KhalimskyLine
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.OpcArensFort
public import LeanPool.TopologyByExample.Spaces.OpcSequentialFan
public import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.PrimeIdealTopology
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Spaces.TwoLimitSequence
public import LeanPool.TopologyByExample.Theorems.ClosedRayTopologies
public import LeanPool.TopologyByExample.Theorems.DomainTheoryCore
public import LeanPool.TopologyByExample.Theorems.DomainTheoryLandmarks
public import LeanPool.TopologyByExample.Theorems.DomainTheoryOperatorTransfers
public import LeanPool.TopologyByExample.Theorems.DomainTheoryProperties
public import LeanPool.TopologyByExample.Theorems.LinesWithOrigins
public import LeanPool.TopologyByExample.Theorems.ParticularPointTopologies

/-!
# Domain-theory study values on existing repository spaces

This file proves the non-Hausdorff topology and domain-theory study properties
(`SoberSpace`, `WellFilteredSpace`, `DSpace`, `TDSpace`, `ScottTopologySpace`, `BSpace`,
`CSpace`, `CoreCompactSpace`, `PrespectralSpace`, `CoherentSpace`, `NoetherianSpace`,
`KCSpace`, `LocallyCompactSpace`, `BaireSpace`, etc.) for sixteen existing topological spaces
in `TopologyByExample`:

1. `PrimeSpectrum ℤ` (via a homeomorphism `primeSpectrumIntHomeomorphSpecInt` with `SpecIntSpace`)
2. `KhalimskyLine`
3. `DivisorTopology`
4. `ClosedExtension ℕ` and `ClosedExtension (WithDiscreteTopology ℝ)`
5. `OpenExtension (WithDiscreteTopology ℝ)` and `OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool`
6. `PosetTwoZeros`
7. `Topology.WithUpperSet (Set.Icc (0 : ℚ) 1)`
8. `Topology.WithUpperSet OmegaOne`
9. `CofiniteTopology ℕ` and `CofiniteTopology ℝ`
10. `CocountableTopology ℝ`
11. `UltrafilterTopology (Filter.hyperfilter ℕ)`
12. `LineWithOrigins Bool`
13. `CircleTwoOrigins` and `Telophase`
14. `TwoLimitSequence`
15. `OnePoint ArensFort` and `OnePoint SequentialFan`
16. `KhalimskyOmegaOne`

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.DomainTheorySeedValues

/-! ### Shared helper theorems -/

section Helpers

private theorem soberSpace_of_t0_of_scattered {X : Type*} [TopologicalSpace X]
    [T0Space X] [ScatteredSpace X] : SoberSpace X where
  toT0Space := inferInstance
  sober {F} hFirr hFcl := by
    obtain ⟨x, hxF, U, hUnhds, hUF⟩ :=
      scatteredSpace_iff_exists_isolated.1 ‹ScatteredSpace X› F hFirr.nonempty
    obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.1 hUnhds
    have hcov : F ⊆ closure ({x} : Set X) ∪ Vᶜ := fun y hyF ↦ by
      by_cases hyV : y ∈ V
      · exact Or.inl (subset_closure (hUF ⟨hVU hyV, hyF⟩))
      · exact Or.inr hyV
    rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hFirr.isPreirreducible)
        (closure ({x} : Set X)) Vᶜ isClosed_closure hVopen.isClosed_compl hcov with h1 | h2
    · exact ⟨x, subset_antisymm (closure_minimal (singleton_subset_iff.2 hxF) hFcl) h1⟩
    · exact (h2 hxF hxV).elim

private theorem prespectralSpace_of_noetherianSpace {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] : PrespectralSpace X where
  isTopologicalBasis :=
    isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun _ U hx hU ↦
      ⟨U, ⟨hU, NoetherianSpace.isCompact U⟩, hx, Subset.rfl⟩

private theorem locallyCompactSpace_of_prespectralSpace {X : Type*} [TopologicalSpace X]
    [PrespectralSpace X] : LocallyCompactSpace X where
  local_compact_nhds x n hn := by
    obtain ⟨U, hUn, hU, hxU⟩ := mem_nhds_iff.1 hn
    obtain ⟨K, ⟨hKopen, hKcomp⟩, hxK, hKU⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxU hU
    exact ⟨K, hKopen.mem_nhds hxK, hKU.trans hUn, hKcomp⟩

private theorem kcSpace_of_t1_of_anticompact {X : Type*} [TopologicalSpace X]
    [T1Space X] [AnticompactSpace X] : KCSpace X where
  isClosed_of_isCompact K hK := (AnticompactSpace.finite_of_isCompact K hK).isClosed

private theorem not_soberSpace_of_t1_of_preirreducible_of_nontrivial {X : Type*}
    [TopologicalSpace X] [T1Space X] [PreirreducibleSpace X] [Nontrivial X] :
    ¬SoberSpace X := fun h ↦ by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hirr : IsIrreducible (univ : Set X) :=
    ⟨⟨x, trivial⟩, PreirreducibleSpace.isPreirreducible_univ⟩
  obtain ⟨g, hg⟩ := h.toQuasiSober.sober hirr isClosed_univ
  have hcl : closure ({g} : Set X) = {g} := isClosed_singleton.closure_eq
  rw [IsGenericPoint, hcl] at hg
  have hx : x = g := mem_singleton_iff.1 (hg.symm ▸ mem_univ x)
  have hy : y = g := mem_singleton_iff.1 (hg.symm ▸ mem_univ y)
  exact hxy (hx.trans hy.symm)

private theorem discrete_kcSpace {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    KCSpace X where
  isClosed_of_isCompact K _ := isClosed_discrete K

private theorem discrete_coherentSpace {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    CoherentSpace X :=
  have := discrete_kcSpace (X := X)
  coherentSpace_of_kcSpace

private theorem discrete_dSpace {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    DSpace X :=
  dSpace_of_t1Space

private theorem discrete_soberSpace {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    SoberSpace X :=
  soberSpace_of_t2Space

private theorem discrete_scottTopologySpace {X : Type*} [TopologicalSpace X] [DiscreteTopology X] :
    ScottTopologySpace X :=
  have : BSpace X := bSpace_of_alexandrovDiscrete
  have : CSpace X := cSpace_of_bSpace
  have : DSpace X := discrete_dSpace
  scottTopologySpace_of_cSpace_of_dSpace

private theorem not_forall_rel_succ {α : Type*} {r : α → α → Prop} (hwf : WellFounded r)
    (f : ℕ → α) (hf : ∀ n, r (f (n + 1)) (f n)) : False := by
  have hacc : ∀ x : α, Acc r x → ∀ g : ℕ → α, (∀ n, r (g (n + 1)) (g n)) → g 0 = x → False := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro g hg h0
      exact ih (g 1) (h0 ▸ hg 0) (fun n ↦ g (n + 1)) (fun n ↦ hg (n + 1)) rfl
  exact hacc (f 0) (hwf.apply (f 0)) f hf rfl

private theorem discrete_not_noetherianSpace {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [Infinite X] : ¬NoetherianSpace X := fun _ ↦
  have := discrete_kcSpace (X := X)
  have : Finite X := finite_of_noetherian_of_kcSpace
  _root_.not_finite X

private theorem withOrigins_soberSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    {p : X} {I : Type*} : SoberSpace (WithOrigins X p I) where
  toT0Space := inferInstance
  sober {F} hFirr _ := by
    obtain ⟨q₀, hq₀F⟩ := hFirr.nonempty
    obtain ⟨x₀, i, rfl⟩ := WithOrigins.exists_mk q₀
    let A : Set X := WithOrigins.chart i ⁻¹' F
    have hx₀A : x₀ ∈ A := hq₀F
    have hAirr : IsIrreducible A := by
      refine ⟨⟨x₀, hx₀A⟩, fun U V hU hV ⟨a, haA, haU⟩ ⟨b, hbA, hbV⟩ ↦ ?_⟩
      obtain ⟨z, hzF, ⟨u, huU, rfl⟩, ⟨v, hvV, huv⟩⟩ :=
        hFirr.isPreirreducible (WithOrigins.chart i '' U) (WithOrigins.chart i '' V)
          (WithOrigins.isOpenMap_chart i U hU) (WithOrigins.isOpenMap_chart i V hV)
          ⟨WithOrigins.chart i a, haA, a, haU, rfl⟩
          ⟨WithOrigins.chart i b, hbA, b, hbV, rfl⟩
      have hEq : v = u := WithOrigins.chart_injective i huv
      exact ⟨u, hzF, huU, hEq ▸ hvV⟩
    have hAsub : A ⊆ {x₀} := fun y hyA ↦ by
      by_contra hyx
      obtain ⟨U, V, hU, hV, hyU, hxV, hUV⟩ := t2_separation hyx
      obtain ⟨z, _, hzU, hzV⟩ := hAirr.isPreirreducible U V hU hV ⟨y, hyA, hyU⟩ ⟨x₀, hx₀A, hxV⟩
      exact Set.disjoint_left.1 hUV hzU hzV
    have hcov : F ⊆ {WithOrigins.mk x₀ i} ∪ (range (WithOrigins.chart i))ᶜ := fun z hzF ↦ by
      by_cases hzr : z ∈ range (WithOrigins.chart i)
      · obtain ⟨y, rfl⟩ := hzr
        have hyx : y = x₀ := mem_singleton_iff.1 (hAsub hzF)
        exact Or.inl (hyx ▸ rfl)
      · exact Or.inr hzr
    rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hFirr.isPreirreducible)
        {WithOrigins.mk x₀ i} (range (WithOrigins.chart i))ᶜ isClosed_singleton
        (WithOrigins.isOpen_range_chart i).isClosed_compl hcov with h1 | h2
    · refine ⟨WithOrigins.mk x₀ i, ?_⟩
      rw [IsGenericPoint, isClosed_singleton.closure_eq]
      exact subset_antisymm (singleton_subset_iff.2 hq₀F) h1
    · exact (h2 hq₀F ⟨x₀, rfl⟩).elim

private theorem withOrigins_not_coherentSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {p : X} [(𝓝[≠] p).NeBot] {I : Type*} [Nontrivial I] :
    ¬CoherentSpace (WithOrigins X p I) := fun _ ↦
  have : SoberSpace (WithOrigins X p I) := withOrigins_soberSpace
  have : WellFilteredSpace (WithOrigins X p I) := wellFilteredSpace_of_soberSpace
  WithOrigins.not_t2Space (X := X) (p := p) (I := I)
    t2Space_of_t1_of_wellFiltered_of_coherent_of_locallyCompact

private theorem withOrigins_not_prespectralSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] [Nontrivial X] {p : X} {I : Type*} [Nonempty I] :
    ¬PrespectralSpace (WithOrigins X p I) := fun h ↦ by
  let i : I := Classical.arbitrary I
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let V : Set X := ({y} : Set X)ᶜ
  have hVopen : IsOpen V := isClosed_singleton.isOpen_compl
  have hxV : x ∈ V := hxy
  obtain ⟨K, ⟨hKo, hKc⟩, hxK, hKU⟩ :=
    h.isTopologicalBasis.exists_subset_of_mem_open
      (show WithOrigins.chart i x ∈ WithOrigins.chart i '' V from ⟨x, hxV, rfl⟩)
      (WithOrigins.isOpenMap_chart i V hVopen)
  have hKimg : WithOrigins.chart i '' (WithOrigins.chart i ⁻¹' K) = K := by
    rw [image_preimage_eq_inter_range, inter_eq_left.2 (hKU.trans (image_subset_range _ _))]
  have hpre_comp : IsCompact (WithOrigins.chart i ⁻¹' K) :=
    (WithOrigins.isOpenEmbedding_chart i).isInducing.isCompact_iff.2 (hKimg.symm ▸ hKc)
  have hpre_clopen : IsClopen (WithOrigins.chart i ⁻¹' K) :=
    ⟨hpre_comp.isClosed, hKo.preimage (WithOrigins.continuous_chart i)⟩
  rcases isClopen_iff.1 hpre_clopen with hemp | huniv
  · exact (eq_empty_iff_forall_notMem.1 hemp x) hxK
  · have hyK : WithOrigins.chart i y ∈ K := by
      have : y ∈ WithOrigins.chart i ⁻¹' K := huniv.symm ▸ mem_univ y
      exact this
    obtain ⟨z, hzV, hzy⟩ := hKU hyK
    exact hzV (mem_singleton_iff.2 (WithOrigins.chart_injective i hzy))

private theorem withUpperSet_specLE_iff {X : Type*} [Preorder X] {a b : Topology.WithUpperSet X} :
    SpecLE a b ↔ a ≤ b := by
  rw [specLE_iff_specializes]
  exact Topology.IsUpperSet.specializes_iff_le

private theorem withUpperSet_t0Space {X : Type*} [PartialOrder X] :
    T0Space (Topology.WithUpperSet X) :=
  (t0Space_iff_inseparable _).2 fun _ _ hab ↦
    le_antisymm
      (withUpperSet_specLE_iff.1 (specLE_iff_specializes.2 hab.symm.specializes))
      (withUpperSet_specLE_iff.1 (specLE_iff_specializes.2 hab.specializes))

private theorem withUpperSet_alexandrovDiscrete {X : Type*} [Preorder X] :
    AlexandrovDiscrete (Topology.WithUpperSet X) where
  isOpen_sInter S hS := by
    rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
    intro a b hab ha U hUS
    exact Topology.IsUpperSet.isOpen_iff_isUpperSet.1 (hS U hUS) hab (ha U hUS)

private theorem withUpperSet_coherentSpace {X : Type*} [LinearOrder X] :
    CoherentSpace (Topology.WithUpperSet X) where
  isCompact_inter K₁ K₂ hK₁ hS₁ hK₂ hS₂ := by
    have hU₁ : IsUpperSet K₁ := fun a b hab ha ↦
      isSaturated_iff_forall_specLE.1 hS₁ a ha b (withUpperSet_specLE_iff.2 hab)
    have hU₂ : IsUpperSet K₂ := fun a b hab ha ↦
      isSaturated_iff_forall_specLE.1 hS₂ a ha b (withUpperSet_specLE_iff.2 hab)
    rcases hU₁.total hU₂ with h | h
    · rwa [inter_eq_left.2 h]
    · rwa [inter_eq_right.2 h]

end Helpers

/-! ### 1. `PrimeSpectrum ℤ` -/

section PrimeSpectrumInt

private theorem primeSpectrumInt_eq_generic_or_ofPrime (x : PrimeSpectrum ℤ) :
    x = PrimeIdealTopology.generic ∨
      ∃ (p : ℕ) (hp : p.Prime), x = PrimeIdealTopology.ofPrime p hp := by
  by_cases hbot : x.asIdeal = ⊥
  · exact Or.inl (PrimeSpectrum.ext hbot)
  · right
    obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal x.asIdeal
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply hbot
      rw [ha, Ideal.span_singleton_eq_bot]
    have hprime_a : Prime a :=
      (Ideal.span_singleton_prime ha0).1 (by
        have hEq : Ideal.span ({a} : Set ℤ) = x.asIdeal := ha.symm
        rw [hEq]
        exact x.isPrime)
    have hp : a.natAbs.Prime := Nat.prime_iff_prime_int.2 (by
      rcases Int.natAbs_eq a with hpos | hneg
      · rwa [← hpos]
      · have hEq : (a.natAbs : ℤ) = -a := by linarith
        rw [hEq]
        exact ⟨neg_ne_zero.2 hprime_a.ne_zero,
          fun hu ↦ hprime_a.not_isUnit (by simpa using hu.neg),
          fun x y hxy ↦ (hprime_a.dvd_or_dvd (neg_dvd.1 hxy)).imp neg_dvd.2 neg_dvd.2⟩)
    refine ⟨a.natAbs, hp, PrimeSpectrum.ext ?_⟩
    rw [ha]
    change Ideal.span ({a} : Set ℤ) = Ideal.span ({(a.natAbs : ℤ)} : Set ℤ)
    rcases Int.natAbs_eq a with hpos | hneg
    · conv_lhs => rw [hpos]
    · rw [← Ideal.span_singleton_neg, show -a = (a.natAbs : ℤ) by linarith]

private theorem ofPrime_injective {p q : ℕ} {hp : p.Prime} {hq : q.Prime}
    (h : PrimeIdealTopology.ofPrime p hp = PrimeIdealTopology.ofPrime q hq) : p = q := by
  have hEq : Ideal.span ({(p : ℤ)} : Set ℤ) = Ideal.span ({(q : ℤ)} : Set ℤ) :=
    congrArg PrimeSpectrum.asIdeal h
  have h1 : (q : ℤ) ∣ (p : ℤ) :=
    Ideal.mem_span_singleton.1 (hEq ▸ Ideal.subset_span rfl)
  have h2 : (p : ℤ) ∣ (q : ℤ) :=
    Ideal.mem_span_singleton.1 (hEq.symm ▸ Ideal.subset_span rfl)
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 h2) (Int.natCast_dvd_natCast.1 h1)

/-- Canonical bijection from `SpecIntSpace` to `PrimeSpectrum ℤ`, sending `none` to the zero
ideal and `some p` to the prime ideal `(p)`. -/
def specIntToPrimeSpectrum : SpecIntSpace → PrimeSpectrum ℤ
  | ⟨none⟩ => PrimeIdealTopology.generic
  | ⟨some p⟩ => PrimeIdealTopology.ofPrime p.val p.property

/-- `specIntToPrimeSpectrum` is bijective. -/
theorem specIntToPrimeSpectrum_bijective :
    Function.Bijective specIntToPrimeSpectrum := by
  constructor
  · rintro ⟨_ | p⟩ ⟨_ | q⟩ h
    · rfl
    · exact (PrimeIdealTopology.ofPrime_ne_generic q.val q.property h.symm).elim
    · exact (PrimeIdealTopology.ofPrime_ne_generic p.val p.property h).elim
    · exact congrArg (fun r ↦ (⟨some r⟩ : SpecIntSpace))
        (Subtype.ext (@ofPrime_injective p.val q.val p.property q.property h))
  · intro x
    rcases primeSpectrumInt_eq_generic_or_ofPrime x with rfl | ⟨p, hp, rfl⟩
    · exact ⟨⟨none⟩, rfl⟩
    · exact ⟨⟨some ⟨p, hp⟩⟩, rfl⟩

private theorem isClosed_primeSpectrumInt_iff {F : Set (PrimeSpectrum ℤ)} :
    IsClosed F ↔ F = univ ∨ (PrimeIdealTopology.generic ∉ F ∧ F.Finite) := by
  constructor
  · intro hF
    by_cases hgen : PrimeIdealTopology.generic ∈ F
    · refine Or.inl (eq_univ_of_forall fun x ↦ ?_)
      exact closure_minimal (singleton_subset_iff.2 hgen) hF
        (PrimeIdealTopology.generic_specializes x).mem_closure
    · refine Or.inr ⟨hgen, ?_⟩
      obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus F).1 hF
      have hex : ∃ n ∈ s, n ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hgen
        rw [hs, PrimeSpectrum.mem_zeroLocus]
        intro n hn
        rw [hall n hn]
        exact Submodule.zero_mem _
      obtain ⟨n, hns, hn0⟩ := hex
      let f : {p : ℕ // p ≤ n.natAbs} → Option (PrimeSpectrum ℤ) := fun p ↦
        if hp : p.val.Prime then some (PrimeIdealTopology.ofPrime p.val hp) else none
      have hfin : (range f).Finite := finite_range f
      have hsub : (Option.some '' F) ⊆ range f := by
        rintro _ ⟨x, hxF, rfl⟩
        rcases primeSpectrumInt_eq_generic_or_ofPrime x with rfl | ⟨p, hp, rfl⟩
        · exact (hgen hxF).elim
        · have hmem : n ∈ (PrimeIdealTopology.ofPrime p hp).asIdeal :=
            (PrimeSpectrum.mem_zeroLocus _ _).1 (hs ▸ hxF) hns
          have hdvd : p ∣ n.natAbs := Int.natCast_dvd.1 (Ideal.mem_span_singleton.1 hmem)
          have hle : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hn0) hdvd
          exact ⟨⟨p, hle⟩, by simp [f, hp]⟩
      exact (hfin.subset hsub).of_finite_image (Option.some_injective _).injOn
  · rintro (rfl | ⟨hgen, hFfin⟩)
    · exact isClosed_univ
    · have hEq : F = ⋃ x ∈ F, ({x} : Set (PrimeSpectrum ℤ)) := by
        ext x; simp
      rw [hEq]
      refine hFfin.isClosed_biUnion fun x hxF ↦ ?_
      rcases primeSpectrumInt_eq_generic_or_ofPrime x with rfl | ⟨p, hp, rfl⟩
      · exact (hgen hxF).elim
      · exact PrimeIdealTopology.isClosed_singleton_ofPrime p hp

/-- Homeomorphism between `PrimeSpectrum ℤ` and `SpecIntSpace`, sending the zero ideal to `none`
and each prime ideal `(p)` to `some p`. -/
noncomputable def primeSpectrumIntHomeomorphSpecInt : PrimeSpectrum ℤ ≃ₜ SpecIntSpace :=
  ((Equiv.ofBijective specIntToPrimeSpectrum specIntToPrimeSpectrum_bijective).toHomeomorph
    fun U ↦ by
      rw [← isClosed_compl_iff, ← isClosed_compl_iff, SpecIntSpace.isClosed_iff,
        isClosed_primeSpectrumInt_iff]
      change specIntToPrimeSpectrum ⁻¹' Uᶜ = univ ∨
        ((⟨none⟩ : SpecIntSpace) ∉ specIntToPrimeSpectrum ⁻¹' Uᶜ ∧
          (specIntToPrimeSpectrum ⁻¹' Uᶜ).Finite) ↔
        Uᶜ = univ ∨ (PrimeIdealTopology.generic ∉ Uᶜ ∧ Uᶜ.Finite)
      have hbij := specIntToPrimeSpectrum_bijective
      constructor
      · rintro (huniv | ⟨hnot, hfin⟩)
        · left
          refine eq_univ_of_forall fun x ↦ ?_
          obtain ⟨z, rfl⟩ := hbij.2 x
          have : z ∈ specIntToPrimeSpectrum ⁻¹' Uᶜ := huniv.symm ▸ trivial
          exact this
        · refine Or.inr ⟨hnot, ?_⟩
          have hEq : specIntToPrimeSpectrum '' (specIntToPrimeSpectrum ⁻¹' Uᶜ) = Uᶜ :=
            hbij.2.image_preimage Uᶜ
          rw [← hEq]
          exact hfin.image _
      · rintro (huniv | ⟨hnot, hfin⟩)
        · left
          rw [huniv, preimage_univ]
        · exact Or.inr ⟨hnot, hfin.preimage hbij.1.injOn⟩).symm

/-- `PrimeSpectrum ℤ` is sober. -/
theorem primeSpectrumInt_soberSpace : SoberSpace (PrimeSpectrum ℤ) :=
  (Homeomorph.soberSpace_iff primeSpectrumIntHomeomorphSpecInt).2 SpecIntSpace.instSoberSpace

/-- `PrimeSpectrum ℤ` is Noetherian. -/
theorem primeSpectrumInt_noetherianSpace : NoetherianSpace (PrimeSpectrum ℤ) :=
  (Homeomorph.noetherianSpace_iff primeSpectrumIntHomeomorphSpecInt).2
    SpecIntSpace.instNoetherianSpace

/-- `PrimeSpectrum ℤ` is not $T_D$. -/
theorem primeSpectrumInt_not_tdSpace : ¬TDSpace (PrimeSpectrum ℤ) := fun h ↦
  SpecIntSpace.not_tdSpace ((Homeomorph.tdSpace_iff primeSpectrumIntHomeomorphSpecInt).1 h)

/-- `PrimeSpectrum ℤ` is not a $C$-space. -/
theorem primeSpectrumInt_not_cSpace : ¬CSpace (PrimeSpectrum ℤ) := fun h ↦
  SpecIntSpace.not_cSpace ((Homeomorph.cSpace_iff primeSpectrumIntHomeomorphSpecInt).1 h)

/-- `PrimeSpectrum ℤ` does not have the Scott topology of its specialisation order. -/
theorem primeSpectrumInt_not_scottTopologySpace : ¬ScottTopologySpace (PrimeSpectrum ℤ) := fun h ↦
  SpecIntSpace.not_scottTopologySpace
    ((Homeomorph.scottTopologySpace_iff primeSpectrumIntHomeomorphSpecInt).1 h)

/-- `PrimeSpectrum ℤ` has a basis of compact open sets (`PrespectralSpace`). -/
theorem primeSpectrumInt_prespectralSpace : PrespectralSpace (PrimeSpectrum ℤ) :=
  (Homeomorph.prespectralSpace_iff primeSpectrumIntHomeomorphSpecInt).2
    SpecIntSpace.instPrespectralSpace

/-- `PrimeSpectrum ℤ` is coherent. -/
theorem primeSpectrumInt_coherentSpace : CoherentSpace (PrimeSpectrum ℤ) :=
  (Homeomorph.coherentSpace_iff primeSpectrumIntHomeomorphSpecInt).2 SpecIntSpace.instCoherentSpace

/-- `PrimeSpectrum ℤ` is locally compact. -/
theorem primeSpectrumInt_locallyCompactSpace : LocallyCompactSpace (PrimeSpectrum ℤ) :=
  (Homeomorph.locallyCompactSpace_iff primeSpectrumIntHomeomorphSpecInt).2
    SpecIntSpace.instLocallyCompactSpace

/-- `PrimeSpectrum ℤ` is infinite. -/
theorem primeSpectrumInt_not_finite : ¬Finite (PrimeSpectrum ℤ) := fun _ ↦
  SpecIntSpace.not_finite (Finite.of_equiv _ primeSpectrumIntHomeomorphSpecInt.toEquiv)

end PrimeSpectrumInt

/-! ### 2. `KhalimskyLine` -/

section KhalimskyLineValues

private theorem khalimskyLine_specLE_iff {a b : KhalimskyLine} : SpecLE a b ↔ a ≤ b := by
  rw [specLE_iff_specializes]
  exact Topology.IsUpperSet.specializes_iff_le

private theorem khalimskyLine_t0Space : T0Space KhalimskyLine :=
  (t0Space_iff_inseparable KhalimskyLine).2 fun _ _ hab ↦
    le_antisymm
      (khalimskyLine_specLE_iff.1 (specLE_iff_specializes.2 hab.symm.specializes))
      (khalimskyLine_specLE_iff.1 (specLE_iff_specializes.2 hab.specializes))

/-- The Khalimsky line is a $d$-space (its specialisation order has height 1). -/
theorem khalimskyLine_dSpace : DSpace KhalimskyLine := by
  have : T0Space KhalimskyLine := khalimskyLine_t0Space
  rw [alexandrov_dSpace_iff_noStrictAscChain]
  rintro ⟨f, hf⟩
  have h01 : f 0 < f 1 := lt_of_le_of_ne (khalimskyLine_specLE_iff.1 (hf 0).1) (hf 0).2
  have h12 : f 1 < f 2 := lt_of_le_of_ne (khalimskyLine_specLE_iff.1 (hf 1).1) (hf 1).2
  rw [KhalimskyLine.lt_def] at h01 h12
  omega

/-- The Khalimsky line is coherent (every compact subset is finite). -/
theorem khalimskyLine_coherentSpace : CoherentSpace KhalimskyLine where
  isCompact_inter K₁ _ hK₁ _ _ _ := by
    have hK₁fin : K₁.Finite := by
      have hcov : K₁ ⊆ ⋃ a ∈ K₁, Ici a := fun a ha ↦ mem_iUnion₂.2 ⟨a, ha, mem_Ici.2 le_rfl⟩
      obtain ⟨F, _, hFfin, hFcov⟩ :=
        hK₁.elim_finite_subcover_image (fun a _ ↦ KhalimskyLine.isOpen_Ici a) hcov
      exact (hFfin.biUnion fun a _ ↦ KhalimskyLine.finite_Ici a).subset hFcov
    exact (hK₁fin.subset inter_subset_left).isCompact

/-- The Khalimsky line is sober. -/
theorem khalimskyLine_soberSpace : SoberSpace KhalimskyLine :=
  have : BSpace KhalimskyLine := bSpace_of_alexandrovDiscrete
  have : CSpace KhalimskyLine := cSpace_of_bSpace
  have : DSpace KhalimskyLine := khalimskyLine_dSpace
  soberSpace_of_cSpace_of_dSpace

/-- The Khalimsky line has the Scott topology of its specialisation order. -/
theorem khalimskyLine_scottTopologySpace : ScottTopologySpace KhalimskyLine :=
  have : BSpace KhalimskyLine := bSpace_of_alexandrovDiscrete
  have : CSpace KhalimskyLine := cSpace_of_bSpace
  have : DSpace KhalimskyLine := khalimskyLine_dSpace
  scottTopologySpace_of_cSpace_of_dSpace

/-- The Khalimsky line is infinite. -/
theorem khalimskyLine_not_finite : ¬Finite KhalimskyLine := fun _ ↦
  KhalimskyLine.infinite_setOf_even (Set.toFinite _)

/-- The Khalimsky line is not Noetherian. -/
theorem khalimskyLine_not_noetherianSpace : ¬NoetherianSpace KhalimskyLine := fun _ ↦
  have : DSpace KhalimskyLine := khalimskyLine_dSpace
  khalimskyLine_not_finite finite_of_noetherian_of_alexandrov_of_dSpace

end KhalimskyLineValues

/-! ### 3. `DivisorTopology` -/

section DivisorTopologyValues

private theorem divisorTopology_specLE_iff {a b : DivisorTopology} :
    SpecLE a b ↔ b.val ∣ a.val := by
  change a ∈ closure ({b} : Set DivisorTopology) ↔ b.val ∣ a.val
  rw [DivisorTopology.closure_singleton]
  rfl

private theorem divisorTopology_t0Space : T0Space DivisorTopology :=
  (t0Space_iff_inseparable DivisorTopology).2 fun _ _ hab ↦
    DivisorTopology.ext (Nat.dvd_antisymm
      (divisorTopology_specLE_iff.1 (specLE_iff_specializes.2 hab.specializes))
      (divisorTopology_specLE_iff.1 (specLE_iff_specializes.2 hab.symm.specializes)))

/-- The divisor topology is a $d$-space: its specialisation order is reverse divisibility, which
has no infinite strictly ascending chain. -/
theorem divisorTopology_dSpace : DSpace DivisorTopology := by
  have : T0Space DivisorTopology := divisorTopology_t0Space
  rw [alexandrov_dSpace_iff_noStrictAscChain]
  rintro ⟨f, hf⟩
  have hlt : ∀ n : ℕ, (f (n + 1)).val < (f n).val := fun n ↦ by
    have hdvd : (f (n + 1)).val ∣ (f n).val := divisorTopology_specLE_iff.1 (hf n).1
    have hle : (f (n + 1)).val ≤ (f n).val := Nat.le_of_dvd (f n).val_pos hdvd
    exact lt_of_le_of_ne hle fun hEq ↦ (hf n).2 (DivisorTopology.ext hEq.symm)
  exact not_forall_rel_succ wellFounded_lt (fun n ↦ (f n).val) hlt

/-- The divisor topology is coherent (every compact subset is finite). -/
theorem divisorTopology_coherentSpace : CoherentSpace DivisorTopology where
  isCompact_inter K₁ _ hK₁ _ _ _ :=
    ((DivisorTopology.anticompactSpace.finite_of_isCompact K₁ hK₁).subset
      inter_subset_left).isCompact

/-- The divisor topology has the Scott topology of its specialisation order. -/
theorem divisorTopology_scottTopologySpace : ScottTopologySpace DivisorTopology :=
  have : BSpace DivisorTopology := bSpace_of_alexandrovDiscrete
  have : CSpace DivisorTopology := cSpace_of_bSpace
  have : DSpace DivisorTopology := divisorTopology_dSpace
  scottTopologySpace_of_cSpace_of_dSpace

/-- The divisor topology is sober. -/
theorem divisorTopology_soberSpace : SoberSpace DivisorTopology :=
  have : BSpace DivisorTopology := bSpace_of_alexandrovDiscrete
  have : CSpace DivisorTopology := cSpace_of_bSpace
  have : DSpace DivisorTopology := divisorTopology_dSpace
  soberSpace_of_cSpace_of_dSpace

/-- The divisor topology is infinite. -/
theorem divisorTopology_not_finite : ¬Finite DivisorTopology := fun _ ↦
  DivisorTopology.infinite_Ici_two (Set.toFinite _)

/-- The divisor topology is not Noetherian. -/
theorem divisorTopology_not_noetherianSpace : ¬NoetherianSpace DivisorTopology := fun _ ↦
  have : DSpace DivisorTopology := divisorTopology_dSpace
  divisorTopology_not_finite finite_of_noetherian_of_alexandrov_of_dSpace

end DivisorTopologyValues

/-! ### 4. `ClosedExtension ℕ` and `ClosedExtension (WithDiscreteTopology ℝ)` -/

section ParticularPointValues

/-- The countable particular point topology `ClosedExtension ℕ` is a $d$-space. -/
theorem particularPointCountable_dSpace : DSpace (ClosedExtension ℕ) :=
  ClosedExtension.dSpace_iff.2 discrete_dSpace

/-- The countable particular point topology `ClosedExtension ℕ` is coherent. -/
theorem particularPointCountable_coherentSpace : CoherentSpace (ClosedExtension ℕ) :=
  ClosedExtension.coherentSpace_iff.2 discrete_coherentSpace

/-- The countable particular point topology `ClosedExtension ℕ` is sober. -/
theorem particularPointCountable_soberSpace : SoberSpace (ClosedExtension ℕ) :=
  ClosedExtension.soberSpace_iff.2 discrete_soberSpace

/-- The countable particular point topology `ClosedExtension ℕ` has the Scott topology. -/
theorem particularPointCountable_scottTopologySpace : ScottTopologySpace (ClosedExtension ℕ) :=
  have : ScottTopologySpace ℕ := discrete_scottTopologySpace
  have : DSpace ℕ := discrete_dSpace
  ClosedExtension.scottTopologySpace_of_dSpace

/-- The countable particular point topology `ClosedExtension ℕ` is not Noetherian. -/
theorem particularPointCountable_not_noetherianSpace : ¬NoetherianSpace (ClosedExtension ℕ) :=
  fun h ↦ discrete_not_noetherianSpace (ClosedExtension.noetherianSpace_iff.1 h)

/-- The countable particular point topology `ClosedExtension ℕ` is infinite. -/
theorem particularPointCountable_not_finite : ¬Finite (ClosedExtension ℕ) := fun h ↦
  have : Finite ℕ := ClosedExtension.finite_iff.1 h
  _root_.not_finite ℕ

private theorem infinite_withDiscreteTopology_real : Infinite (WithDiscreteTopology ℝ) :=
  not_finite_iff_infinite.1 fun _ ↦ DiscreteReals.not_countable inferInstance

/-- The uncountable particular point topology `ClosedExtension (WithDiscreteTopology ℝ)` is a
$d$-space. -/
theorem particularPointUncountable_dSpace : DSpace (ClosedExtension (WithDiscreteTopology ℝ)) :=
  ClosedExtension.dSpace_iff.2 discrete_dSpace

/-- The uncountable particular point topology `ClosedExtension (WithDiscreteTopology ℝ)` is
coherent. -/
theorem particularPointUncountable_coherentSpace :
    CoherentSpace (ClosedExtension (WithDiscreteTopology ℝ)) :=
  ClosedExtension.coherentSpace_iff.2 discrete_coherentSpace

/-- The uncountable particular point topology `ClosedExtension (WithDiscreteTopology ℝ)` is
sober. -/
theorem particularPointUncountable_soberSpace :
    SoberSpace (ClosedExtension (WithDiscreteTopology ℝ)) :=
  ClosedExtension.soberSpace_iff.2 discrete_soberSpace

/-- The uncountable particular point topology `ClosedExtension (WithDiscreteTopology ℝ)` has the
Scott topology. -/
theorem particularPointUncountable_scottTopologySpace :
    ScottTopologySpace (ClosedExtension (WithDiscreteTopology ℝ)) :=
  have : ScottTopologySpace (WithDiscreteTopology ℝ) := discrete_scottTopologySpace
  have : DSpace (WithDiscreteTopology ℝ) := discrete_dSpace
  ClosedExtension.scottTopologySpace_of_dSpace

/-- The uncountable particular point topology `ClosedExtension (WithDiscreteTopology ℝ)` is not
Noetherian. -/
theorem particularPointUncountable_not_noetherianSpace :
    ¬NoetherianSpace (ClosedExtension (WithDiscreteTopology ℝ)) := fun h ↦
  have := infinite_withDiscreteTopology_real
  discrete_not_noetherianSpace (ClosedExtension.noetherianSpace_iff.1 h)

/-- The uncountable particular point topology `ClosedExtension (WithDiscreteTopology ℝ)` is
infinite. -/
theorem particularPointUncountable_not_finite :
    ¬Finite (ClosedExtension (WithDiscreteTopology ℝ)) := fun h ↦
  have : Finite (WithDiscreteTopology ℝ) := ClosedExtension.finite_iff.1 h
  DiscreteReals.not_countable inferInstance

end ParticularPointValues

/-! ### 5. `OpenExtension (WithDiscreteTopology ℝ)` and `either-or` -/

section ExcludedPointAndEitherOrValues

/-- The uncountable excluded point topology `OpenExtension (WithDiscreteTopology ℝ)` is a
$d$-space. -/
theorem excludedPointUncountable_dSpace : DSpace (OpenExtension (WithDiscreteTopology ℝ)) :=
  OpenExtension.dSpace_iff.2 discrete_dSpace

/-- The uncountable excluded point topology `OpenExtension (WithDiscreteTopology ℝ)` is
coherent. -/
theorem excludedPointUncountable_coherentSpace :
    CoherentSpace (OpenExtension (WithDiscreteTopology ℝ)) :=
  OpenExtension.coherentSpace_iff.2 discrete_coherentSpace

/-- The uncountable excluded point topology `OpenExtension (WithDiscreteTopology ℝ)` is sober. -/
theorem excludedPointUncountable_soberSpace :
    SoberSpace (OpenExtension (WithDiscreteTopology ℝ)) :=
  OpenExtension.soberSpace_iff.2 discrete_soberSpace

/-- The uncountable excluded point topology `OpenExtension (WithDiscreteTopology ℝ)` has the
Scott topology. -/
theorem excludedPointUncountable_scottTopologySpace :
    ScottTopologySpace (OpenExtension (WithDiscreteTopology ℝ)) :=
  OpenExtension.scottTopologySpace_iff.2 discrete_scottTopologySpace

/-- The uncountable excluded point topology `OpenExtension (WithDiscreteTopology ℝ)` is not
Noetherian. -/
theorem excludedPointUncountable_not_noetherianSpace :
    ¬NoetherianSpace (OpenExtension (WithDiscreteTopology ℝ)) := fun h ↦
  have := infinite_withDiscreteTopology_real
  discrete_not_noetherianSpace (OpenExtension.noetherianSpace_iff.1 h)

/-- The uncountable excluded point topology `OpenExtension (WithDiscreteTopology ℝ)` is
infinite. -/
theorem excludedPointUncountable_not_finite :
    ¬Finite (OpenExtension (WithDiscreteTopology ℝ)) := fun h ↦
  have : Finite (WithDiscreteTopology ℝ) := OpenExtension.finite_iff.1 h
  DiscreteReals.not_countable inferInstance

/-- The either–or topology `OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool` is a $d$-space. -/
theorem eitherOr_dSpace : DSpace (OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool) :=
  dSpace_sum_iff.2 ⟨excludedPointUncountable_dSpace, discrete_dSpace⟩

/-- The either–or topology `OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool` is coherent. -/
theorem eitherOr_coherentSpace : CoherentSpace (OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool) :=
  coherentSpace_sum_iff.2 ⟨excludedPointUncountable_coherentSpace, discrete_coherentSpace⟩

/-- The either–or topology `OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool` is sober. -/
theorem eitherOr_soberSpace : SoberSpace (OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool) :=
  soberSpace_sum_iff.2 ⟨excludedPointUncountable_soberSpace, discrete_soberSpace⟩

/-- The either–or topology `OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool` has the Scott
topology. -/
theorem eitherOr_scottTopologySpace :
    ScottTopologySpace (OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool) :=
  scottTopologySpace_sum_iff.2
    ⟨excludedPointUncountable_scottTopologySpace, discrete_scottTopologySpace⟩

/-- The either–or topology `OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool` is not Noetherian. -/
theorem eitherOr_not_noetherianSpace :
    ¬NoetherianSpace (OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool) := fun h ↦
  excludedPointUncountable_not_noetherianSpace (noetherianSpace_sum_iff.1 h).1

/-- The either–or topology `OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool` is infinite. -/
theorem eitherOr_not_finite : ¬Finite (OpenExtension (WithDiscreteTopology ℝ) ⊕ Bool) := fun h ↦
  excludedPointUncountable_not_finite (finite_sum_iff.1 h).1

end ExcludedPointAndEitherOrValues

/-! ### 6. `PosetTwoZeros` -/

section PosetTwoZerosValues

private theorem posetTwoZeros_specLE_iff {a b : PosetTwoZeros} : SpecLE a b ↔ a ≤ b := by
  rw [specLE_iff_specializes]
  exact Topology.IsUpperSet.specializes_iff_le

private theorem posetTwoZeros_t0Space : T0Space PosetTwoZeros :=
  (t0Space_iff_inseparable PosetTwoZeros).2 fun _ _ hab ↦
    le_antisymm
      (posetTwoZeros_specLE_iff.1 (specLE_iff_specializes.2 hab.symm.specializes))
      (posetTwoZeros_specLE_iff.1 (specLE_iff_specializes.2 hab.specializes))

/-- `PosetTwoZeros` is a $d$-space (its specialisation order is conversely well-founded). -/
theorem posetTwoZeros_dSpace : DSpace PosetTwoZeros := by
  have : T0Space PosetTwoZeros := posetTwoZeros_t0Space
  rw [alexandrov_dSpace_iff_noStrictAscChain]
  rintro ⟨f, hf⟩
  have hgt : ∀ n : ℕ, f (n + 1) > f n := fun n ↦
    lt_of_le_of_ne (posetTwoZeros_specLE_iff.1 (hf n).1) (hf n).2
  exact not_forall_rel_succ wellFounded_gt f hgt

/-- `PosetTwoZeros` is sober. -/
theorem posetTwoZeros_soberSpace : SoberSpace PosetTwoZeros :=
  have : BSpace PosetTwoZeros := bSpace_of_alexandrovDiscrete
  have : CSpace PosetTwoZeros := cSpace_of_bSpace
  have : DSpace PosetTwoZeros := posetTwoZeros_dSpace
  soberSpace_of_cSpace_of_dSpace

/-- `PosetTwoZeros` has the Scott topology of its specialisation order. -/
theorem posetTwoZeros_scottTopologySpace : ScottTopologySpace PosetTwoZeros :=
  have : BSpace PosetTwoZeros := bSpace_of_alexandrovDiscrete
  have : CSpace PosetTwoZeros := cSpace_of_bSpace
  have : DSpace PosetTwoZeros := posetTwoZeros_dSpace
  scottTopologySpace_of_cSpace_of_dSpace

/-- `PosetTwoZeros` is infinite. -/
theorem posetTwoZeros_not_finite : ¬Finite PosetTwoZeros := by
  rw [not_finite_iff_infinite]
  exact Infinite.of_injective PosetTwoZeros.frac fun _ _ h ↦ PosetTwoZeros.frac.inj h

/-- `PosetTwoZeros` is not Noetherian. -/
theorem posetTwoZeros_not_noetherianSpace : ¬NoetherianSpace PosetTwoZeros := fun _ ↦
  have : DSpace PosetTwoZeros := posetTwoZeros_dSpace
  posetTwoZeros_not_finite finite_of_noetherian_of_alexandrov_of_dSpace

/-- `PosetTwoZeros` is not coherent: the principal upper sets of the two zeros are compact
saturated, while their intersection `{1/(n+1) : n ∈ ℕ}` is not compact. -/
theorem posetTwoZeros_not_coherentSpace : ¬CoherentSpace PosetTwoZeros := fun h ↦ by
  have hcomp := h.isCompact_inter
    (saturation ({PosetTwoZeros.zero₀} : Set PosetTwoZeros))
    (saturation ({PosetTwoZeros.zero₁} : Set PosetTwoZeros))
    (isCompact_saturation_singleton _) (isSaturated_saturation _)
    (isCompact_saturation_singleton _) (isSaturated_saturation _)
  have hinter : saturation ({PosetTwoZeros.zero₀} : Set PosetTwoZeros) ∩
      saturation ({PosetTwoZeros.zero₁} : Set PosetTwoZeros) = range PosetTwoZeros.frac := by
    ext x
    simp only [mem_inter_iff, saturation_singleton_eq, mem_ofPred_eq, posetTwoZeros_specLE_iff,
      PosetTwoZeros.le_def, mem_range]
    cases x with
    | neg => simp [PosetTwoZeros.Le]
    | zero₀ => simp [PosetTwoZeros.Le]
    | zero₁ => simp [PosetTwoZeros.Le]
    | frac n => simp [PosetTwoZeros.Le]
  rw [hinter] at hcomp
  have hopen : ∀ n : ℕ, IsOpen (Ici (PosetTwoZeros.frac n)) := fun n ↦
    Topology.IsUpperSet.isOpen_iff_isUpperSet.2 (IsUpperSet.Ici _)
  have hcov : range PosetTwoZeros.frac ⊆ ⋃ n : ℕ, Ici (PosetTwoZeros.frac n) := by
    rintro _ ⟨n, rfl⟩
    exact mem_iUnion.2 ⟨n, mem_Ici.2 le_rfl⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover _ hopen hcov
  let N : ℕ := t.sup id + 1
  have hmem : PosetTwoZeros.frac N ∈ ⋃ n ∈ t, Ici (PosetTwoZeros.frac n) := ht ⟨N, rfl⟩
  obtain ⟨n, hnt, hnle⟩ := mem_iUnion₂.1 hmem
  have hNle : N ≤ n := hnle
  have hnleSup : n ≤ t.sup id := Finset.le_sup (f := id) hnt
  omega

end PosetTwoZerosValues

/-! ### 7. `Topology.WithUpperSet (Set.Icc (0 : ℚ) 1)` (`closed-ray-bounded-rationals`) -/

section ClosedRayBoundedRationalsValues

/-- The closed-ray topology on `[0, 1] ∩ ℚ` is not a $d$-space. -/
theorem closedRayBoundedRationals_not_dSpace :
    ¬DSpace (Topology.WithUpperSet (Set.Icc (0 : ℚ) 1)) := by
  have : T0Space (Topology.WithUpperSet (Set.Icc (0 : ℚ) 1)) := withUpperSet_t0Space
  have : AlexandrovDiscrete (Topology.WithUpperSet (Set.Icc (0 : ℚ) 1)) :=
    withUpperSet_alexandrovDiscrete
  rw [alexandrov_dSpace_iff_noStrictAscChain, not_not]
  let f : ℕ → Topology.WithUpperSet (Set.Icc (0 : ℚ) 1) := fun n ↦
    ⟨(n : ℚ) / ((n : ℚ) + 1), by
      have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      exact ⟨by positivity, (div_le_one hpos).2 (by linarith)⟩⟩
  refine ⟨f, fun n ↦ ⟨withUpperSet_specLE_iff.2 ?_, fun hEq ↦ ?_⟩⟩
  · change (n : ℚ) / ((n : ℚ) + 1) ≤ ((n + 1 : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) + 1)
    have h1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have h2 : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) + 1 := by positivity
    rw [div_le_div_iff₀ h1 h2]
    push_cast
    nlinarith
  · have hval : (n : ℚ) / ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) / (((n + 1 : ℕ) : ℚ) + 1) :=
      congrArg Subtype.val hEq
    have h1 : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have h2 : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) + 1 := by positivity
    rw [div_eq_div_iff h1.ne' h2.ne'] at hval
    push_cast at hval
    nlinarith

private theorem withUpperSet_not_scottTopologySpace_of_dense_below {X : Type*} [LinearOrder X]
    {x y₀ : X} (hy₀ : y₀ < x) (hdense : ∀ u < x, ∃ m, u < m ∧ m < x) :
    ¬ScottTopologySpace (Topology.WithUpperSet X) := fun h ↦ by
  let x' : Topology.WithUpperSet X := x
  have hopen : IsOpen (Ici x') :=
    Topology.IsUpperSet.isOpen_iff_isUpperSet.2 (IsUpperSet.Ici x')
  have hscott := (h.isOpen_iff_isScottOpenSpec (Ici x')).1 hopen
  let D : Set (Topology.WithUpperSet X) := Iio x'
  have hDne : D.Nonempty := ⟨y₀, hy₀⟩
  have hDdir : DirectedOn SpecLE D := fun a ha b hb ↦
    ⟨max a b, max_lt ha hb,
      withUpperSet_specLE_iff.2 (le_max_left a b),
      withUpperSet_specLE_iff.2 (le_max_right a b)⟩
  have hDlub : IsSpecLUB D x' := by
    refine ⟨fun d hd ↦ withUpperSet_specLE_iff.2 (le_of_lt hd), fun u hu ↦ ?_⟩
    rw [withUpperSet_specLE_iff]
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hum, hmx⟩ := hdense u hlt
    exact not_lt_of_ge (withUpperSet_specLE_iff.1 (hu m hmx)) hum
  obtain ⟨d, hdD, hdx⟩ := hscott.2 D hDne hDdir x' hDlub (mem_Ici.2 le_rfl)
  exact not_lt_of_ge hdx hdD

/-- The closed-ray topology on `[0, 1] ∩ ℚ` does not have the Scott topology of its
specialisation order: `{1}` is open, yet `1` is the supremum of `{q ∈ [0, 1] ∩ ℚ | q < 1}`. -/
theorem closedRayBoundedRationals_not_scottTopologySpace :
    ¬ScottTopologySpace (Topology.WithUpperSet (Set.Icc (0 : ℚ) 1)) :=
  withUpperSet_not_scottTopologySpace_of_dense_below
    (x := (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℚ) 1))
    (y₀ := (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℚ) 1))
    (by change (0 : ℚ) < 1; norm_num)
    fun u hu ↦
      have hu1 : u.val < 1 := hu
      have hu0 : (0 : ℚ) ≤ u.val := u.property.1
      ⟨⟨(u.val + 1) / 2, by linarith, by linarith⟩,
        by change u.val < (u.val + 1) / 2; linarith,
        by change (u.val + 1) / 2 < 1; linarith⟩

/-- The closed-ray topology on `[0, 1] ∩ ℚ` is coherent. -/
theorem closedRayBoundedRationals_coherentSpace :
    CoherentSpace (Topology.WithUpperSet (Set.Icc (0 : ℚ) 1)) :=
  withUpperSet_coherentSpace

/-- The closed-ray topology on `[0, 1] ∩ ℚ` is not Noetherian: `(0, 1] ∩ ℚ` is not compact. -/
theorem closedRayBoundedRationals_not_noetherianSpace :
    ¬NoetherianSpace (Topology.WithUpperSet (Set.Icc (0 : ℚ) 1)) := fun _ ↦ by
  let zero : Topology.WithUpperSet (Set.Icc (0 : ℚ) 1) := ⟨0, le_rfl, zero_le_one⟩
  let S : Set (Topology.WithUpperSet (Set.Icc (0 : ℚ) 1)) := {x | zero < x}
  have hScomp : IsCompact S := NoetherianSpace.isCompact S
  have hopen : ∀ x : S, IsOpen (Ici x.val) := fun x ↦
    Topology.IsUpperSet.isOpen_iff_isUpperSet.2 (IsUpperSet.Ici x.val)
  have hcov : S ⊆ ⋃ x : S, Ici x.val := fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, mem_Ici.2 le_rfl⟩
  obtain ⟨t, ht⟩ := hScomp.elim_finite_subcover _ hopen hcov
  have h1S : (⟨1, zero_le_one, le_rfl⟩ : Topology.WithUpperSet (Set.Icc (0 : ℚ) 1)) ∈ S :=
    show (0 : ℚ) < 1 by norm_num
  have htne : t.Nonempty := by
    obtain ⟨x, hxt, _⟩ := mem_iUnion₂.1 (ht h1S)
    exact ⟨x, hxt⟩
  let m : S := t.min' htne
  have hm0 : (0 : ℚ) < (m.val : Set.Icc (0 : ℚ) 1).val := m.property
  have hm1 : (m.val : Set.Icc (0 : ℚ) 1).val ≤ 1 := (m.val : Set.Icc (0 : ℚ) 1).property.2
  let y : Topology.WithUpperSet (Set.Icc (0 : ℚ) 1) :=
    ⟨(m.val : Set.Icc (0 : ℚ) 1).val / 2, by linarith, by linarith⟩
  have hyS : y ∈ S := show (0 : ℚ) < (m.val : Set.Icc (0 : ℚ) 1).val / 2 by linarith
  obtain ⟨x, hxt, hxy⟩ := mem_iUnion₂.1 (ht hyS)
  have hmx : (m.val : Set.Icc (0 : ℚ) 1).val ≤ (x.val : Set.Icc (0 : ℚ) 1).val := t.min'_le x hxt
  have hxy' : (x.val : Set.Icc (0 : ℚ) 1).val ≤ (m.val : Set.Icc (0 : ℚ) 1).val / 2 := hxy
  linarith

end ClosedRayBoundedRationalsValues

/-! ### 8. `Topology.WithUpperSet OmegaOne` (`closed-ray-omega-one`) -/

section ClosedRayOmegaOneValues

/-- The closed-ray topology on `ω₁` is not a $d$-space. -/
theorem closedRayOmegaOne_not_dSpace : ¬DSpace (Topology.WithUpperSet OmegaOne) := by
  have : T0Space (Topology.WithUpperSet OmegaOne) := withUpperSet_t0Space
  have : AlexandrovDiscrete (Topology.WithUpperSet OmegaOne) := withUpperSet_alexandrovDiscrete
  rw [alexandrov_dSpace_iff_noStrictAscChain, not_not]
  let g : ℕ → OmegaOne := fun n ↦ Order.succ^[n] (⊥ : OmegaOne)
  have hg_lt : ∀ n : ℕ, g n < g (n + 1) := fun n ↦ by
    dsimp only [g]
    rw [Function.iterate_succ_apply']
    exact Order.lt_succ _
  refine ⟨fun n ↦ (g n : Topology.WithUpperSet OmegaOne), fun n ↦
    ⟨withUpperSet_specLE_iff.2 (le_of_lt (hg_lt n)), fun hEq ↦ (hg_lt n).ne hEq⟩⟩

/-- The closed-ray topology on `ω₁` does not have the Scott topology of its specialisation order:
the principal upper set `[s, ω₁)` of the supremum `s` of the finite ordinals is open, yet misses
all finite ordinals. -/
theorem closedRayOmegaOne_not_scottTopologySpace :
    ¬ScottTopologySpace (Topology.WithUpperSet OmegaOne) := fun h ↦ by
  let f : ℕ → OmegaOne := fun n ↦ Order.succ^[n] (⊥ : OmegaOne)
  have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp only [f]
    rw [Function.iterate_succ_apply']
    exact Order.lt_succ _
  have hbdd : BddAbove (range f) := OmegaOne.bddAbove_of_countable (countable_range f)
  let s : OmegaOne := sSup (range f)
  have hs_le : ∀ n : ℕ, f n ≤ s := fun n ↦ le_csSup hbdd ⟨n, rfl⟩
  have hs_lt : ∀ n : ℕ, f n < s := fun n ↦
    lt_of_lt_of_le (hf_strict (Nat.lt_succ_self n)) (hs_le (n + 1))
  let s' : Topology.WithUpperSet OmegaOne := s
  let D : Set (Topology.WithUpperSet OmegaOne) :=
    range (fun n : ℕ ↦ (f n : Topology.WithUpperSet OmegaOne))
  have hopen : IsOpen (Ici s') :=
    Topology.IsUpperSet.isOpen_iff_isUpperSet.2 (IsUpperSet.Ici s')
  have hscott := (h.isOpen_iff_isScottOpenSpec (Ici s')).1 hopen
  have hDdir : DirectedOn SpecLE D := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨f (max m n), ⟨max m n, rfl⟩,
      withUpperSet_specLE_iff.2 (hf_strict.monotone (le_max_left m n)),
      withUpperSet_specLE_iff.2 (hf_strict.monotone (le_max_right m n))⟩
  have hDlub : IsSpecLUB D s' := by
    refine ⟨?_, fun u hu ↦ withUpperSet_specLE_iff.2 ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact withUpperSet_specLE_iff.2 (hs_le n)
    · change s ≤ (u : OmegaOne)
      have hu_ub : ∀ x ∈ range f, x ≤ (u : OmegaOne) := by
        rintro _ ⟨n, rfl⟩
        exact withUpperSet_specLE_iff.1 (hu (f n) ⟨n, rfl⟩)
      exact csSup_le ⟨f 0, 0, rfl⟩ hu_ub
  obtain ⟨_, ⟨n, rfl⟩, hns⟩ := hscott.2 D ⟨f 0, 0, rfl⟩ hDdir s' hDlub (mem_Ici.2 le_rfl)
  exact not_lt_of_ge (show s ≤ f n from hns) (hs_lt n)

/-- The closed-ray topology on `ω₁` is Noetherian (since `ω₁` is well-ordered). -/
theorem closedRayOmegaOne_noetherianSpace : NoetherianSpace (Topology.WithUpperSet OmegaOne) := by
  rw [noetherianSpace_iff_isCompact]
  intro S
  by_cases hne : S.Nonempty
  · let S' : Set OmegaOne := S
    let m : OmegaOne := wellFounded_lt.min S' hne
    have hmS : (m : Topology.WithUpperSet OmegaOne) ∈ S := wellFounded_lt.min_mem S' hne
    refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hmS)
    refine ⟨{i}, fun x hxS ↦ mem_biUnion (Finset.mem_singleton_self i) ?_⟩
    have hle : (m : Topology.WithUpperSet OmegaOne) ≤ x :=
      not_lt.1 fun hlt ↦ wellFounded_lt.not_lt_min S' hxS hlt
    exact Topology.IsUpperSet.isOpen_iff_isUpperSet.1 (hU i) hle hi
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact isCompact_empty

/-- The closed-ray topology on `ω₁` is coherent. -/
theorem closedRayOmegaOne_coherentSpace : CoherentSpace (Topology.WithUpperSet OmegaOne) :=
  withUpperSet_coherentSpace

end ClosedRayOmegaOneValues

/-! ### 9. `CofiniteTopology ℕ` and `CofiniteTopology ℝ` -/

section CofiniteValues

private theorem cofinite_not_wellFilteredSpace {α : Type*} [Infinite α] :
    ¬WellFilteredSpace (CofiniteTopology α) := fun _ ↦
  have : PrespectralSpace (CofiniteTopology α) := prespectralSpace_of_noetherianSpace
  have : LocallyCompactSpace (CofiniteTopology α) := locallyCompactSpace_of_prespectralSpace
  have : CoherentSpace (CofiniteTopology α) := coherentSpace_of_noetherianSpace
  TopologyByExample.CofiniteTopology.not_t2Space (X := α)
    t2Space_of_t1_of_wellFiltered_of_coherent_of_locallyCompact

/-- `CofiniteTopology ℕ` is Noetherian. -/
theorem cofiniteNat_noetherianSpace : NoetherianSpace (CofiniteTopology ℕ) := inferInstance

/-- `CofiniteTopology ℕ` has a basis of compact open sets (`PrespectralSpace`). -/
theorem cofiniteNat_prespectralSpace : PrespectralSpace (CofiniteTopology ℕ) :=
  prespectralSpace_of_noetherianSpace

/-- `CofiniteTopology ℕ` is not well-filtered. -/
theorem cofiniteNat_not_wellFilteredSpace : ¬WellFilteredSpace (CofiniteTopology ℕ) :=
  cofinite_not_wellFilteredSpace

/-- `CofiniteTopology ℕ` is not KC. -/
theorem cofiniteNat_not_kcSpace : ¬KCSpace (CofiniteTopology ℕ) := fun _ ↦
  cofiniteNat_not_wellFilteredSpace wellFilteredSpace_of_kcSpace

/-- `CofiniteTopology ℝ` is Noetherian. -/
theorem cofiniteReal_noetherianSpace : NoetherianSpace (CofiniteTopology ℝ) := inferInstance

/-- `CofiniteTopology ℝ` has a basis of compact open sets (`PrespectralSpace`). -/
theorem cofiniteReal_prespectralSpace : PrespectralSpace (CofiniteTopology ℝ) :=
  prespectralSpace_of_noetherianSpace

/-- `CofiniteTopology ℝ` is not well-filtered. -/
theorem cofiniteReal_not_wellFilteredSpace : ¬WellFilteredSpace (CofiniteTopology ℝ) :=
  cofinite_not_wellFilteredSpace

/-- `CofiniteTopology ℝ` is not KC. -/
theorem cofiniteReal_not_kcSpace : ¬KCSpace (CofiniteTopology ℝ) := fun _ ↦
  cofiniteReal_not_wellFilteredSpace wellFilteredSpace_of_kcSpace

/-- `CofiniteTopology ℝ` is a Baire space: every countable intersection of dense open sets has
countable complement, hence meets every nonempty (cofinite) open set. -/
theorem cofiniteReal_baireSpace : BaireSpace (CofiniteTopology ℝ) where
  baire_property f hopen hdense := by
    have hunc : Uncountable (CofiniteTopology ℝ) :=
      (CofiniteTopology.of : ℝ ≃ CofiniteTopology ℝ).injective.uncountable
    rw [dense_iff_inter_open]
    intro U hU hUne
    have hUfin : Uᶜ.Finite := CofiniteTopology.isOpen_iff.1 hU hUne
    have hfn_fin : ∀ n : ℕ, (f n)ᶜ.Finite := fun n ↦ by
      have hne : (f n).Nonempty := by
        obtain ⟨x, _, hxf⟩ :=
          (dense_iff_inter_open.1 (hdense n)) univ isOpen_univ ⟨CofiniteTopology.of 0, trivial⟩
        exact ⟨x, hxf⟩
      exact CofiniteTopology.isOpen_iff.1 (hopen n) hne
    have hcnt : (U ∩ ⋂ n : ℕ, f n)ᶜ.Countable := by
      rw [compl_inter, compl_iInter]
      exact hUfin.countable.union (countable_iUnion fun n ↦ (hfn_fin n).countable)
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, compl_empty] at hcnt
    exact not_countable_univ hcnt

end CofiniteValues

/-! ### 10. `CocountableTopology ℝ` -/

section CocountableRealValues

/-- `CocountableTopology ℝ` is not sober (the whole space is irreducible and closed, yet no point
is dense in this $T_1$ space). -/
theorem cocountableReal_not_soberSpace : ¬SoberSpace (CocountableTopology ℝ) :=
  have : Nontrivial (CocountableTopology ℝ) :=
    ⟨⟨CocountableTopology.of 0, CocountableTopology.of 1,
      fun h ↦ zero_ne_one (CocountableTopology.of.injective h)⟩⟩
  not_soberSpace_of_t1_of_preirreducible_of_nontrivial

/-- `CocountableTopology ℝ` is a Baire space: a countable intersection of cocountable open sets
is cocountable and hence dense. -/
theorem cocountableReal_baireSpace : BaireSpace (CocountableTopology ℝ) where
  baire_property f hopen hdense := by
    have : Uncountable (CocountableTopology ℝ) := CocountableTopology.uncountable
    rw [dense_iff_inter_open]
    intro U hU hUne
    have hUcnt : Uᶜ.Countable := CocountableTopology.isOpen_iff.1 hU hUne
    have hfn_cnt : ∀ n : ℕ, (f n)ᶜ.Countable := fun n ↦ by
      have hne : (f n).Nonempty := by
        obtain ⟨x, _, hxf⟩ :=
          (dense_iff_inter_open.1 (hdense n)) univ isOpen_univ ⟨CocountableTopology.of 0, trivial⟩
        exact ⟨x, hxf⟩
      exact CocountableTopology.isOpen_iff.1 (hopen n) hne
    have hcnt : (U ∩ ⋂ n : ℕ, f n)ᶜ.Countable := by
      rw [compl_inter, compl_iInter]
      exact hUcnt.union (countable_iUnion hfn_cnt)
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, compl_empty] at hcnt
    exact not_countable_univ hcnt

/-- `CocountableTopology ℝ` is KC (every compact subset is finite, hence closed). -/
theorem cocountableReal_kcSpace : KCSpace (CocountableTopology ℝ) :=
  kcSpace_of_t1_of_anticompact

/-- `CocountableTopology ℝ` is well-filtered. -/
theorem cocountableReal_wellFilteredSpace : WellFilteredSpace (CocountableTopology ℝ) :=
  have : KCSpace (CocountableTopology ℝ) := cocountableReal_kcSpace
  wellFilteredSpace_of_kcSpace

/-- `CocountableTopology ℝ` is coherent. -/
theorem cocountableReal_coherentSpace : CoherentSpace (CocountableTopology ℝ) :=
  have : KCSpace (CocountableTopology ℝ) := cocountableReal_kcSpace
  coherentSpace_of_kcSpace

/-- `CocountableTopology ℝ` is not core-compact. -/
theorem cocountableReal_not_coreCompactSpace : ¬CoreCompactSpace (CocountableTopology ℝ) :=
  fun _ ↦
  have : WellFilteredSpace (CocountableTopology ℝ) := cocountableReal_wellFilteredSpace
  cocountableReal_not_soberSpace soberSpace_of_wellFiltered_of_coreCompact

end CocountableRealValues

/-! ### 11. `UltrafilterTopology (Filter.hyperfilter ℕ)` (`free-ultrafilter-topology`) -/

section FreeUltrafilterTopologyValues

/-- `UltrafilterTopology (Filter.hyperfilter ℕ)` is not sober: it is hyperconnected, $T_1$, and
infinite, so the whole space is an irreducible closed set with no generic point. -/
theorem freeUltrafilterTopology_not_soberSpace :
    ¬SoberSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
  have : T1Space (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
    UltrafilterTopology.t1Space_hyperfilter
  have : PreirreducibleSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
    UltrafilterTopology.preirreducibleSpace_hyperfilter
  have : Nontrivial (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
    ⟨⟨(UltrafilterTopology.equivNat _).symm 0, (UltrafilterTopology.equivNat _).symm 1,
      fun h ↦ zero_ne_one ((UltrafilterTopology.equivNat _).symm.injective h)⟩⟩
  not_soberSpace_of_t1_of_preirreducible_of_nontrivial

/-- `UltrafilterTopology (Filter.hyperfilter ℕ)` is KC (compact sets are finite, hence closed). -/
theorem freeUltrafilterTopology_kcSpace : KCSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
  have : T1Space (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
    UltrafilterTopology.t1Space_hyperfilter
  have : AnticompactSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
    UltrafilterTopology.anticompactSpace_hyperfilter
  kcSpace_of_t1_of_anticompact

/-- `UltrafilterTopology (Filter.hyperfilter ℕ)` is well-filtered. -/
theorem freeUltrafilterTopology_wellFilteredSpace :
    WellFilteredSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
  have : KCSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) := freeUltrafilterTopology_kcSpace
  wellFilteredSpace_of_kcSpace

/-- `UltrafilterTopology (Filter.hyperfilter ℕ)` is coherent. -/
theorem freeUltrafilterTopology_coherentSpace :
    CoherentSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
  have : KCSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) := freeUltrafilterTopology_kcSpace
  coherentSpace_of_kcSpace

/-- `UltrafilterTopology (Filter.hyperfilter ℕ)` is not core-compact. -/
theorem freeUltrafilterTopology_not_coreCompactSpace :
    ¬CoreCompactSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) := fun _ ↦
  have : T1Space (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
    UltrafilterTopology.t1Space_hyperfilter
  have : WellFilteredSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
    freeUltrafilterTopology_wellFilteredSpace
  freeUltrafilterTopology_not_soberSpace soberSpace_of_wellFiltered_of_coreCompact

/-- `UltrafilterTopology (Filter.hyperfilter ℕ)` is not a Baire space: it is countable, $T_1$,
and has no isolated points. -/
theorem freeUltrafilterTopology_not_baireSpace :
    ¬BaireSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) := fun hb ↦ by
  have : T1Space (UltrafilterTopology (Filter.hyperfilter ℕ)) :=
    UltrafilterTopology.t1Space_hyperfilter
  let f : ℕ → Set (UltrafilterTopology (Filter.hyperfilter ℕ)) := fun n ↦
    {((UltrafilterTopology.equivNat (Filter.hyperfilter ℕ)).symm n)}ᶜ
  have hopen : ∀ n : ℕ, IsOpen (f n) := fun _ ↦ isClosed_singleton.isOpen_compl
  have hdense : ∀ n : ℕ, Dense (f n) := fun n ↦ by
    rw [dense_iff_inter_open]
    intro U hU hUne
    have hUmem := UltrafilterTopology.mem_filter_of_isOpen hU hUne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hUsub : U ⊆ {((UltrafilterTopology.equivNat (Filter.hyperfilter ℕ)).symm n)} :=
      fun x hx ↦ by
        by_contra hne
        exact (eq_empty_iff_forall_notMem.1 hempty x) ⟨hx, hne⟩
    exact UltrafilterTopology.notMem_filter_of_finite hyperfilter_le_cofinite
      ((finite_singleton _).subset hUsub) hUmem
  have hinter : (⋂ n : ℕ, f n) = ∅ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_forall, not_not, f]
    exact ⟨UltrafilterTopology.equivNat (Filter.hyperfilter ℕ) x, rfl⟩
  have hd := hb.baire_property f hopen hdense
  rw [hinter] at hd
  have hmem := hd ((UltrafilterTopology.equivNat (Filter.hyperfilter ℕ)).symm 0)
  simp at hmem

/-- `UltrafilterTopology (Filter.hyperfilter ℕ)` is infinite. -/
theorem freeUltrafilterTopology_not_finite :
    ¬Finite (UltrafilterTopology (Filter.hyperfilter ℕ)) := fun _ ↦
  have : Finite ℕ := Finite.of_equiv _ (UltrafilterTopology.equivNat (Filter.hyperfilter ℕ))
  _root_.not_finite ℕ

/-- `UltrafilterTopology (Filter.hyperfilter ℕ)` is not Noetherian. -/
theorem freeUltrafilterTopology_not_noetherianSpace :
    ¬NoetherianSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) := fun _ ↦
  have : KCSpace (UltrafilterTopology (Filter.hyperfilter ℕ)) := freeUltrafilterTopology_kcSpace
  freeUltrafilterTopology_not_finite finite_of_noetherian_of_kcSpace

end FreeUltrafilterTopologyValues

/-! ### 12 & 13. `LineWithOrigins Bool`, `CircleTwoOrigins`, and `Telophase` -/

section WithOriginsValues

/-- The line with two origins `LineWithOrigins Bool` is sober. -/
theorem lineTwoOrigins_soberSpace : SoberSpace (LineWithOrigins Bool) :=
  withOrigins_soberSpace

/-- The line with two origins `LineWithOrigins Bool` is not coherent. -/
theorem lineTwoOrigins_not_coherentSpace : ¬CoherentSpace (LineWithOrigins Bool) :=
  withOrigins_not_coherentSpace

/-- The line with two origins `LineWithOrigins Bool` does not have a basis of compact open sets. -/
theorem lineTwoOrigins_not_prespectralSpace : ¬PrespectralSpace (LineWithOrigins Bool) :=
  withOrigins_not_prespectralSpace

/-- The circle with two origins `CircleTwoOrigins` is sober. -/
theorem circleTwoOrigins_soberSpace : SoberSpace CircleTwoOrigins :=
  withOrigins_soberSpace

/-- The circle with two origins `CircleTwoOrigins` is locally compact. -/
theorem circleTwoOrigins_locallyCompactSpace : LocallyCompactSpace CircleTwoOrigins :=
  inferInstance

/-- The circle with two origins `CircleTwoOrigins` is not coherent. -/
theorem circleTwoOrigins_not_coherentSpace : ¬CoherentSpace CircleTwoOrigins :=
  withOrigins_not_coherentSpace

/-- The circle with two origins `CircleTwoOrigins` does not have a basis of compact open sets. -/
theorem circleTwoOrigins_not_prespectralSpace : ¬PrespectralSpace CircleTwoOrigins :=
  have := Circle.nontrivial
  withOrigins_not_prespectralSpace

/-- The telophase space `Telophase` is sober. -/
theorem telophase_soberSpace : SoberSpace Telophase :=
  withOrigins_soberSpace

/-- The telophase space `Telophase` is locally compact. -/
theorem telophase_locallyCompactSpace : LocallyCompactSpace Telophase :=
  inferInstance

/-- The telophase space `Telophase` is not coherent. -/
theorem telophase_not_coherentSpace : ¬CoherentSpace Telophase :=
  withOrigins_not_coherentSpace

/-- The telophase space `Telophase` does not have a basis of compact open sets. -/
theorem telophase_not_prespectralSpace : ¬PrespectralSpace Telophase :=
  have : Nontrivial unitInterval := ⟨⟨0, 1, by simp⟩⟩
  withOrigins_not_prespectralSpace

end WithOriginsValues

/-! ### 14. `TwoLimitSequence` -/

section TwoLimitSequenceValues

/-- `TwoLimitSequence` is sober (it is $T_0$ and scattered). -/
theorem twoLimitSequence_soberSpace : SoberSpace TwoLimitSequence :=
  soberSpace_of_t0_of_scattered

private theorem isCompact_limNhd (i : Bool) (N : ℕ) :
    IsCompact (TwoLimitSequence.limNhd i N) := by
  refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 (hcov (show TwoLimitSequence.lim i ∈
    TwoLimitSequence.limNhd i N from rfl))
  obtain ⟨M, hM⟩ := eventually_atTop.1 (TwoLimitSequence.isOpen_iff.1 (hU j₀) i hj₀)
  have hch : ∀ k : Fin M, ∃ j, TwoLimitSequence.nat k ∈ U j ∨ k.val < N := fun k ↦ by
    by_cases hk : N ≤ k.val
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (show TwoLimitSequence.nat k ∈
        TwoLimitSequence.limNhd i N from hk))
      exact ⟨j, Or.inl hj⟩
    · exact ⟨j₀, Or.inr (Nat.lt_of_not_le hk)⟩
  choose idx hidx using hch
  classical
  refine ⟨insert j₀ (Finset.univ.image idx), fun x hx ↦ ?_⟩
  cases x with
  | lim k =>
    have hk : k = i := hx
    subst hk
    exact mem_biUnion (Finset.mem_insert_self j₀ _) hj₀
  | nat n =>
    by_cases hn : M ≤ n
    · exact mem_biUnion (Finset.mem_insert_self j₀ _) (hM n hn)
    · have hlt : n < M := Nat.lt_of_not_le hn
      have hmem := hidx ⟨n, hlt⟩
      rcases hmem with hmem | hltN
      · exact mem_biUnion (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem idx (Finset.mem_univ ⟨n, hlt⟩))) hmem
      · exact (Nat.not_lt_of_ge (show N ≤ n from hx) hltN).elim

/-- `TwoLimitSequence` has a basis of compact open sets (`PrespectralSpace`). -/
theorem twoLimitSequence_prespectralSpace : PrespectralSpace TwoLimitSequence where
  isTopologicalBasis := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun x U hx hU ↦ ?_
    cases x with
    | nat n =>
      exact ⟨{TwoLimitSequence.nat n}, ⟨TwoLimitSequence.isOpen_singleton_nat n,
        isCompact_singleton⟩, rfl, singleton_subset_iff.2 hx⟩
    | lim i =>
      obtain ⟨N, hN⟩ := eventually_atTop.1 (TwoLimitSequence.isOpen_iff.1 hU i hx)
      refine ⟨TwoLimitSequence.limNhd i N, ⟨TwoLimitSequence.isOpen_limNhd i N,
        isCompact_limNhd i N⟩, rfl, fun z hz ↦ ?_⟩
      cases z with
      | nat n => exact hN n hz
      | lim j => exact (show j = i from hz) ▸ hx

/-- `TwoLimitSequence` is locally compact. -/
theorem twoLimitSequence_locallyCompactSpace : LocallyCompactSpace TwoLimitSequence :=
  have : PrespectralSpace TwoLimitSequence := twoLimitSequence_prespectralSpace
  locallyCompactSpace_of_prespectralSpace

/-- `TwoLimitSequence` is not coherent. -/
theorem twoLimitSequence_not_coherentSpace : ¬CoherentSpace TwoLimitSequence := fun _ ↦
  have : SoberSpace TwoLimitSequence := twoLimitSequence_soberSpace
  have : WellFilteredSpace TwoLimitSequence := wellFilteredSpace_of_soberSpace
  have : LocallyCompactSpace TwoLimitSequence := twoLimitSequence_locallyCompactSpace
  TwoLimitSequence.not_t2Space t2Space_of_t1_of_wellFiltered_of_coherent_of_locallyCompact

end TwoLimitSequenceValues

/-! ### 15. `OnePoint ArensFort` and `OnePoint SequentialFan` -/

section OpcValues

/-- The one-point compactification of the Arens–Fort space is not KC: every subset containing `∞`
is compact (as compact subsets of `ArensFort` are finite), yet `{basePoint}ᶜ` is not closed. -/
theorem opcArensFort_not_kcSpace : ¬KCSpace (OnePoint ArensFort) := fun h ↦ by
  let p : OnePoint ArensFort := (ArensFort.basePoint : OnePoint ArensFort)
  let K : Set (OnePoint ArensFort) := {p}ᶜ
  have hKcomp : IsCompact K := by
    refine isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcov (show OnePoint.infty ∈ K from
      fun heq ↦ OnePoint.coe_ne_infty ArensFort.basePoint heq.symm))
    have hfin : ((((↑) : ArensFort → OnePoint ArensFort) ⁻¹' U i₀)ᶜ).Finite :=
      ArensFort.finite_of_isCompact ((OnePoint.isOpen_def.1 (hU i₀)).1 hi₀)
    have hrem_fin : (K \ U i₀).Finite := by
      have hsub : K \ U i₀ ⊆ ((↑) : ArensFort → OnePoint ArensFort) ''
          ((((↑) : ArensFort → OnePoint ArensFort) ⁻¹' U i₀)ᶜ) := by
        intro z ⟨_, hzU⟩
        induction z using OnePoint.rec with
        | infty => exact (hzU hi₀).elim
        | coe x => exact ⟨x, hzU, rfl⟩
      exact (hfin.image _).subset hsub
    have hch : ∀ z : ↥(K \ U i₀), ∃ i, z.val ∈ U i := fun z ↦ mem_iUnion.1 (hcov z.property.1)
    choose idx hidx using hch
    classical
    refine ⟨insert i₀ (hrem_fin.toFinset.attach.image fun z ↦
      idx ⟨z.val, hrem_fin.mem_toFinset.1 z.property⟩), fun z hzK ↦ ?_⟩
    by_cases hzU : z ∈ U i₀
    · exact mem_biUnion (Finset.mem_insert_self i₀ _) hzU
    · have hzrem : z ∈ K \ U i₀ := ⟨hzK, hzU⟩
      exact mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨⟨z, hrem_fin.mem_toFinset.2 hzrem⟩, Finset.mem_attach _ _, rfl⟩)) (hidx ⟨z, hzrem⟩)
  have hKcl : IsClosed K := h.isClosed_of_isCompact K hKcomp
  have hpopen : IsOpen ({p} : Set (OnePoint ArensFort)) := by
    simpa [K] using hKcl.isOpen_compl
  have hbpopen : IsOpen ({ArensFort.basePoint} : Set ArensFort) := by
    have hpre := (OnePoint.isOpen_def.1 hpopen).2
    convert hpre using 1
    ext x
    simp [p]
  have hcol := ArensFort.isOpen_iff.1 hbpopen rfl
  obtain ⟨m, hm⟩ := hcol.exists
  obtain ⟨n, hn⟩ := hm.exists
  have : ArensFort.equivProd.symm (m, n) = ArensFort.basePoint := hn
  obtain ⟨m', hm'⟩ := (hcol.and ((finite_singleton 0).eventually_cofinite_notMem)).exists
  obtain ⟨n', hn'⟩ := hm'.1.exists
  have hEq : ArensFort.equivProd.symm (m', n') = ArensFort.basePoint := hn'
  have h0 : m' = 0 := congrArg Prod.fst (ArensFort.equivProd.symm.injective hEq)
  exact hm'.2 h0

/-- The one-point compactification of the Arens–Fort space is sober. -/
theorem opcArensFort_soberSpace : SoberSpace (OnePoint ArensFort) :=
  OnePoint.soberSpace_of_t2

/-- The one-point compactification of the Arens–Fort space is well-filtered. -/
theorem opcArensFort_wellFilteredSpace : WellFilteredSpace (OnePoint ArensFort) :=
  OnePoint.wellFilteredSpace_of_t2

/-- The one-point compactification of the Arens–Fort space is coherent. -/
theorem opcArensFort_coherentSpace : CoherentSpace (OnePoint ArensFort) :=
  OnePoint.coherentSpace_of_t2

/-- The one-point compactification of the Arens–Fort space is not locally compact. -/
theorem opcArensFort_not_locallyCompactSpace : ¬LocallyCompactSpace (OnePoint ArensFort) :=
  OnePoint.not_locallyCompactSpace_of_not_locallyCompact fun _ ↦
    ArensFort.not_weaklyLocallyCompactSpace inferInstance

/-- The one-point compactification of the Arens–Fort space is not core-compact. -/
theorem opcArensFort_not_coreCompactSpace : ¬CoreCompactSpace (OnePoint ArensFort) := fun _ ↦
  have : WellFilteredSpace (OnePoint ArensFort) := opcArensFort_wellFilteredSpace
  opcArensFort_not_locallyCompactSpace locallyCompactSpace_of_wellFiltered_of_coreCompact

/-- The one-point compactification of the sequential fan is KC (since it is homeomorphic to the
one-point compactification of the first-countable Hausdorff `MetricFan`). -/
theorem opcSequentialFan_kcSpace : KCSpace (OnePoint SequentialFan) :=
  (Homeomorph.kcSpace_iff OpcSequentialFan.homeomorphOnePointMetricFan).1
    OnePoint.kcSpace_of_t2_of_firstCountable

/-- The one-point compactification of the sequential fan is sober. -/
theorem opcSequentialFan_soberSpace : SoberSpace (OnePoint SequentialFan) :=
  OnePoint.soberSpace_of_t2

/-- The one-point compactification of the sequential fan is well-filtered. -/
theorem opcSequentialFan_wellFilteredSpace : WellFilteredSpace (OnePoint SequentialFan) :=
  OnePoint.wellFilteredSpace_of_t2

/-- The one-point compactification of the sequential fan is coherent. -/
theorem opcSequentialFan_coherentSpace : CoherentSpace (OnePoint SequentialFan) :=
  OnePoint.coherentSpace_of_t2

/-- The one-point compactification of the sequential fan is not locally compact. -/
theorem opcSequentialFan_not_locallyCompactSpace : ¬LocallyCompactSpace (OnePoint SequentialFan) :=
  fun h ↦
  have : LocallyCompactSpace (OnePoint MetricFan) :=
    (Homeomorph.locallyCompactSpace_iff OpcSequentialFan.homeomorphOnePointMetricFan).2 h
  OnePoint.not_locallyCompactSpace_of_not_locallyCompact
    (fun _ ↦ MetricFan.not_weaklyLocallyCompactSpace inferInstance) this

/-- The one-point compactification of the sequential fan is not core-compact. -/
theorem opcSequentialFan_not_coreCompactSpace : ¬CoreCompactSpace (OnePoint SequentialFan) :=
  fun _ ↦
  have : WellFilteredSpace (OnePoint SequentialFan) := opcSequentialFan_wellFilteredSpace
  opcSequentialFan_not_locallyCompactSpace locallyCompactSpace_of_wellFiltered_of_coreCompact

end OpcValues

/-! ### 16. `KhalimskyOmegaOne` -/

section KhalimskyOmegaOneValues

/-- `KhalimskyOmegaOne` is $T_D$: odd ordinals are open singletons, while even ordinals and `top`
are closed singletons. -/
theorem khalimskyOmegaOne_tdSpace : TDSpace KhalimskyOmegaOne where
  isLocallyClosed_singleton x := by
    rcases x with ⟨v⟩
    cases v with
    | top => exact KhalimskyOmegaOne.isClosed_singleton_top.isLocallyClosed
    | coe α =>
      by_cases hodd : KhalimskyOmegaOne.isOdd α
      · exact (KhalimskyOmegaOne.isOpen_singleton_of_isOdd hodd).isLocallyClosed
      · exact (KhalimskyOmegaOne.isClosed_singleton_of_not_isOdd hodd).isLocallyClosed

/-- `KhalimskyOmegaOne` is sober (it is $T_0$ and scattered). -/
theorem khalimskyOmegaOne_soberSpace : SoberSpace KhalimskyOmegaOne :=
  have : T0Space KhalimskyOmegaOne := KhalimskyOmegaOne.t0Space
  have : ScatteredSpace KhalimskyOmegaOne := KhalimskyOmegaOne.scatteredSpace
  soberSpace_of_t0_of_scattered

/-- `KhalimskyOmegaOne` is well-filtered. -/
theorem khalimskyOmegaOne_wellFilteredSpace : WellFilteredSpace KhalimskyOmegaOne :=
  have : SoberSpace KhalimskyOmegaOne := khalimskyOmegaOne_soberSpace
  wellFilteredSpace_of_soberSpace

/-- `KhalimskyOmegaOne` is a $d$-space. -/
theorem khalimskyOmegaOne_dSpace : DSpace KhalimskyOmegaOne :=
  have : T0Space KhalimskyOmegaOne := KhalimskyOmegaOne.t0Space
  have : WellFilteredSpace KhalimskyOmegaOne := khalimskyOmegaOne_wellFilteredSpace
  dSpace_of_wellFilteredSpace

/-- `KhalimskyOmegaOne` is not Alexandrov-discrete: `{top}` is the intersection of the open tails
`tail (evenAbove β)`, yet is not open. -/
theorem khalimskyOmegaOne_not_alexandrovDiscrete : ¬AlexandrovDiscrete KhalimskyOmegaOne :=
  fun h ↦ by
  let S : Set (Set KhalimskyOmegaOne) :=
    range fun β : OmegaOne ↦ KhalimskyOmegaOne.tail (KhalimskyOmegaOne.evenAbove β)
  have hSopen : ∀ U ∈ S, IsOpen U := by
    rintro _ ⟨β, rfl⟩
    exact KhalimskyOmegaOne.isOpen_tail_of_not_isOdd (KhalimskyOmegaOne.not_isOdd_evenAbove β)
  have hInterOpen : IsOpen (⋂₀ S) := h.isOpen_sInter S hSopen
  have htop : KhalimskyOmegaOne.top ∈ ⋂₀ S := by
    rintro _ ⟨β, rfl⟩
    exact Or.inl rfl
  obtain ⟨β, hβ⟩ := hInterOpen.1 htop
  let γ : OmegaOne := Order.succ β
  have hγmem : KhalimskyOmegaOne.ofOrd γ ∈ ⋂₀ S := hβ γ (Order.lt_succ β)
  have hγtail : KhalimskyOmegaOne.ofOrd γ ∈
      KhalimskyOmegaOne.tail (KhalimskyOmegaOne.evenAbove γ) := hγmem _ ⟨γ, rfl⟩
  rcases hγtail with htopEq | ⟨δ, hlt, hEq⟩
  · exact KhalimskyOmegaOne.ofOrd_ne_top γ htopEq
  · have hγδ : γ = δ := KhalimskyOmegaOne.ofOrd_injective hEq
    exact not_lt_of_ge (KhalimskyOmegaOne.le_evenAbove γ) (hγδ ▸ hlt)

/-- `KhalimskyOmegaOne` is not a $C$-space. -/
theorem khalimskyOmegaOne_not_cSpace : ¬CSpace KhalimskyOmegaOne := fun _ ↦
  have : TDSpace KhalimskyOmegaOne := khalimskyOmegaOne_tdSpace
  khalimskyOmegaOne_not_alexandrovDiscrete alexandrovDiscrete_of_tdSpace_of_cSpace

/-- `KhalimskyOmegaOne` is not a $B$-space. -/
theorem khalimskyOmegaOne_not_bSpace : ¬BSpace KhalimskyOmegaOne := fun _ ↦
  khalimskyOmegaOne_not_cSpace cSpace_of_bSpace

/-- `KhalimskyOmegaOne` does not have the Scott topology of its specialisation order. -/
theorem khalimskyOmegaOne_not_scottTopologySpace : ¬ScottTopologySpace KhalimskyOmegaOne :=
  fun _ ↦
  have : TDSpace KhalimskyOmegaOne := khalimskyOmegaOne_tdSpace
  khalimskyOmegaOne_not_alexandrovDiscrete alexandrovDiscrete_of_tdSpace_of_scott

private theorem continuous_mk_khalimskyOmegaOne :
    Continuous (KhalimskyOmegaOne.mk : WithTop OmegaOne → KhalimskyOmegaOne) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro v hvU
  cases v with
  | top =>
    obtain ⟨β, hβ⟩ := hU.1 hvU
    refine ⟨Ioi (β : WithTop OmegaOne), fun w hw ↦ ?_, isOpen_Ioi, WithTop.coe_lt_top β⟩
    cases w with
    | top => exact hvU
    | coe γ => exact hβ γ (WithTop.coe_lt_coe.1 hw)
  | coe α =>
    rcases KhalimskyOmegaOne.ord_cases α with rfl | ⟨β, rfl⟩ | hlim
    · refine ⟨Iio ((Order.succ (⊥ : OmegaOne) : OmegaOne) : WithTop OmegaOne), fun w hw ↦ ?_,
        isOpen_Iio, WithTop.coe_lt_coe.2 (Order.lt_succ ⊥)⟩
      cases w with
      | top => exact (not_lt_of_ge le_top (mem_Iio.1 hw)).elim
      | coe γ =>
        have hγ : γ = ⊥ := le_bot_iff.1 (Order.le_of_lt_succ (WithTop.coe_lt_coe.1 hw))
        exact hγ ▸ hvU
    · refine ⟨Ioo (β : WithTop OmegaOne)
          ((Order.succ (Order.succ β) : OmegaOne) : WithTop OmegaOne),
        fun w hw ↦ ?_, isOpen_Ioo,
        ⟨WithTop.coe_lt_coe.2 (Order.lt_succ β),
          WithTop.coe_lt_coe.2 (Order.lt_succ (Order.succ β))⟩⟩
      cases w with
      | top => exact (not_lt_of_ge le_top hw.2).elim
      | coe γ =>
        have h1 : Order.succ β ≤ γ := Order.succ_le_of_lt (WithTop.coe_lt_coe.1 hw.1)
        have h2 : γ ≤ Order.succ β := Order.le_of_lt_succ (WithTop.coe_lt_coe.1 hw.2)
        have hEq : γ = Order.succ β := le_antisymm h2 h1
        exact hEq ▸ hvU
    · have heven := KhalimskyOmegaOne.not_isOdd_of_isSuccLimit hlim
      obtain ⟨β, hβα, hsub⟩ := (hU.2 α hvU heven).2.2 hlim
      refine ⟨Ioo (β : WithTop OmegaOne) ((Order.succ α : OmegaOne) : WithTop OmegaOne),
        fun w hw ↦ ?_, isOpen_Ioo,
        ⟨WithTop.coe_lt_coe.2 hβα, WithTop.coe_lt_coe.2 (Order.lt_succ α)⟩⟩
      cases w with
      | top => exact (not_lt_of_ge le_top hw.2).elim
      | coe γ =>
        have h1 : β < γ := WithTop.coe_lt_coe.1 hw.1
        have h2 : γ ≤ α := Order.le_of_lt_succ (WithTop.coe_lt_coe.1 hw.2)
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact hvU
        · exact hsub γ h1 hlt

private theorem isCompact_tail_khalimskyOmegaOne (β : OmegaOne) :
    IsCompact (KhalimskyOmegaOne.tail β) := by
  have hEq : KhalimskyOmegaOne.tail β =
      KhalimskyOmegaOne.mk '' Ici ((Order.succ β : OmegaOne) : WithTop OmegaOne) := by
    ext ⟨v⟩
    simp only [KhalimskyOmegaOne.tail, mem_ofPred_eq, mem_image, mem_Ici]
    cases v with
    | top =>
      exact ⟨fun _ ↦ ⟨⊤, le_top, rfl⟩, fun _ ↦ Or.inl rfl⟩
    | coe γ =>
      constructor
      · rintro (h | ⟨δ, hβδ, hEq⟩)
        · exact (KhalimskyOmegaOne.ofOrd_ne_top γ h).elim
        · have hγδ : γ = δ := KhalimskyOmegaOne.ofOrd_injective hEq
          exact ⟨(γ : WithTop OmegaOne),
            WithTop.coe_le_coe.2 (Order.succ_le_of_lt (hγδ ▸ hβδ)), rfl⟩
      · rintro ⟨w, hw, hEq⟩
        have hwEq : w = (γ : WithTop OmegaOne) := congrArg KhalimskyOmegaOne.toVal hEq
        subst hwEq
        exact Or.inr ⟨γ, (Order.lt_succ β).trans_le (WithTop.coe_le_coe.1 hw), rfl⟩
  rw [hEq]
  exact isClosed_Ici.isCompact.image continuous_mk_khalimskyOmegaOne

private theorem isCompact_ordIoc_khalimskyOmegaOne (β α : OmegaOne) :
    IsCompact (KhalimskyOmegaOne.ordIoc β α) := by
  have hEq : KhalimskyOmegaOne.ordIoc β α =
      KhalimskyOmegaOne.mk ''
        Icc ((Order.succ β : OmegaOne) : WithTop OmegaOne) (α : WithTop OmegaOne) := by
    ext ⟨v⟩
    simp only [KhalimskyOmegaOne.ordIoc, mem_ofPred_eq, mem_image, mem_Icc]
    cases v with
    | top =>
      constructor
      · rintro ⟨γ, _, _, hEq⟩
        exact (KhalimskyOmegaOne.ofOrd_ne_top γ hEq.symm).elim
      · rintro ⟨w, ⟨_, hw2⟩, hEq⟩
        have hwEq : w = ⊤ := congrArg KhalimskyOmegaOne.toVal hEq
        subst hwEq
        exact (not_le_of_gt (WithTop.coe_lt_top α) hw2).elim
    | coe γ =>
      constructor
      · rintro ⟨δ, hβδ, hδα, hEq⟩
        have hγδ : γ = δ := KhalimskyOmegaOne.ofOrd_injective hEq
        subst hγδ
        exact ⟨(γ : WithTop OmegaOne),
          ⟨WithTop.coe_le_coe.2 (Order.succ_le_of_lt hβδ), WithTop.coe_le_coe.2 hδα⟩, rfl⟩
      · rintro ⟨w, ⟨hw1, hw2⟩, hEq⟩
        have hwEq : w = (γ : WithTop OmegaOne) := congrArg KhalimskyOmegaOne.toVal hEq
        subst hwEq
        exact ⟨γ, (Order.lt_succ β).trans_le (WithTop.coe_le_coe.1 hw1),
          WithTop.coe_le_coe.1 hw2, rfl⟩
  rw [hEq]
  exact isCompact_Icc.image continuous_mk_khalimskyOmegaOne

/-- `KhalimskyOmegaOne` is compact (as the continuous image of `WithTop OmegaOne`). -/
theorem khalimskyOmegaOne_compactSpace : CompactSpace KhalimskyOmegaOne where
  isCompact_univ := by
    have hsurj :
        Function.Surjective (KhalimskyOmegaOne.mk : WithTop OmegaOne → KhalimskyOmegaOne) :=
      fun ⟨v⟩ ↦ ⟨v, rfl⟩
    rw [← hsurj.range_eq]
    exact isCompact_range continuous_mk_khalimskyOmegaOne

/-- `KhalimskyOmegaOne` has a basis of compact open sets (`PrespectralSpace`). -/
theorem khalimskyOmegaOne_prespectralSpace : PrespectralSpace KhalimskyOmegaOne where
  isTopologicalBasis := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun x O hxO hO ↦ ?_
    rcases x with ⟨v⟩
    cases v with
    | top =>
      obtain ⟨β, hβ⟩ := hO.1 hxO
      let β' : OmegaOne := KhalimskyOmegaOne.evenAbove β
      refine ⟨KhalimskyOmegaOne.tail β',
        ⟨KhalimskyOmegaOne.isOpen_tail_of_not_isOdd (KhalimskyOmegaOne.not_isOdd_evenAbove β),
          isCompact_tail_khalimskyOmegaOne β'⟩, Or.inl rfl, ?_⟩
      rintro y (rfl | ⟨γ, hγ, rfl⟩)
      · exact hxO
      · exact hβ γ ((KhalimskyOmegaOne.le_evenAbove β).trans_lt hγ)
    | coe α =>
      by_cases hodd : KhalimskyOmegaOne.isOdd α
      · exact ⟨{KhalimskyOmegaOne.ofOrd α},
          ⟨KhalimskyOmegaOne.isOpen_singleton_of_isOdd hodd, isCompact_singleton⟩,
          rfl, singleton_subset_iff.2 hxO⟩
      · rcases KhalimskyOmegaOne.ord_cases α with rfl | ⟨β, rfl⟩ | hlim
        · have h1O : KhalimskyOmegaOne.ofOrd (Order.succ ⊥) ∈ O :=
            (hO.2 ⊥ hxO KhalimskyOmegaOne.not_isOdd_bot).1
          have hfin : (KhalimskyOmegaOne.seg (Order.succ (⊥ : OmegaOne))).Finite := by
            have hsub : KhalimskyOmegaOne.seg (Order.succ (⊥ : OmegaOne)) ⊆
                {KhalimskyOmegaOne.ofOrd ⊥, KhalimskyOmegaOne.ofOrd (Order.succ ⊥)} := by
              rintro y ⟨γ, hγle, rfl⟩
              rcases Order.le_succ_iff_eq_or_le.1 hγle with rfl | hle
              · exact Or.inr rfl
              · rw [le_bot_iff.1 hle]; exact Or.inl rfl
            exact ((finite_singleton _).insert _).subset hsub
          refine ⟨KhalimskyOmegaOne.seg (Order.succ ⊥),
            ⟨KhalimskyOmegaOne.isOpen_seg_of_isOdd
                ((KhalimskyOmegaOne.isOdd_succ_iff ⊥).2 KhalimskyOmegaOne.not_isOdd_bot),
              hfin.isCompact⟩, ⟨⊥, Order.le_succ ⊥, rfl⟩, ?_⟩
          rintro y ⟨γ, hγle, rfl⟩
          rcases Order.le_succ_iff_eq_or_le.1 hγle with rfl | hle
          · exact h1O
          · rw [le_bot_iff.1 hle]; exact hxO
        · have hβodd : KhalimskyOmegaOne.isOdd β :=
            not_not.1 fun hnot ↦ hodd ((KhalimskyOmegaOne.isOdd_succ_iff β).2 hnot)
          have hβO : KhalimskyOmegaOne.ofOrd β ∈ O := (hO.2 (Order.succ β) hxO hodd).2.1 β rfl
          have hsO : KhalimskyOmegaOne.ofOrd (Order.succ (Order.succ β)) ∈ O :=
            (hO.2 (Order.succ β) hxO hodd).1
          let V : Set KhalimskyOmegaOne :=
            {KhalimskyOmegaOne.ofOrd β, KhalimskyOmegaOne.ofOrd (Order.succ β),
              KhalimskyOmegaOne.ofOrd (Order.succ (Order.succ β))}
          have hVopen : IsOpen V := by
            refine ⟨fun h ↦ by
              rcases h with h | h | h <;> exact (KhalimskyOmegaOne.ofOrd_ne_top _ h.symm).elim,
              fun γ hγ hγeven ↦ ?_⟩
            rcases hγ with h | h | h
            · exact (hγeven ((KhalimskyOmegaOne.ofOrd_injective h) ▸ hβodd)).elim
            · have hγeq : γ = Order.succ β := KhalimskyOmegaOne.ofOrd_injective h
              subst hγeq
              refine ⟨Or.inr (Or.inr rfl), fun δ hδ ↦ ?_, fun hlim ↦ ?_⟩
              · have hδeq : δ = β := Order.succ_injective hδ.symm
                subst hδeq
                exact Or.inl rfl
              · exact (hlim.succ_lt (Order.lt_succ β)).false.elim
            · have hγeq : γ = Order.succ (Order.succ β) := KhalimskyOmegaOne.ofOrd_injective h
              exact (hγeven (hγeq ▸ (KhalimskyOmegaOne.isOdd_succ_iff (Order.succ β)).2 hodd)).elim
          have hVcomp : IsCompact V := ((finite_singleton _).insert _ |>.insert _).isCompact
          refine ⟨V, ⟨hVopen, hVcomp⟩, Or.inr (Or.inl rfl), ?_⟩
          rintro y (rfl | rfl | rfl)
          · exact hβO
          · exact hxO
          · exact hsO
        · obtain ⟨β, hβα, hsub⟩ := (hO.2 α hxO hodd).2.2 hlim
          have hsO : KhalimskyOmegaOne.ofOrd (Order.succ α) ∈ O := (hO.2 α hxO hodd).1
          let β' : OmegaOne := KhalimskyOmegaOne.evenAbove β
          have hβ'α : β' < α := by
            classical
            dsimp only [β', KhalimskyOmegaOne.evenAbove]
            split_ifs
            · exact hlim.succ_lt hβα
            · exact hβα
          have hVeq : KhalimskyOmegaOne.ordIoc β' (Order.succ α) =
              KhalimskyOmegaOne.tail β' ∩ KhalimskyOmegaOne.seg (Order.succ α) := by
            ext y
            simp only [KhalimskyOmegaOne.ordIoc, KhalimskyOmegaOne.tail, KhalimskyOmegaOne.seg,
              mem_ofPred_eq, mem_inter_iff]
            constructor
            · rintro ⟨γ, h1, h2, rfl⟩
              exact ⟨Or.inr ⟨γ, h1, rfl⟩, ⟨γ, h2, rfl⟩⟩
            · rintro ⟨rfl | ⟨γ₁, h1, rfl⟩, ⟨γ₂, h2, hEq⟩⟩
              · exact (KhalimskyOmegaOne.ofOrd_ne_top γ₂ hEq.symm).elim
              · have heq : γ₁ = γ₂ := KhalimskyOmegaOne.ofOrd_injective hEq
                subst heq
                exact ⟨γ₁, h1, h2, rfl⟩
          have hVopen : IsOpen (KhalimskyOmegaOne.ordIoc β' (Order.succ α)) := by
            rw [hVeq]
            exact (KhalimskyOmegaOne.isOpen_tail_of_not_isOdd
              (KhalimskyOmegaOne.not_isOdd_evenAbove β)).inter
              (KhalimskyOmegaOne.isOpen_seg_of_isOdd
                ((KhalimskyOmegaOne.isOdd_succ_iff α).2 hodd))
          refine ⟨KhalimskyOmegaOne.ordIoc β' (Order.succ α),
            ⟨hVopen, isCompact_ordIoc_khalimskyOmegaOne β' (Order.succ α)⟩,
            ⟨α, hβ'α, Order.le_succ α, rfl⟩, ?_⟩
          rintro y ⟨γ, h1, h2, rfl⟩
          rcases Order.le_succ_iff_eq_or_le.1 h2 with rfl | hγα
          · exact hsO
          · rcases eq_or_lt_of_le hγα with rfl | hlt
            · exact hxO
            · exact hsub γ ((KhalimskyOmegaOne.le_evenAbove β).trans_lt h1) hlt

/-- `KhalimskyOmegaOne` is locally compact. -/
theorem khalimskyOmegaOne_locallyCompactSpace : LocallyCompactSpace KhalimskyOmegaOne :=
  have : PrespectralSpace KhalimskyOmegaOne := khalimskyOmegaOne_prespectralSpace
  locallyCompactSpace_of_prespectralSpace

/-- `KhalimskyOmegaOne` is a Baire space. -/
theorem khalimskyOmegaOne_baireSpace : BaireSpace KhalimskyOmegaOne :=
  have : LocallyCompactSpace KhalimskyOmegaOne := khalimskyOmegaOne_locallyCompactSpace
  have : SoberSpace KhalimskyOmegaOne := khalimskyOmegaOne_soberSpace
  baireSpace_of_locallyCompact_of_sober

private theorem isClosed_preimage_mk_of_isCompact_khalimskyOmegaOne
    {K : Set KhalimskyOmegaOne} (hK : IsCompact K) :
    IsClosed (KhalimskyOmegaOne.mk ⁻¹' K) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro v hv
  cases v with
  | top =>
    have hcov : K ⊆ ⋃ γ : OmegaOne, KhalimskyOmegaOne.seg (KhalimskyOmegaOne.oddAbove γ) := by
      intro x hxK
      rcases x with ⟨w⟩
      cases w with
      | top => exact (hv hxK).elim
      | coe γ => exact mem_iUnion.2 ⟨γ, γ, KhalimskyOmegaOne.le_oddAbove γ, rfl⟩
    obtain ⟨T, hT⟩ := hK.elim_finite_subcover
      (fun γ : OmegaOne ↦ KhalimskyOmegaOne.seg (KhalimskyOmegaOne.oddAbove γ))
      (fun γ ↦ KhalimskyOmegaOne.isOpen_seg_of_isOdd (KhalimskyOmegaOne.isOdd_oddAbove γ)) hcov
    let β : OmegaOne := T.sup KhalimskyOmegaOne.oddAbove
    refine ⟨Ioi (β : WithTop OmegaOne), fun w hw hwK ↦ ?_, isOpen_Ioi, WithTop.coe_lt_top β⟩
    cases w with
    | top => exact hv hwK
    | coe δ =>
      obtain ⟨γ, hγT, η, hηle, hEq⟩ := mem_iUnion₂.1 (hT hwK)
      have hδη : δ = η := KhalimskyOmegaOne.ofOrd_injective hEq
      have hδle : δ ≤ β :=
        (hδη ▸ hηle).trans (Finset.le_sup (f := KhalimskyOmegaOne.oddAbove) hγT)
      exact not_lt_of_ge hδle (WithTop.coe_lt_coe.1 hw)
  | coe α =>
    rcases KhalimskyOmegaOne.ord_cases α with rfl | ⟨β, rfl⟩ | hlim
    · refine ⟨Iio ((Order.succ (⊥ : OmegaOne) : OmegaOne) : WithTop OmegaOne), fun w hw hwK ↦ ?_,
        isOpen_Iio, WithTop.coe_lt_coe.2 (Order.lt_succ ⊥)⟩
      cases w with
      | top => exact not_lt_of_ge le_top (mem_Iio.1 hw)
      | coe γ =>
        have hγ : γ = ⊥ := le_bot_iff.1 (Order.le_of_lt_succ (WithTop.coe_lt_coe.1 hw))
        exact hv (hγ ▸ hwK)
    · refine ⟨Ioo (β : WithTop OmegaOne)
          ((Order.succ (Order.succ β) : OmegaOne) : WithTop OmegaOne),
        fun w hw hwK ↦ ?_, isOpen_Ioo,
        ⟨WithTop.coe_lt_coe.2 (Order.lt_succ β),
          WithTop.coe_lt_coe.2 (Order.lt_succ (Order.succ β))⟩⟩
      cases w with
      | top => exact not_lt_of_ge le_top hw.2
      | coe γ =>
        have h1 : Order.succ β ≤ γ := Order.succ_le_of_lt (WithTop.coe_lt_coe.1 hw.1)
        have h2 : γ ≤ Order.succ β := Order.le_of_lt_succ (WithTop.coe_lt_coe.1 hw.2)
        have hEq : γ = Order.succ β := le_antisymm h2 h1
        exact hv (hEq ▸ hwK)
    · have hcov : K ⊆ ⋃ i : Option {γ : OmegaOne // γ < α},
          Option.elim i (KhalimskyOmegaOne.tail α)
            (fun γ ↦ KhalimskyOmegaOne.seg (KhalimskyOmegaOne.oddAbove γ.val)) := by
        intro x hxK
        rcases x with ⟨w⟩
        cases w with
        | top => exact mem_iUnion.2 ⟨none, Or.inl rfl⟩
        | coe δ =>
          rcases lt_trichotomy δ α with hlt | rfl | hgt
          · exact mem_iUnion.2 ⟨some ⟨δ, hlt⟩, δ, KhalimskyOmegaOne.le_oddAbove δ, rfl⟩
          · exact (hv hxK).elim
          · exact mem_iUnion.2 ⟨none, Or.inr ⟨δ, hgt, rfl⟩⟩
      have hopen : ∀ i : Option {γ : OmegaOne // γ < α},
          IsOpen (Option.elim i (KhalimskyOmegaOne.tail α)
            (fun γ ↦ KhalimskyOmegaOne.seg (KhalimskyOmegaOne.oddAbove γ.val))) := by
        rintro (_ | ⟨γ, _⟩)
        · exact KhalimskyOmegaOne.isOpen_tail_of_not_isOdd
            (KhalimskyOmegaOne.not_isOdd_of_isSuccLimit hlim)
        · exact KhalimskyOmegaOne.isOpen_seg_of_isOdd (KhalimskyOmegaOne.isOdd_oddAbove γ)
      obtain ⟨T, hT⟩ := hK.elim_finite_subcover _ hopen hcov
      let β : OmegaOne := T.sup fun i ↦
        Option.elim i (⊥ : OmegaOne) (fun γ ↦ KhalimskyOmegaOne.oddAbove γ.val)
      have hβα : β < α := by
        have hbot_lt : (⊥ : OmegaOne) < α :=
          bot_lt_iff_ne_bot.2 fun h ↦ hlim.not_isMin (by rw [h]; exact isMin_bot)
        refine (Finset.sup_lt_iff hbot_lt).2 ?_
        rintro (_ | ⟨γ, hγα⟩) _
        · exact hbot_lt
        · classical
          dsimp only [Option.elim, KhalimskyOmegaOne.oddAbove]
          split_ifs
          · exact hγα
          · exact hlim.succ_lt hγα
      refine ⟨Ioo (β : WithTop OmegaOne) ((Order.succ α : OmegaOne) : WithTop OmegaOne),
        fun w hw hwK ↦ ?_, isOpen_Ioo,
        ⟨WithTop.coe_lt_coe.2 hβα, WithTop.coe_lt_coe.2 (Order.lt_succ α)⟩⟩
      cases w with
      | top => exact not_lt_of_ge le_top hw.2
      | coe δ =>
        have hβδ : β < δ := WithTop.coe_lt_coe.1 hw.1
        have hδα : δ ≤ α := Order.le_of_lt_succ (WithTop.coe_lt_coe.1 hw.2)
        obtain ⟨i, hiT, hδi⟩ := mem_iUnion₂.1 (hT hwK)
        cases i with
        | none =>
          rcases hδi with htopEq | ⟨η, hαη, hEq⟩
          · exact KhalimskyOmegaOne.ofOrd_ne_top δ htopEq
          · have hδη : δ = η := KhalimskyOmegaOne.ofOrd_injective hEq
            exact not_lt_of_ge hδα (hδη ▸ hαη)
        | some γ =>
          obtain ⟨η, hηle, hEq⟩ := hδi
          have hδη : δ = η := KhalimskyOmegaOne.ofOrd_injective hEq
          have hδβ : δ ≤ β := (hδη ▸ hηle).trans
            (Finset.le_sup (f := fun i : Option {γ : OmegaOne // γ < α} ↦
              Option.elim i (⊥ : OmegaOne) (fun γ ↦ KhalimskyOmegaOne.oddAbove γ.val)) hiT)
          exact not_lt_of_ge hδβ hβδ

/-- `KhalimskyOmegaOne` is coherent: every compact subset has closed preimage in the compact
Hausdorff space `WithTop OmegaOne`. -/
theorem khalimskyOmegaOne_coherentSpace : CoherentSpace KhalimskyOmegaOne where
  isCompact_inter K₁ K₂ hK₁ _ hK₂ _ := by
    have hcl : IsClosed (KhalimskyOmegaOne.mk ⁻¹' (K₁ ∩ K₂)) :=
      (isClosed_preimage_mk_of_isCompact_khalimskyOmegaOne hK₁).inter
        (isClosed_preimage_mk_of_isCompact_khalimskyOmegaOne hK₂)
    have hsurj :
        Function.Surjective (KhalimskyOmegaOne.mk : WithTop OmegaOne → KhalimskyOmegaOne) :=
      fun ⟨v⟩ ↦ ⟨v, rfl⟩
    rw [← hsurj.image_preimage (K₁ ∩ K₂)]
    exact hcl.isCompact.image continuous_mk_khalimskyOmegaOne

/-- `KhalimskyOmegaOne` is uncountable. -/
theorem khalimskyOmegaOne_not_countable : ¬Countable KhalimskyOmegaOne := fun _ ↦
  not_countable (KhalimskyOmegaOne.ofOrd_injective.countable : Countable OmegaOne)

/-- `KhalimskyOmegaOne` is infinite. -/
theorem khalimskyOmegaOne_not_finite : ¬Finite KhalimskyOmegaOne := fun _ ↦
  khalimskyOmegaOne_not_countable inferInstance

/-- `KhalimskyOmegaOne` is not Noetherian: the odd ordinals form an infinite discrete open
subspace. -/
theorem khalimskyOmegaOne_not_noetherianSpace : ¬NoetherianSpace KhalimskyOmegaOne := fun _ ↦ by
  let S : Set KhalimskyOmegaOne := {x | ∃ α : OmegaOne, KhalimskyOmegaOne.isOdd α ∧
    x = KhalimskyOmegaOne.ofOrd α}
  have hScomp : IsCompact S := NoetherianSpace.isCompact S
  have hopen : ∀ x : S, IsOpen ({x.val} : Set KhalimskyOmegaOne) := fun ⟨_, ⟨α, hα, rfl⟩⟩ ↦
    KhalimskyOmegaOne.isOpen_singleton_of_isOdd hα
  have hcov : S ⊆ ⋃ x : S, ({x.val} : Set KhalimskyOmegaOne) := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨t, ht⟩ := hScomp.elim_finite_subcover _ hopen hcov
  have hSfin : S.Finite := by
    refine (t.finite_toSet.image Subtype.val).subset fun x hxS ↦ ?_
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (ht hxS)
    exact ⟨y, hyt, (mem_singleton_iff.1 hxy).symm⟩
  have hSinf : S.Infinite := by
    let f : ℕ → KhalimskyOmegaOne := fun n ↦
      KhalimskyOmegaOne.ofOrd (Order.succ^[2 * n + 1] (⊥ : OmegaOne))
    have hstep : ∀ n : ℕ, KhalimskyOmegaOne.isOdd (Order.succ^[2 * n + 1] (⊥ : OmegaOne)) := by
      intro n
      induction n with
      | zero =>
        exact (KhalimskyOmegaOne.isOdd_succ_iff ⊥).2 KhalimskyOmegaOne.not_isOdd_bot
      | succ k ih =>
        have hEq : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
        rw [hEq, Function.iterate_succ_apply', Function.iterate_succ_apply',
          KhalimskyOmegaOne.isOdd_succ_iff, KhalimskyOmegaOne.isOdd_succ_iff, not_not]
        exact ih
    have hstrict : StrictMono (fun n : ℕ ↦ Order.succ^[n] (⊥ : OmegaOne)) :=
      strictMono_nat_of_lt_succ fun n ↦ by
        rw [Function.iterate_succ_apply']
        exact Order.lt_succ _
    refine Set.infinite_of_injective_forall_mem (f := f) ?_ (fun n ↦ ⟨_, hstep n, rfl⟩)
    intro m n hEq
    have h1 := KhalimskyOmegaOne.ofOrd_injective hEq
    have h2 : 2 * m + 1 = 2 * n + 1 := hstrict.injective h1
    omega
  exact hSinf hSfin

/-- `KhalimskyOmegaOne` is not second countable: the odd ordinals form uncountably many isolated
points. -/
theorem khalimskyOmegaOne_not_secondCountableTopology :
    ¬SecondCountableTopology KhalimskyOmegaOne := fun _ ↦ by
  obtain ⟨ℬ, hℬcnt, _, hℬbasis⟩ := exists_countable_basis KhalimskyOmegaOne
  have hmem : ∀ α : OmegaOne, {KhalimskyOmegaOne.ofOrd (KhalimskyOmegaOne.oddAbove α)} ∈ ℬ := by
    intro α
    obtain ⟨B, hBℬ, hmemB, hBsub⟩ := hℬbasis.exists_subset_of_mem_open
      (mem_singleton (KhalimskyOmegaOne.ofOrd (KhalimskyOmegaOne.oddAbove α)))
      (KhalimskyOmegaOne.isOpen_singleton_of_isOdd (KhalimskyOmegaOne.isOdd_oddAbove α))
    have hBeq : B = {KhalimskyOmegaOne.ofOrd (KhalimskyOmegaOne.oddAbove α)} :=
      subset_antisymm hBsub (singleton_subset_iff.2 hmemB)
    exact hBeq ▸ hBℬ
  have hodd_cnt : ({α : OmegaOne | KhalimskyOmegaOne.isOdd α}).Countable := by
    let g : {α : OmegaOne // KhalimskyOmegaOne.isOdd α} → ℬ := fun α ↦
      ⟨{KhalimskyOmegaOne.ofOrd α.val}, by
        have hEq : KhalimskyOmegaOne.oddAbove α.val = α.val := by
          classical
          simp [KhalimskyOmegaOne.oddAbove, α.property]
        simpa [hEq] using hmem α.val⟩
    have hginj : Function.Injective g := fun a b hEq ↦ by
      have hset : ({KhalimskyOmegaOne.ofOrd a.val} : Set KhalimskyOmegaOne) =
          {KhalimskyOmegaOne.ofOrd b.val} := congrArg Subtype.val hEq
      exact Subtype.ext (KhalimskyOmegaOne.ofOrd_injective (singleton_injective hset))
    have : Countable ℬ := hℬcnt.to_subtype
    have : Countable {α : OmegaOne // KhalimskyOmegaOne.isOdd α} := hginj.countable
    exact Set.countable_coe_iff.1 this
  have hodd_unc : ¬({α : OmegaOne | KhalimskyOmegaOne.isOdd α}).Countable := fun hc ↦ by
    have hmap : ∀ α : OmegaOne, ∃ β ∈ {γ : OmegaOne | KhalimskyOmegaOne.isOdd γ},
        β = KhalimskyOmegaOne.oddAbove α := fun α ↦
      ⟨KhalimskyOmegaOne.oddAbove α, KhalimskyOmegaOne.isOdd_oddAbove α, rfl⟩
    have hpre_cnt : (univ : Set OmegaOne).Countable := by
      have hsub : (univ : Set OmegaOne) ⊆
          ⋃ β ∈ {γ : OmegaOne | KhalimskyOmegaOne.isOdd γ}, Set.Iic β := fun α _ ↦
        mem_iUnion₂.2 ⟨KhalimskyOmegaOne.oddAbove α, KhalimskyOmegaOne.isOdd_oddAbove α,
          KhalimskyOmegaOne.le_oddAbove α⟩
      exact (hc.biUnion fun β _ ↦ OmegaOne.countable_Iic β).mono hsub
    exact not_countable_univ hpre_cnt
  exact hodd_unc hodd_cnt

end KhalimskyOmegaOneValues

end TopologyByExample.DomainTheorySeedValues
