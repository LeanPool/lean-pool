/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
import LeanPool.TopologyByExample.Spaces.DiscreteNat
public import LeanPool.TopologyByExample.Spaces.HewittStarDoubledCircle
import LeanPool.TopologyByExample.Spaces.MADPsiSpace
public import LeanPool.TopologyByExample.Spaces.MillerAttachmentSpaces
public import LeanPool.TopologyByExample.Spaces.TwoLimitSequence
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.DispersionTail
import LeanPool.TopologyByExample.Theorems.Paracompactness
import LeanPool.TopologyByExample.Theorems.SumCountablyMetacompact

/-!
# Basic cluster-B constructions: `DispersionTailNat`, `MillerTwoLimitMadPsi`, and
`CircleDoubledSequence`

This file provides three space profiles for the 30-property study:

1. `TopologyByExample.DispersionTailNat := DispersionTail ℕ` (ZFC):
   `T₀`, not `T₁`, not normal, not compact, not paracompact, countably metacompact, connected,
   biconnected with a dispersion point, strongly connected, scattered, neither locally connected
   nor path connected.
2. `TopologyByExample.MillerTwoLimitMadPsi hCH` (under CH):
   `MillerAttach hCH (TwoLimitSequence ⊕ MADPsiSpace)`: `T₁`, not Hausdorff, not compact, not
   paracompact, countably metacompact, connected, dispersion-free biconnected, not strongly
   connected, totally path disconnected.
3. Additional theorems for `TopologyByExample.CircleDoubledSequence` (already defined in
   `HewittStarDoubledCircle.lean`): arc connected, not locally arc connected, and not strongly
   connected (combining with its existing `T₁`, `¬T₂`, compact, locally path connected profile).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Cardinal unitInterval

namespace TopologyByExample

/-! ### 1. `DispersionTailNat`: `DispersionTail ℕ` -/

/-- The dispersion tail over discrete `ℕ`. -/
abbrev DispersionTailNat : Type :=
  DispersionTail ℕ

namespace DispersionTailNat

/-- `DispersionTailNat` is nonempty. -/
theorem nonempty : Nonempty DispersionTailNat := inferInstance

/-- `DispersionTailNat` is nontrivial. -/
theorem nontrivial : Nontrivial DispersionTailNat := inferInstance

/-- `DispersionTailNat` is `T₀`. -/
theorem t0Space : T0Space DispersionTailNat := inferInstance

/-- `DispersionTailNat` is not `T₁`. -/
theorem not_t1Space : ¬T1Space DispersionTailNat := DispersionTail.not_t1Space

/-- `DispersionTailNat` is not normal. -/
theorem not_normalSpace : ¬NormalSpace DispersionTailNat := DispersionTail.not_normalSpace

/-- `DispersionTailNat` has a closed point. -/
theorem hasClosedPoint : HasClosedPoint DispersionTailNat := inferInstance

/-- `DispersionTailNat` is strongly connected. -/
theorem stronglyConnectedSpace : StronglyConnectedSpace DispersionTailNat := inferInstance

/-- `DispersionTailNat` has a dispersion point. -/
theorem hasDispersionPoint : HasDispersionPoint DispersionTailNat := inferInstance

/-- `DispersionTailNat` is scattered. -/
theorem scatteredSpace : ScatteredSpace DispersionTailNat := by
  have hnat : ScatteredSpace ℕ := scatteredSpace_iff_exists_isolated.mpr fun s ⟨n, hn⟩ ↦
    ⟨n, hn, {n}, (isOpen_discrete _).mem_nhds rfl, inter_subset_left⟩
  exact DispersionTail.scatteredSpace_iff.mpr hnat

/-- `DispersionTailNat` is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace DispersionTailNat :=
  DispersionTail.not_locallyConnectedSpace

/-- `DispersionTailNat` is not path connected. -/
theorem not_pathPreconnectedSpace : ¬PathPreconnectedSpace DispersionTailNat :=
  DispersionTail.not_pathPreconnectedSpace

/-- `DispersionTailNat` is not compact, as discrete `ℕ` embeds as a closed subspace. -/
theorem not_compactSpace : ¬CompactSpace DispersionTailNat := by
  intro hc
  have hnat : CompactSpace ℕ := DispersionTail.isClosedEmbedding_lim.compactSpace
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℕ) hnat

/-- `DispersionTailNat` is not paracompact: every open neighbourhood of `apex` contains all
isolated points `iso n k`, hence meets every open set covering any `lim n`. -/
theorem not_paracompactSpace : ¬ParacompactSpace DispersionTailNat := by
  intro hp
  let U₀ : Set DispersionTailNat := {x | match x with | .lim _ => False | _ => True}
  let Un (n : ℕ) : Set DispersionTailNat :=
    {x | match x with | .iso m _ => m = n | .lim m => m = n | .apex => False}
  have hU₀o : IsOpen U₀ := by
    rw [DispersionTail.isOpen_iff]
    exact ⟨fun _ h ↦ h.elim, fun _ _ _ ↦ trivial⟩
  have hUno (n : ℕ) : IsOpen (Un n) := by
    rw [DispersionTail.isOpen_iff]
    refine ⟨fun r hr ↦ ?_, fun h ↦ h.elim⟩
    have hrn : r = n := hr
    subst hrn
    exact ⟨{r}, isOpen_discrete _, rfl, fun r' hr' ↦ hr', 0, fun r' hr' _ _ ↦ hr'⟩
  let 𝒰 : Set (Set DispersionTailNat) := insert U₀ (range Un)
  have h𝒰o : ∀ u ∈ 𝒰, IsOpen u := by
    rintro u (rfl | ⟨n, rfl⟩)
    · exact hU₀o
    · exact hUno n
  have h𝒰cov : ⋃₀ 𝒰 = univ := by
    apply eq_univ_of_forall
    intro x
    cases x with
    | iso n k => exact mem_sUnion.mpr ⟨U₀, mem_insert _ _, trivial⟩
    | apex => exact mem_sUnion.mpr ⟨U₀, mem_insert _ _, trivial⟩
    | lim n => exact mem_sUnion.mpr ⟨Un n, mem_insert_of_mem _ (mem_range_self n), rfl⟩
  obtain ⟨𝒱, h𝒱o, h𝒱cov, h𝒱lf, h𝒱ref⟩ :=
    paracompactSpace_iff_sets.mp hp 𝒰 h𝒰o h𝒰cov
  obtain ⟨N, hNnhds, hNfin⟩ := h𝒱lf DispersionTail.apex
  obtain ⟨O, hON, hOo, hapexO⟩ := mem_nhds_iff.mp hNnhds
  have hisoO : ∀ n k : ℕ, DispersionTail.iso n k ∈ O := (DispersionTail.isOpen_iff.mp hOo).2 hapexO
  have hpick : ∀ n : ℕ, ∃ v ∈ 𝒱, DispersionTail.lim n ∈ v :=
    fun n ↦ mem_sUnion.mp (h𝒱cov ▸ mem_univ (DispersionTail.lim n))
  choose v hv_mem hv_lim using hpick
  have hv_inj : Function.Injective v := by
    intro m n hmn
    obtain ⟨u, hu𝒰, hvu⟩ := h𝒱ref (v m) (hv_mem m)
    rcases hu𝒰 with rfl | ⟨k, rfl⟩
    · exact (hvu (hv_lim m)).elim
    · have hm : m = k := hvu (hv_lim m)
      have hn : n = k := hvu (hmn ▸ hv_lim n)
      exact hm.trans hn.symm
  have hv_meets : ∀ n : ℕ, (v n ∩ N).Nonempty := by
    intro n
    obtain ⟨V, -, hrV, -, m, hiso⟩ :=
      (DispersionTail.isOpen_iff.mp (h𝒱o (v n) (hv_mem n))).1 n (hv_lim n)
    exact ⟨DispersionTail.iso n m, hiso n hrV m le_rfl, hON (hisoO n m)⟩
  let g : ℕ → 𝒱 := fun n ↦ ⟨v n, hv_mem n⟩
  have hg_inj : Function.Injective g := fun m n h ↦ hv_inj (congrArg Subtype.val h)
  have hinf : (range g).Infinite := infinite_range_of_injective hg_inj
  have hsub : range g ⊆ {w : 𝒱 | (w.val ∩ N).Nonempty} := by
    rintro _ ⟨n, rfl⟩
    exact hv_meets n
  exact hinf (hNfin.subset hsub)

/-- `DispersionTailNat` is countably metacompact (indeed metacompact). -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace DispersionTailNat := by
  classical
  refine ⟨fun 𝒰 _ h𝒰o h𝒰cov ↦ ?_⟩
  obtain ⟨U₀, hU₀𝒰, hapex₀⟩ := mem_sUnion.mp (h𝒰cov ▸ mem_univ DispersionTail.apex)
  have hpick : ∀ n : ℕ, ∃ U ∈ 𝒰, DispersionTail.lim n ∈ U :=
    fun n ↦ mem_sUnion.mp (h𝒰cov ▸ mem_univ (DispersionTail.lim n))
  choose U hU𝒰 hUlim using hpick
  have htail (n : ℕ) : ∃ m : ℕ, ∀ k ≥ m, DispersionTail.iso n k ∈ U n := by
    obtain ⟨V, -, hrV, -, m, hiso⟩ := (DispersionTail.isOpen_iff.mp (h𝒰o _ (hU𝒰 n))).1 n (hUlim n)
    exact ⟨m, fun k hk ↦ hiso n hrV k hk⟩
  choose m hm using htail
  let W (n : ℕ) : Set DispersionTailNat :=
    {x | x = DispersionTail.lim n ∨ ∃ k ≥ m n, x = DispersionTail.iso n k}
  have hWo (n : ℕ) : IsOpen (W n) := by
    rw [DispersionTail.isOpen_iff]
    refine ⟨fun r hr ↦ ?_, fun h ↦ by rcases h with h | ⟨_, -, h⟩ <;> cases h⟩
    rcases hr with h | ⟨_, -, h⟩
    · have hrn : r = n := by cases h; rfl
      subst hrn
      exact ⟨{r}, isOpen_discrete _, rfl, fun r' hr' ↦ Or.inl (congrArg _ hr'),
        m r, fun r' hr' k hk ↦ Or.inr ⟨k, hk, congrArg (fun a ↦ DispersionTail.iso a k) hr'⟩⟩
    · cases h
  have hWsub (n : ℕ) : W n ⊆ U n := by
    rintro x (rfl | ⟨k, hk, rfl⟩)
    · exact hUlim n
    · exact hm n k hk
  let 𝒱 : Set (Set DispersionTailNat) := insert U₀ (range W)
  refine ⟨𝒱, ?_, ?_, ?_, ?_⟩
  · rintro v (hv | ⟨n, rfl⟩)
    · exact hv ▸ h𝒰o U₀ hU₀𝒰
    · exact hWo n
  · apply eq_univ_of_forall
    intro x
    cases x with
    | apex => exact mem_sUnion.mpr ⟨U₀, mem_insert _ _, hapex₀⟩
    | iso n k =>
      exact mem_sUnion.mpr ⟨U₀, mem_insert _ _,
        (DispersionTail.isOpen_iff.mp (h𝒰o U₀ hU₀𝒰)).2 hapex₀ n k⟩
    | lim n => exact mem_sUnion.mpr ⟨W n, mem_insert_of_mem _ (mem_range_self n), Or.inl rfl⟩
  · intro x
    cases x with
    | apex =>
      have hsub : Subtype.val '' {v : 𝒱 | DispersionTail.apex ∈ v.val} ⊆ {U₀} := by
        rintro _ ⟨⟨v, hv⟩, hap, rfl⟩
        rcases hv with rfl | ⟨n, rfl⟩
        · exact mem_singleton _
        · rcases hap with h | ⟨_, -, h⟩ <;> cases h
      exact Finite.of_finite_image ((finite_singleton U₀).subset hsub) Subtype.val_injective.injOn
    | lim n =>
      have hsub : Subtype.val '' {v : 𝒱 | DispersionTail.lim n ∈ v.val} ⊆ {U₀, W n} := by
        rintro _ ⟨⟨v, hv⟩, hlim, rfl⟩
        rcases hv with rfl | ⟨k, rfl⟩
        · exact Or.inl rfl
        · rcases hlim with h | ⟨_, -, h⟩
          · have hnk : n = k := by cases h; rfl
            subst hnk; exact Or.inr rfl
          · cases h
      exact Finite.of_finite_image
        (((finite_singleton U₀).union (finite_singleton (W n))).subset hsub)
        Subtype.val_injective.injOn
    | iso n k =>
      have hsub : Subtype.val '' {v : 𝒱 | DispersionTail.iso n k ∈ v.val} ⊆ {U₀, W n} := by
        rintro _ ⟨⟨v, hv⟩, hiso, rfl⟩
        rcases hv with rfl | ⟨j, rfl⟩
        · exact Or.inl rfl
        · rcases hiso with h | ⟨_, -, h⟩
          · cases h
          · have hnj : n = j := by cases h; rfl
            subst hnj; exact Or.inr rfl
      exact Finite.of_finite_image
        (((finite_singleton U₀).union (finite_singleton (W n))).subset hsub)
        Subtype.val_injective.injOn
  · rintro v (hv | ⟨n, rfl⟩)
    · exact ⟨U₀, hU₀𝒰, hv ▸ subset_rfl⟩
    · exact ⟨U n, hU𝒰 n, hWsub n⟩

end DispersionTailNat

/-! ### 2. `MillerTwoLimitMadPsi`: `MillerAttach hCH (TwoLimitSequence ⊕ MADPsiSpace)` -/

/-- Under CH, attaching `TwoLimitSequence ⊕ MADPsiSpace` to the punctured Miller biconnected set
produces a T₁, non-Hausdorff, non-compact, non-paracompact, countably metacompact, connected,
dispersion-free biconnected, non-strongly-connected, totally path disconnected space. -/
abbrev MillerTwoLimitMadPsi (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) : Type :=
  S2MillerRefinements.MillerAttach hCH (TwoLimitSequence ⊕ MADPsiSpace)

namespace MillerTwoLimitMadPsi

private theorem isClosedEmbedding_inl :
    IsClosedEmbedding (Sum.inl : TwoLimitSequence → TwoLimitSequence ⊕ MADPsiSpace) :=
  IsClosedEmbedding.inl

private theorem isClosedEmbedding_inr :
    IsClosedEmbedding (Sum.inr : MADPsiSpace → TwoLimitSequence ⊕ MADPsiSpace) :=
  IsClosedEmbedding.inr

private theorem countablyMetacompactSpace_sum :
    CountablyMetacompactSpace (TwoLimitSequence ⊕ MADPsiSpace) := by
  let _ : CountablyMetacompactSpace TwoLimitSequence :=
    S2MillerRefinements.countablyMetacompactSpace_of_countable_t1
  exact countablyMetacompactSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩

/-- `MillerTwoLimitMadPsi` is nonempty. -/
theorem nonempty (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    Nonempty (MillerTwoLimitMadPsi hCH) :=
  inferInstance

/-- `MillerTwoLimitMadPsi` is nontrivial. -/
theorem nontrivial (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    Nontrivial (MillerTwoLimitMadPsi hCH) :=
  S2MillerRefinements.MillerAttach.nontrivial

/-- `MillerTwoLimitMadPsi` is T₁. -/
theorem t1Space (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    T1Space (MillerTwoLimitMadPsi hCH) := by
  refine ⟨fun x ↦ isOpen_compl_iff.mp ?_⟩
  rw [S2MillerRefinements.MillerAttach.isOpen_iff]
  cases x with
  | old z =>
    refine ⟨?_, fun d _ ↦ ?_⟩
    · have heq : S2MillerRefinements.MillerAttach.old ⁻¹'
          ({S2MillerRefinements.MillerAttach.old z}ᶜ : Set (MillerTwoLimitMadPsi hCH)) = {z}ᶜ := by
        ext w; simp
      rw [heq]
      exact isClosed_singleton.isOpen_compl
    · let ε : ℝ := dist z.val (S2MillerRefinements.millerOffSeedPoint hCH)
      have hε : 0 < ε := dist_pos.mpr z.property
      refine ⟨univ, ε, 1, isOpen_univ, trivial, hε, zero_lt_one, le_rfl, fun w hw ↦ ?_⟩
      cases w with
      | rem _ => simp
      | old v =>
        intro hvz
        have hveq : v = z := by cases hvz; rfl
        subst hveq
        exact lt_irrefl _ (Metric.mem_ball.mp hw.1)
  | rem d₀ =>
    refine ⟨?_, fun d hd ↦ ?_⟩
    · have heq : S2MillerRefinements.MillerAttach.old ⁻¹'
          ({S2MillerRefinements.MillerAttach.rem d₀}ᶜ : Set (MillerTwoLimitMadPsi hCH)) = univ := by
        ext w; simp
      rw [heq]
      exact isOpen_univ
    · have hne : d ≠ d₀ := fun h ↦ hd (congrArg S2MillerRefinements.MillerAttach.rem h)
      refine ⟨{d₀}ᶜ, 1, 1, isClosed_singleton.isOpen_compl, hne, zero_lt_one, zero_lt_one, le_rfl,
        fun w hw ↦ ?_⟩
      cases w with
      | old _ => simp
      | rem d' =>
        intro hEq
        exact hw (by cases hEq; rfl)

/-- `MillerTwoLimitMadPsi` is not Hausdorff. -/
theorem not_t2Space (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬T2Space (MillerTwoLimitMadPsi hCH) := by
  intro _
  let _ : T2Space (TwoLimitSequence ⊕ MADPsiSpace) :=
    (S2MillerRefinements.MillerAttach.isClosedEmbedding_rem
      (hCH := hCH) (D := TwoLimitSequence ⊕ MADPsiSpace)).isEmbedding.t2Space
  exact TwoLimitSequence.not_t2Space isClosedEmbedding_inl.isEmbedding.t2Space

/-- `MillerTwoLimitMadPsi` is biconnected. -/
theorem biconnectedSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    BiconnectedSpace (MillerTwoLimitMadPsi hCH) :=
  S2MillerRefinements.MillerAttach.biconnectedSpace

/-- `MillerTwoLimitMadPsi` has no dispersion point. -/
theorem not_hasDispersionPoint (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬HasDispersionPoint (MillerTwoLimitMadPsi hCH) :=
  S2MillerRefinements.MillerAttach.not_hasDispersionPoint

/-- `MillerTwoLimitMadPsi` is not strongly connected. -/
theorem not_stronglyConnectedSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬StronglyConnectedSpace (MillerTwoLimitMadPsi hCH) :=
  S2MillerRefinements.MillerAttach.not_stronglyConnectedSpace

/-- `MillerTwoLimitMadPsi` is countably metacompact. -/
theorem countablyMetacompactSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    CountablyMetacompactSpace (MillerTwoLimitMadPsi hCH) := by
  let _ := countablyMetacompactSpace_sum
  exact S2MillerRefinements.MillerAttach.countablyMetacompactSpace

/-- `MillerTwoLimitMadPsi` is not paracompact, as `MADPsiSpace` embeds as a closed subspace. -/
theorem not_paracompactSpace (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ¬ParacompactSpace (MillerTwoLimitMadPsi hCH) := by
  intro hp
  have hcomp : IsClosedEmbedding
      (S2MillerRefinements.MillerAttach.rem (hCH := hCH) (D := TwoLimitSequence ⊕ MADPsiSpace) ∘
        Sum.inr) :=
    (S2MillerRefinements.MillerAttach.isClosedEmbedding_rem
      (hCH := hCH) (D := TwoLimitSequence ⊕ MADPsiSpace)).comp isClosedEmbedding_inr
  have hpara : ParacompactSpace MADPsiSpace := hcomp.paracompactSpace
  exact MADPsiSpace.not_countablyParacompactSpace inferInstance

end MillerTwoLimitMadPsi

/-! ### 3. Additional properties of `CircleDoubledSequence` -/

namespace CircleDoubledSequence

/-- `CircleDoubledSequence` is not strongly connected: the real part of the circle projection is
continuous and nonconstant. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace CircleDoubledSequence := by
  intro ⟨h⟩
  have heq := h ⟨fun x ↦ (proj x : ℂ).re,
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_proj)⟩ (pt 1) (pt (-1))
  norm_num [proj] at heq

private theorem seqAngle_pos' (n : ℕ) : 0 < seqAngle n := by
  dsimp only [seqAngle]; positivity

private theorem seqAngle_le_quarter' (n : ℕ) : seqAngle n ≤ 1 / 4 := by
  dsimp only [seqAngle]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Given two points `x ≠ y` in `CircleDoubledSequence` and `θ ∈ (0, 2π]` with
`proj x * Circle.exp θ = proj y`, build an injective path from `x` to `y` along `pt`. -/
private def circleArc (x y : CircleDoubledSequence) (hxy : x ≠ y) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ2pi : θ ≤ 2 * Real.pi) (hend : proj x * Circle.exp θ = proj y) :
    {p : Path x y // Function.Injective p} := by
  let γ : unitInterval → Circle := fun t ↦ proj x * Circle.exp ((t : ℝ) * θ)
  have hγ_cont : Continuous γ :=
    continuous_const.mul (Circle.exp.continuous.comp (continuous_subtype_val.mul continuous_const))
  have hγ0 : γ 0 = proj x := by simp [γ]
  have hγ1 : γ 1 = proj y := by
    dsimp only [γ]
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [h1, one_mul, hend]
  have hγ_inj_open : ∀ s t : unitInterval, s ≠ 0 → s ≠ 1 → t ≠ 0 → t ≠ 1 →
      γ s = γ t → s = t := by
    intro s t hs0 hs1 ht0 ht1 hst
    have hexp : Circle.exp ((s : ℝ) * θ) = Circle.exp ((t : ℝ) * θ) := mul_left_cancel hst
    have hs_pos : (0 : ℝ) < (s : ℝ) :=
      lt_of_le_of_ne s.property.1 (fun h ↦ hs0 (Subtype.ext h.symm))
    have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h ↦ hs1 (Subtype.ext h))
    have ht_pos : (0 : ℝ) < (t : ℝ) :=
      lt_of_le_of_ne t.property.1 (fun h ↦ ht0 (Subtype.ext h.symm))
    have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h ↦ ht1 (Subtype.ext h))
    have hdiff : |(s : ℝ) * θ - (t : ℝ) * θ| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> nlinarith
    have heq_mul : (s : ℝ) * θ = (t : ℝ) * θ := by
      rw [Circle.exp_eq_exp] at hexp
      obtain ⟨k, hk⟩ := hexp
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
        have h2 : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          nlinarith [Real.pi_pos]
        have h3 : (s : ℝ) * θ - (t : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by linarith
        linarith [h3 ▸ hdiff]
      subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hk; exact hk
    exact Subtype.ext (mul_right_cancel₀ hθ0.ne' heq_mul)
  have hγ_ne_x : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → γ t ≠ proj x := by
    intro t ht0 ht1 h
    have hexp : Circle.exp ((t : ℝ) * θ) = Circle.exp 0 := by
      have := mul_left_cancel (h.trans (by simp : proj x = proj x * Circle.exp 0))
      exact this
    have ht_pos : (0 : ℝ) < (t : ℝ) :=
      lt_of_le_of_ne t.property.1 (fun h' ↦ ht0 (Subtype.ext h'.symm))
    have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h' ↦ ht1 (Subtype.ext h'))
    rw [Circle.exp_eq_exp] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hk_pos : 0 < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : (0 : ℤ) < k := by exact_mod_cast hk_pos
      exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    nlinarith [Real.pi_pos]
  have hγ_ne_y : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → γ t ≠ proj y := by
    intro t ht0 ht1 h
    have hexp : Circle.exp ((t : ℝ) * θ) = Circle.exp θ := mul_left_cancel (h.trans hend.symm)
    have ht_pos : (0 : ℝ) < (t : ℝ) :=
      lt_of_le_of_ne t.property.1 (fun h' ↦ ht0 (Subtype.ext h'.symm))
    have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h' ↦ ht1 (Subtype.ext h'))
    rw [Circle.exp_eq_exp] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hk_neg : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have hk1 : (k : ℝ) ≤ -1 := by
      have : k < (0 : ℤ) := by exact_mod_cast hk_neg
      exact_mod_cast (show k ≤ (-1 : ℤ) by omega)
    nlinarith [Real.pi_pos]
  let f : unitInterval → CircleDoubledSequence := fun t ↦
    if t = 0 then x else if t = 1 then y else pt (γ t)
  have hf_inj : Function.Injective f := by
    intro s t hst
    dsimp only [f] at hst
    by_cases hs0 : s = 0
    · subst hs0; simp only [↓reduceIte] at hst
      by_cases ht0 : t = 0
      · exact ht0.symm
      · simp only [ht0, ↓reduceIte] at hst
        by_cases ht1 : t = 1
        · simp only [ht1, ↓reduceIte] at hst; exact (hxy hst).elim
        · simp only [ht1, ↓reduceIte] at hst
          exact (hγ_ne_x t ht0 ht1 (congrArg proj hst.symm)).elim
    · simp only [hs0, ↓reduceIte] at hst
      by_cases hs1 : s = 1
      · subst hs1; simp only [↓reduceIte] at hst
        by_cases ht0 : t = 0
        · simp only [ht0, ↓reduceIte] at hst; exact (hxy hst.symm).elim
        · simp only [ht0, ↓reduceIte] at hst
          by_cases ht1 : t = 1
          · exact ht1.symm
          · simp only [ht1, ↓reduceIte] at hst
            exact (hγ_ne_y t ht0 ht1 (congrArg proj hst.symm)).elim
      · simp only [hs1, ↓reduceIte] at hst
        by_cases ht0 : t = 0
        · simp only [ht0, ↓reduceIte] at hst
          exact (hγ_ne_x s hs0 hs1 (congrArg proj hst)).elim
        · simp only [ht0, ↓reduceIte] at hst
          by_cases ht1 : t = 1
          · simp only [ht1, ↓reduceIte] at hst
            exact (hγ_ne_y s hs0 hs1 (congrArg proj hst)).elim
          · simp only [ht1, ↓reduceIte] at hst
            exact hγ_inj_open s t hs0 hs1 ht0 ht1 (pt.inj hst)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      rw [ContinuousAt, tendsto_nhds]
      intro U hUo h0U
      have hxU : x ∈ U := by simpa [f] using h0U
      have hball_nhds : ∀ ε > 0, γ ⁻¹' Metric.ball (proj x) ε ∈ 𝓝 (0 : unitInterval) := fun ε hε ↦
        hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact Metric.ball_mem_nhds _ hε)
      have hne1 : ({(1 : unitInterval)}ᶜ : Set unitInterval) ∈ 𝓝 (0 : unitInterval) :=
        isOpen_compl_singleton.mem_nhds zero_ne_one
      cases x with
      | pt z =>
        obtain ⟨ε, hε, hs⟩ := hUo.1 z hxU
        filter_upwards [hball_nhds ε hε, hne1] with s hs_ball hs1
        have hs1' : s ≠ 1 := hs1
        by_cases hs0 : s = 0
        · simpa [f, hs0] using hxU
        · change (if s = 0 then pt z else if s = 1 then y else pt (γ s)) ∈ U
          simp only [hs0, hs1', ↓reduceIte]
          exact hs (pt (γ s)) hs_ball fun _ _ h ↦ by cases h
      | twin n =>
        obtain ⟨ε, hε, hs⟩ := hUo.2 n hxU
        filter_upwards [hball_nhds ε hε, hne1] with s hs_ball hs1
        have hs1' : s ≠ 1 := hs1
        by_cases hs0 : s = 0
        · simpa [f, hs0] using hxU
        · change (if s = 0 then twin n else if s = 1 then y else pt (γ s)) ∈ U
          simp only [hs0, hs1', ↓reduceIte]
          exact hs (pt (γ s)) hs_ball fun h ↦ hγ_ne_x s hs0 hs1' (pt.inj h)
    · by_cases ht1 : t = 1
      · subst ht1
        rw [ContinuousAt, tendsto_nhds]
        intro U hUo h1U
        have hyU : y ∈ U := by simpa [f] using h1U
        have hball_nhds : ∀ ε > 0, γ ⁻¹' Metric.ball (proj y) ε ∈ 𝓝 (1 : unitInterval) :=
          fun ε hε ↦
            hγ_cont.continuousAt.preimage_mem_nhds (by rw [hγ1]; exact Metric.ball_mem_nhds _ hε)
        have hne0 : ({(0 : unitInterval)}ᶜ : Set unitInterval) ∈ 𝓝 (1 : unitInterval) :=
          isOpen_compl_singleton.mem_nhds one_ne_zero
        cases y with
        | pt z =>
          obtain ⟨ε, hε, hs⟩ := hUo.1 z hyU
          filter_upwards [hball_nhds ε hε, hne0] with s hs_ball hs0
          have hs0' : s ≠ 0 := hs0
          by_cases hs1 : s = 1
          · simpa [f, hs1] using hyU
          · change (if s = 0 then x else if s = 1 then pt z else pt (γ s)) ∈ U
            simp only [hs0', hs1, ↓reduceIte]
            exact hs (pt (γ s)) hs_ball fun _ _ h ↦ by cases h
        | twin n =>
          obtain ⟨ε, hε, hs⟩ := hUo.2 n hyU
          filter_upwards [hball_nhds ε hε, hne0] with s hs_ball hs0
          have hs0' : s ≠ 0 := hs0
          by_cases hs1 : s = 1
          · simpa [f, hs1] using hyU
          · change (if s = 0 then x else if s = 1 then twin n else pt (γ s)) ∈ U
            simp only [hs0', hs1, ↓reduceIte]
            exact hs (pt (γ s)) hs_ball fun h ↦ hγ_ne_y s hs0' hs1 (pt.inj h)
      · have hcont_pt : ContinuousAt (fun s : unitInterval ↦ pt (γ s)) t :=
          (continuous_pt.comp hγ_cont).continuousAt
        refine hcont_pt.congr ?_
        have hopen : IsOpen ({(0 : unitInterval), 1}ᶜ : Set unitInterval) :=
          ((finite_singleton _).union (finite_singleton _)).isClosed.isOpen_compl
        filter_upwards [hopen.mem_nhds (by simp [ht0, ht1])] with s hs
        have hs0 : s ≠ 0 := fun h ↦ hs (Or.inl h)
        have hs1 : s ≠ 1 := fun h ↦ hs (Or.inr h)
        change pt (γ s) = if s = 0 then x else if s = 1 then y else pt (γ s)
        simp only [hs0, hs1, ↓reduceIte]
  exact ⟨⟨⟨f, hf_cont⟩, by simp [f], by simp [f]⟩, hf_inj⟩

/-- `CircleDoubledSequence` is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace CircleDoubledSequence := by
  refine ⟨fun x y hxy ↦ ?_⟩
  by_cases hp : proj x = proj y
  · obtain ⟨p, hp_inj⟩ := circleArc x y hxy (2 * Real.pi) (by positivity) le_rfl (by
      rw [hp]; simp [Circle.exp_two_pi])
    exact ⟨p, hp_inj⟩
  · let w : Circle := (proj x)⁻¹ * proj y
    have hw1 : w ≠ 1 := fun h ↦ hp (by
      have := congrArg (proj x * ·) h
      simpa [w] using this.symm)
    let a : ℝ := Complex.arg (w : ℂ)
    have ha_ne0 : a ≠ 0 := by
      intro ha0
      apply hw1
      apply Subtype.ext
      have hnorm : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
      have hre : (w : ℂ) = ↑‖(w : ℂ)‖ * Complex.exp (↑a * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I (w : ℂ)).symm
      rw [hnorm, ha0] at hre
      simpa using hre
    let θ : ℝ := if 0 < a then a else a + 2 * Real.pi
    have hθ0 : 0 < θ := by
      dsimp only [θ]
      split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg (w : ℂ)]
    have hθ2pi : θ ≤ 2 * Real.pi := by
      dsimp only [θ]
      split_ifs with h
      · linarith [Complex.arg_le_pi (w : ℂ), Real.pi_pos]
      · have : a < 0 := lt_of_le_of_ne (not_lt.mp h) ha_ne0
        linarith
    have hexp : Circle.exp θ = w := by
      have hexp_a : Circle.exp a = w := by
        apply Subtype.ext
        rw [Circle.coe_exp]
        have hnorm : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
        have hre := Complex.norm_mul_exp_arg_mul_I (w : ℂ)
        rw [hnorm, Complex.ofReal_one, one_mul] at hre
        exact hre
      dsimp only [θ]
      split_ifs with h
      · exact hexp_a
      · rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
        exact hexp_a
    have hend : proj x * Circle.exp θ = proj y := by
      rw [hexp]; simp [w]
    obtain ⟨p, hp_inj⟩ := circleArc x y hxy θ hθ0 hθ2pi hend
    exact ⟨p, hp_inj⟩

/-- Between `seqAngle n` and any distinct real `v`, there is an angle `α` whose exponential avoids
every doubled point `seqPt k`. -/
private theorem exists_nonSeq_angle (n : ℕ) {v : ℝ} (hv : v ≠ seqAngle n) :
    ∃ α : ℝ, ((seqAngle n < α ∧ α < v) ∨ (v < α ∧ α < seqAngle n)) ∧
      (∀ k : ℕ, Circle.exp α ≠ seqPt k) := by
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · let α : ℝ := (max v (1 / ((n : ℝ) + 5)) + seqAngle n) / 2
    have h5 : 1 / ((n : ℝ) + 5) < seqAngle n := by
      dsimp only [seqAngle]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hlt1 : v < α := by dsimp [α]; linarith [le_max_left v (1 / ((n : ℝ) + 5)), h5]
    have hlt2 : α < seqAngle n := by dsimp [α]; linarith [max_lt hlt h5]
    refine ⟨α, Or.inr ⟨hlt1, hlt2⟩, fun k heq ↦ ?_⟩
    have hα_pos : 0 < α := by
      have hpos5 : (0 : ℝ) < 1 / ((n : ℝ) + 5) := by positivity
      dsimp [α]; linarith [le_max_right v (1 / ((n : ℝ) + 5)), seqAngle_pos' n]
    have hα_le : α ≤ 1 := hlt2.le.trans ((seqAngle_le_quarter' n).trans (by norm_num))
    have hpi : (1 : ℝ) - 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hα_eq : α = seqAngle k := Circle.exp_injOn_Icc hpi ⟨hα_pos.le, hα_le⟩
      ⟨(seqAngle_pos' k).le, (seqAngle_le_quarter' k).trans (by norm_num)⟩ heq
    have hgt5 : 1 / ((n : ℝ) + 5) < seqAngle k := by
      rw [← hα_eq]; dsimp [α]; linarith [le_max_right v (1 / ((n : ℝ) + 5)), h5]
    have hlt4 : seqAngle k < 1 / ((n : ℝ) + 4) := hα_eq ▸ hlt2
    have hk1 : (k : ℝ) + 4 < (n : ℝ) + 5 := by
      dsimp only [seqAngle] at hgt5
      have h := (one_div_lt_one_div (by positivity : (0 : ℝ) < (n : ℝ) + 5)
        (by positivity : (0 : ℝ) < (k : ℝ) + 4)).mp hgt5
      linarith
    have hk2 : (n : ℝ) + 4 < (k : ℝ) + 4 := by
      dsimp only [seqAngle] at hlt4
      have h := (one_div_lt_one_div (by positivity : (0 : ℝ) < (k : ℝ) + 4)
        (by positivity : (0 : ℝ) < (n : ℝ) + 4)).mp hlt4
      linarith
    have hk_nat1 : k < n + 1 := by exact_mod_cast (show (k : ℝ) < (n : ℝ) + 1 by linarith)
    have hk_nat2 : n < k := by exact_mod_cast (show (n : ℝ) < (k : ℝ) by linarith)
    omega
  · let α : ℝ := (seqAngle n + min v (1 / ((n : ℝ) + 3))) / 2
    have h3 : seqAngle n < 1 / ((n : ℝ) + 3) := by
      dsimp only [seqAngle]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hlt1 : seqAngle n < α := by dsimp [α]; linarith [lt_min hgt h3]
    have hlt2 : α < v := by dsimp [α]; linarith [min_le_left v (1 / ((n : ℝ) + 3)), hgt]
    refine ⟨α, Or.inl ⟨hlt1, hlt2⟩, fun k heq ↦ ?_⟩
    have hα_pos : 0 < α := (seqAngle_pos' n).trans hlt1
    have hα_le : α ≤ 1 := by
      have h3le : 1 / ((n : ℝ) + 3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      dsimp [α]; linarith [min_le_right v (1 / ((n : ℝ) + 3)), seqAngle_le_quarter' n]
    have hpi : (1 : ℝ) - 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hα_eq : α = seqAngle k := Circle.exp_injOn_Icc hpi ⟨hα_pos.le, hα_le⟩
      ⟨(seqAngle_pos' k).le, (seqAngle_le_quarter' k).trans (by norm_num)⟩ heq
    have hlt3 : seqAngle k < 1 / ((n : ℝ) + 3) := by
      rw [← hα_eq]; dsimp [α]; linarith [min_le_right v (1 / ((n : ℝ) + 3)), h3]
    have hgt4 : 1 / ((n : ℝ) + 4) < seqAngle k := hα_eq ▸ hlt1
    have hk1 : (n : ℝ) + 3 < (k : ℝ) + 4 := by
      dsimp only [seqAngle] at hlt3
      have h := (one_div_lt_one_div (by positivity : (0 : ℝ) < (k : ℝ) + 4)
        (by positivity : (0 : ℝ) < (n : ℝ) + 3)).mp hlt3
      linarith
    have hk2 : (k : ℝ) + 4 < (n : ℝ) + 4 := by
      dsimp only [seqAngle] at hgt4
      have h := (one_div_lt_one_div (by positivity : (0 : ℝ) < (n : ℝ) + 4)
        (by positivity : (0 : ℝ) < (k : ℝ) + 4)).mp hgt4
      linarith
    have hk_nat1 : n < k + 1 := by exact_mod_cast (show (n : ℝ) < (k : ℝ) + 1 by linarith)
    have hk_nat2 : k < n := by exact_mod_cast (show (k : ℝ) < (n : ℝ) by linarith)
    omega

/-- `CircleDoubledSequence` is not locally arc connected at `pt 1`. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace CircleDoubledSequence := by
  intro hLA
  let W : Set CircleDoubledSequence := {y | 0 < (proj y : ℂ).re}
  have hWo : IsOpen W :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_proj))
  have h1W : pt 1 ∈ W := by simp [W, proj]
  obtain ⟨V, hVo, h1V, hVW, hV_arc⟩ := hLA.exists_open (pt 1) W hWo h1W
  obtain ⟨ε, hε, hball⟩ := hVo.1 1 h1V
  have hex_n : ∃ n : ℕ, dist (seqPt n) 1 < ε := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 4) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hang : Tendsto seqAngle atTop (𝓝 0) := by
      have hfun : seqAngle = fun n : ℕ ↦ ((n : ℝ) + 4)⁻¹ := funext fun n ↦ one_div _
      rw [hfun]
      exact tendsto_inv_atTop_zero.comp h1
    have hseq : Tendsto seqPt atTop (𝓝 (1 : Circle)) := by
      have h0 : Circle.exp (0 : ℝ) = (1 : Circle) := by simp
      rw [← h0]
      exact (Circle.exp.continuous.tendsto 0).comp hang
    obtain ⟨n, hn⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hseq ε hε)
    exact ⟨n, hn n le_rfl⟩
  obtain ⟨n, hn_dist⟩ := hex_n
  have hptV : pt (seqPt n) ∈ V := hball (pt (seqPt n)) hn_dist fun m hm h ↦ by cases h
  have htwV : twin n ∈ V := hball (twin n) hn_dist fun m hm _ ↦ by
    have hlt : (1 : ℝ) - 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hm_mem : seqAngle m ∈ Icc (0 : ℝ) 1 :=
      ⟨(seqAngle_pos' m).le, (seqAngle_le_quarter' m).trans (by norm_num)⟩
    have h1 : Circle.exp (0 : ℝ) = (1 : Circle) := by simp
    exact (seqAngle_pos' m).ne' (Circle.exp_injOn_Icc hlt hm_mem h0 (hm.symm.trans h1.symm))
  have hne : (⟨pt (seqPt n), hptV⟩ : V) ≠ ⟨twin n, htwV⟩ := fun h ↦ by
    have := congrArg Subtype.val h; cases this
  obtain ⟨p, hp_inj⟩ := hV_arc.exists_injective_path _ _ hne
  let g : unitInterval → ℝ := fun t ↦ Real.arcsin ((proj (p t).val : ℂ).im)
  have hg_cont : Continuous g :=
    Real.continuous_arcsin.comp (Complex.continuous_im.comp
      (continuous_subtype_val.comp
        (continuous_proj.comp (continuous_subtype_val.comp p.continuous))))
  have hg_exp : ∀ t : unitInterval, Circle.exp (g t) = proj (p t).val := by
    intro t
    have hre : 0 < (proj (p t).val : ℂ).re := hVW (p t).property
    have hunit : (proj (p t).val : ℂ).re ^ 2 + (proj (p t).val : ℂ).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (proj (p t).val : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
      nlinarith
    have him_le : |(proj (p t).val : ℂ).im| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    apply Subtype.ext
    apply Complex.ext
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]
      have hsub : 1 - (proj (p t).val : ℂ).im ^ 2 = (proj (p t).val : ℂ).re ^ 2 := by linarith
      rw [hsub, Real.sqrt_sq hre.le]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_arcsin (abs_le.mp him_le).1 (abs_le.mp him_le).2
  have hg_lt_half_pi : ∀ t : unitInterval, |g t| < Real.pi / 2 := fun t ↦ by
    have hre : 0 < (proj (p t).val : ℂ).re := hVW (p t).property
    have hunit : (proj (p t).val : ℂ).re ^ 2 + (proj (p t).val : ℂ).im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq (proj (p t).val : ℂ)
      rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
      nlinarith
    have him_lt : |(proj (p t).val : ℂ).im| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith
    rw [abs_lt]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp him_lt).1,
      Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp him_lt).2⟩
  have hg0 : g 0 = seqAngle n := by
    dsimp only [g]
    rw [p.source]
    change Real.arcsin ((Circle.exp (seqAngle n) : ℂ).im) = seqAngle n
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.arcsin_sin (by linarith [seqAngle_pos' n, Real.pi_pos])
      (by linarith [seqAngle_le_quarter' n, Real.two_le_pi])
  have hg1 : g 1 = seqAngle n := by
    dsimp only [g]
    rw [p.target]
    change Real.arcsin ((Circle.exp (seqAngle n) : ℂ).im) = seqAngle n
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.arcsin_sin (by linarith [seqAngle_pos' n, Real.pi_pos])
      (by linarith [seqAngle_le_quarter' n, Real.two_le_pi])
  let mid : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmid0 : mid ≠ 0 := fun h ↦ by have := congrArg Subtype.val h; norm_num [mid] at this
  have hmid1 : mid ≠ 1 := fun h ↦ by have := congrArg Subtype.val h; norm_num [mid] at this
  have hg_mid_ne : g mid ≠ seqAngle n := by
    intro heq
    have hproj : proj (p mid).val = seqPt n := by rw [← hg_exp mid, heq]; rfl
    cases hpm : (p mid).val with
    | pt z =>
      rw [hpm] at hproj
      have hz : z = seqPt n := hproj
      subst hz
      have : p mid = p 0 := Subtype.ext (by rw [p.source, hpm])
      exact hmid0 (hp_inj this)
    | twin k =>
      rw [hpm] at hproj
      have hlt : (1 : ℝ) - 0 < 2 * Real.pi := by linarith [Real.two_le_pi]
      have hkn : k = n := by
        have h1 := Circle.exp_injOn_Icc hlt
          ⟨(seqAngle_pos' k).le, (seqAngle_le_quarter' k).trans (by norm_num)⟩
          ⟨(seqAngle_pos' n).le, (seqAngle_le_quarter' n).trans (by norm_num)⟩ hproj
        dsimp only [seqAngle] at h1
        have hinv : (k : ℝ) + 4 = (n : ℝ) + 4 := by
          have := congrArg Inv.inv h1; simpa [one_div] using this
        exact_mod_cast (show (k : ℝ) = (n : ℝ) by linarith)
      subst hkn
      have : p mid = p 1 := Subtype.ext (by rw [p.target, hpm])
      exact hmid1 (hp_inj this)
  obtain ⟨α, hα_bet, hα_not⟩ := exists_nonSeq_angle n hg_mid_ne
  have h0mid : (0 : unitInterval) ≤ mid := Subtype.mk_le_mk.mpr (by norm_num)
  have hmid1_le : mid ≤ (1 : unitInterval) := Subtype.mk_le_mk.mpr (by norm_num)
  have h1 : ∃ t₁ ∈ Icc (0 : unitInterval) mid, g t₁ = α := by
    rcases hα_bet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc h0mid hg_cont.continuousOn ⟨hg0 ▸ h1.le, h2.le⟩
    · exact intermediate_value_Icc' h0mid hg_cont.continuousOn ⟨h1.le, hg0 ▸ h2.le⟩
  have h2 : ∃ t₂ ∈ Icc mid (1 : unitInterval), g t₂ = α := by
    rcases hα_bet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc' hmid1_le hg_cont.continuousOn ⟨hg1 ▸ h1.le, h2.le⟩
    · exact intermediate_value_Icc hmid1_le hg_cont.continuousOn ⟨h1.le, hg1 ▸ h2.le⟩
  obtain ⟨t₁, ht₁, hg₁⟩ := h1
  obtain ⟨t₂, ht₂, hg₂⟩ := h2
  have ht₁_ne : t₁ ≠ mid := fun h ↦ by
    rw [h] at hg₁
    rcases hα_bet with ⟨_, hlt⟩ | ⟨hlt, _⟩ <;> linarith
  have hp_eq : p t₁ = p t₂ := by
    have hproj1 : proj (p t₁).val = Circle.exp α := by rw [← hg_exp t₁, hg₁]
    have hproj2 : proj (p t₂).val = Circle.exp α := by rw [← hg_exp t₂, hg₂]
    have hval : (p t₁).val = (p t₂).val := by
      cases h1' : (p t₁).val with
      | twin k =>
        rw [h1'] at hproj1
        exact (hα_not k hproj1.symm).elim
      | pt z₁ =>
        cases h2' : (p t₂).val with
        | twin k =>
          rw [h2'] at hproj2
          exact (hα_not k hproj2.symm).elim
        | pt z₂ =>
          rw [h1'] at hproj1; rw [h2'] at hproj2
          exact congrArg pt (hproj1.trans hproj2.symm)
    exact Subtype.ext hval
  have ht_eq : t₁ = t₂ := hp_inj hp_eq
  exact ht₁_ne (le_antisymm ht₁.2 (ht_eq ▸ ht₂.1))

end CircleDoubledSequence

end TopologyByExample
