/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Separation.CompletelyRegular
public import LeanPool.TopologyByExample.Spaces.SorgenfreyPlane
public import LeanPool.TopologyByExample.Theorems.Category
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.OrderTopology
public import LeanPool.TopologyByExample.Theorems.PSpaces
public import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.RealUltrafilters
public import LeanPool.TopologyByExample.Theorems.SmallClasses
public import LeanPool.TopologyByExample.Theorems.Submetrizable
public import LeanPool.TopologyByExample.Theorems.UniqueSequentialLimits

/-!
# Theorems integrated from Engelking's *General Topology* and related gaps

This module formalises high-impact topological implications and operator transfer rules
surfaced while auditing and integrating the Tier-2 formalisation of Engelking's
*General Topology* against the canonical property database:

* `TopologyByExample.baireSpace_of_scatteredSpace`: every scattered space is a Baire space.
* `TopologyByExample.realcompactSpace_of_lindelofSpace`: every Tychonoff Lindelöf space is
  realcompact (Engelking 3.11.12).
* `TopologyByExample.metrizableSpace_of_submetrizableSpace_of_countablyCompactSpace`: every
  countably compact submetrizable space is metrizable (generalising Engelking 3.1.13).
* `TopologyByExample.discreteTopology_of_sequentialSpace_of_sequentiallyDiscreteSpace`:
  every sequentially discrete sequential space is discrete.
* `TopologyByExample.t2Space_of_firstCountableTopology_of_uniqueSequentialLimitsSpace`:
  every first countable space with unique sequential limits is Hausdorff.
* `TopologyByExample.hereditarilyLindelofSpace_of_countable`: every countable space is
  hereditarily Lindelöf.
* `TopologyByExample.realcompactSpace_of_discreteTopology_of_mk_eq_continuum`: a discrete
  space of cardinality `𝔠` is realcompact (Engelking 3.11.13).
* Sum and product transfers for realcompactness, countability, paracompactness, countable
  paracompactness, metacompactness, Baire spaces, and hereditary Lindelöfness.
* `TopologyByExample.anticompactSpace_of_pSpace_of_t1Space`: every `T₁` P-space is anticompact.
* `TopologyByExample.submetrizableSpace_of_countable_of_functionallyHausdorffSpace`: every
  countable functionally Hausdorff space is submetrizable.
* `TopologyByExample.kcSpace_of_anticompactSpace_of_t1Space`: every `T₁` anticompact space is KC.
* `TopologyByExample.discreteTopology_of_anticompactSpace_of_t1Space_of_weaklyLocallyCompactSpace`:
  every weakly locally compact `T₁` anticompact space is discrete.
* `realcompactSpace_of_submetrizableSpace_of_completelyRegularSpace_of_mk_le_two_pow_continuum`:
  every completely regular submetrizable space of cardinality at most `2 ^ 𝔠` is realcompact
  (Ulam, Shirota, Gillman–Jerison 8.17, Engelking 3.11.B / 3.11.D).
* `TopologyByExample.firstCountableTopology_of_linearlyOrderable_of_ccc`,
  `TopologyByExample.hereditarilyLindelofSpace_of_linearlyOrderable_of_ccc`, and
  `TopologyByExample.secondCountableTopology_of_linearlyOrderable_of_preconnected_of_separable`:
  order-topology countability and Lindelöfness theorems (Engelking 3.12.4).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open scoped Cardinal TopologyByExample.SorgenfreyLine

namespace TopologyByExample

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Scattered spaces are Baire -/

/-- Every scattered space is a Baire space: every nonempty open set contains a point isolated
in the space, and every dense open set contains every isolated point. -/
theorem baireSpace_of_scatteredSpace [hS : ScatteredSpace X] : BaireSpace X := by
  refine ⟨fun f _ hd ↦ dense_iff_inter_open.2 fun U hUo hUne ↦ ?_⟩
  have hnotp : ¬Preperfect U := fun hp ↦ hUne.ne_empty (hS.eq_empty_of_preperfect U hp)
  unfold Preperfect at hnotp
  push Not at hnotp
  obtain ⟨x, hxU, hxnotacc⟩ := hnotp
  rw [accPt_iff_nhds] at hxnotacc
  push Not at hxnotacc
  obtain ⟨V, hVx, hVU⟩ := hxnotacc
  have hsing_nhds : ({x} : Set X) ∈ 𝓝 x := by
    filter_upwards [hVx, hUo.mem_nhds hxU] with y hyV hyU
    exact hVU y ⟨hyV, hyU⟩
  have hsing_open : IsOpen ({x} : Set X) := (isOpen_singleton_iff_nhds_eq_pure x).2
    (le_antisymm (le_pure_iff.2 hsing_nhds) (pure_le_nhds x))
  refine ⟨x, hxU, mem_iInter.2 fun n ↦ ?_⟩
  obtain ⟨y, hyx, hyfn⟩ := (hd n).inter_open_nonempty {x} hsing_open (singleton_nonempty x)
  rwa [mem_singleton_iff.1 hyx] at hyfn

/-! ### Tychonoff Lindelöf spaces are realcompact (Engelking 3.11.12) -/

/-- Every Tychonoff Lindelöf space is realcompact (Engelking 3.11.12). -/
theorem realcompactSpace_of_lindelofSpace [CompletelyRegularSpace X] [T0Space X]
    [LindelofSpace X] : RealcompactSpace X := by
  classical
  have : T35Space X := ⟨⟩
  refine RealcompactSpace.of_real_ultrafilters fun F hF ↦ ?_
  by_contra hnoconv
  push Not at hnoconv
  have hopen : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∉ F := by
    intro x
    have hnotle := hnoconv x
    rw [le_nhds_iff] at hnotle
    push Not at hnotle
    obtain ⟨U, hxU, hUo, hUF⟩ := hnotle
    exact ⟨U, hUo, hxU, hUF⟩
  choose U hUo hxU hUnF using hopen
  have hbump : ∀ x : X, ∃ g : C(X, ℝ),
      (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧ g x = 1 ∧ ∀ y ∈ (U x)ᶜ, g y = 0 := by
    intro x
    obtain ⟨f, hfcont, hfx, hfU⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen x (U x) (hUo x) (hxU x)
    let g : C(X, ℝ) :=
      ⟨fun y ↦ 1 - (f y : ℝ), continuous_const.sub (continuous_subtype_val.comp hfcont)⟩
    refine ⟨g, fun y ↦ ?_, ?_, fun y hy ↦ ?_⟩
    · have h0 : (0 : ℝ) ≤ (f y : ℝ) := (f y).property.1
      have h1 : (f y : ℝ) ≤ 1 := (f y).property.2
      exact ⟨sub_nonneg.2 h1, sub_le_self 1 h0⟩
    · simp [g, hfx]
    · have hf1 : (f y : ℝ) = 1 := congrArg Subtype.val (hfU hy)
      simp [g, hf1]
  choose g hg01 hgx hg0 using hbump
  let V : X → Set X := fun x ↦ {y : X | 0 < g x y}
  have hVo : ∀ x, IsOpen (V x) := fun x ↦ isOpen_lt continuous_const (g x).continuous
  have hcov : (univ : Set X) ⊆ ⋃ x : X, V x := by
    intro y _
    exact mem_iUnion.2 ⟨y, by simp [V, hgx y]⟩
  obtain ⟨s, hsc, hscov⟩ := isLindelof_univ.elim_countable_subcover V hVo hcov
  have hXne : Nonempty X := nonempty_iff_univ_nonempty.2 (F.neBot'.nonempty_of_mem univ_mem)
  have hsne : s.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    obtain ⟨x₀⟩ := hXne
    have := hscov (mem_univ x₀)
    simp [hemp] at this
  obtain ⟨e, he⟩ := hsc.exists_eq_range hsne
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hterm_norm : ∀ (n : ℕ) (y : X), ‖(1 / 2 : ℝ) ^ n * g (e n) y‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n y
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ n * g (e n) y :=
      mul_nonneg (by positivity) (hg01 (e n) y).1
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_right (by positivity) (hg01 (e n) y).2
  have hterm_summable : ∀ y : X, Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * g (e n) y) :=
    fun y ↦ Summable.of_norm_bounded hgeom (fun n ↦ hterm_norm n y)
  let Gfun : X → ℝ := fun y ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * g (e n) y
  have hGcont : Continuous Gfun :=
    continuous_tsum (fun n ↦ continuous_const.mul (g (e n)).continuous) hgeom hterm_norm
  have hGpos : ∀ y : X, 0 < Gfun y := by
    intro y
    obtain ⟨x, hxs, hyV⟩ := mem_iUnion₂.1 (hscov (mem_univ y))
    rw [he] at hxs
    obtain ⟨k, rfl⟩ := hxs
    have hpos : 0 < (1 / 2 : ℝ) ^ k * g (e k) y := mul_pos (by positivity) hyV
    have hle : (1 / 2 : ℝ) ^ k * g (e k) y ≤ Gfun y :=
      (hterm_summable y).le_tsum k (fun j _ ↦ mul_nonneg (by positivity) (hg01 (e j) y).1)
    exact hpos.trans_le hle
  have hGzero : Tendsto Gfun (F : Filter X) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (2 : ℝ) * (1 / 2 : ℝ) ^ N < ε := by
      have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 ((2 : ℝ) * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
      rw [mul_zero] at hlim
      exact (hlim.eventually (gt_mem_nhds hε)).exists
    have hmem : (⋂ k : Fin N, (U (e k.val))ᶜ) ∈ (F : Filter X) :=
      Filter.iInter_mem.2 fun k ↦ Ultrafilter.compl_mem_iff_notMem.2 (hUnF (e k.val))
    filter_upwards [hmem] with y hy
    rw [Real.dist_eq, sub_zero, abs_of_pos (hGpos y)]
    have hsplit := (hterm_summable y).sum_add_tsum_nat_add N
    have hfinzero : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * g (e k) y = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hyk : y ∈ (U (e k))ᶜ := mem_iInter.1 hy ⟨k, Finset.mem_range.1 hk⟩
      simp [hg0 (e k) y hyk]
    have htail_le : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N) * g (e (n + N)) y ≤
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_)
        ((hterm_summable y).comp_injective (add_left_injective N))
        (hgeom.comp_injective (add_left_injective N))
      exact mul_le_of_le_one_right (by positivity) (hg01 (e (n + N)) y).2
    have hgeom_tail : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N) = (2 : ℝ) * (1 / 2 : ℝ) ^ N := by
      have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + N)) =
          fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ N := by
        ext n; rw [pow_add]
      rw [h1, tsum_mul_right, tsum_geometric_two, mul_comm]
    have hGeq : Gfun y = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N) * g (e (n + N)) y := by
      linarith
    linarith
  let H : C(X, ℝ) := ⟨fun y ↦ (Gfun y)⁻¹, hGcont.inv₀ fun y ↦ (hGpos y).ne'⟩
  have hHtop : Tendsto H (F : Filter X) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hGzero, Eventually.of_forall hGpos⟩
  obtain ⟨r, hr⟩ := hF H
  exact not_tendsto_atTop_of_tendsto_nhds hr hHtop

/-! ### Countably compact submetrizable spaces are metrizable -/

/-- In a metrizable space, a set is closed if every sequence in it has a cluster point in it. -/
private theorem isClosed_of_forall_seq_clusterPt [MetrizableSpace X] (s : Set X)
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ s) → ∃ z ∈ s, ClusterPt z (map u atTop)) :
    IsClosed s := by
  refine IsSeqClosed.isClosed fun u x hu hux ↦ ?_
  obtain ⟨z, hzs, hcl⟩ := h u hu
  have hzx : z = x := eq_of_nhds_neBot (hcl.mono hux)
  exact hzx ▸ hzs

/-- Every countably compact submetrizable space is metrizable: the identity map to a coarser
metrizable topology is a closed continuous bijection, hence a homeomorphism. -/
theorem metrizableSpace_of_submetrizableSpace_of_countablyCompactSpace
    {X : Type u} [τ : TopologicalSpace X]
    [hSub : @SubmetrizableSpace X τ] [hCC : @CountablyCompactSpace X τ] :
    @MetrizableSpace X τ := by
  obtain ⟨t, hle, hmet⟩ := hSub.exists_metrizable_le
  have heq : τ = t := by
    refine le_antisymm hle ?_
    rw [TopologicalSpace.le_def]
    intro U hUo
    rw [← @isClosed_compl_iff X τ] at hUo
    rw [← @isClosed_compl_iff X t]
    refine @isClosed_of_forall_seq_clusterPt X t hmet (Uᶜ) fun u hu ↦ ?_
    have hccF : @IsCountablyCompact X τ (Uᶜ) :=
      @IsCountablyCompact.of_isClosed_subset X τ _ _ hCC.isCountablyCompact_univ hUo (subset_univ _)
    have hle_p : map u atTop ≤ 𝓟 (Uᶜ) := le_principal_iff.2 (mem_map.2 (Eventually.of_forall hu))
    obtain ⟨z, hzF, hcl⟩ := hccF (f := map u atTop) hle_p
    refine ⟨z, hzF, ?_⟩
    exact Filter.NeBot.mono hcl (inf_le_inf_right (map u atTop) (nhds_mono hle))
  exact heq ▸ hmet

/-! ### Sequentially discrete sequential spaces are discrete -/

/-- Every sequential space that is sequentially discrete is discrete. -/
theorem discreteTopology_of_sequentialSpace_of_sequentiallyDiscreteSpace
    [SequentialSpace X] [hSD : SequentiallyDiscreteSpace X] : DiscreteTopology X := by
  rw [discreteTopology_iff_forall_isClosed]
  intro s
  refine IsSeqClosed.isClosed fun u x hu hux ↦ ?_
  obtain ⟨n, hn⟩ := (hSD.eventually_eq_of_tendsto u x hux).exists
  exact hn ▸ hu n

/-! ### First countable US spaces are Hausdorff -/

/-- Every first countable space with unique sequential limits is Hausdorff. -/
theorem t2Space_of_firstCountableTopology_of_uniqueSequentialLimitsSpace
    [FirstCountableTopology X] [hUS : UniqueSequentialLimitsSpace X] : T2Space X := by
  rw [t2Space_iff_nhds]
  intro x y hne
  by_contra hnb
  have hnebot : (𝓝 x ⊓ 𝓝 y).NeBot := by
    rw [neBot_iff]
    intro hbot
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.inf_eq_bot_iff.1 hbot
    exact hnb ⟨U, hU, V, hV, Set.disjoint_iff_inter_eq_empty.2 hUV⟩
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝 x ⊓ 𝓝 y)
  rw [tendsto_inf] at hu
  exact hne (hUS.eq_of_tendsto hu.1 hu.2)

/-! ### Countable spaces are hereditarily Lindelöf -/

/-- Every countable space is hereditarily Lindelöf. -/
theorem hereditarilyLindelofSpace_of_countable [Countable X] : HereditarilyLindelofSpace X :=
  ⟨fun s _ ↦ (Set.to_countable s).isLindelof⟩

/-! ### Discrete spaces of cardinality continuum are realcompact (Engelking 3.11.13) -/

/-- A discrete space of cardinality continuum is realcompact, via the closed discrete
antidiagonal of the Sorgenfrey plane (Engelking 3.11.13). -/
theorem realcompactSpace_of_discreteTopology_of_mk_eq_continuum [DiscreteTopology X]
    (hcard : #X = 𝔠) : RealcompactSpace X := by
  have : RealcompactSpace ℝₗ := realcompactSpace_of_lindelofSpace
  have : RealcompactSpace (ℝₗ × ℝₗ) := RealcompactSpace.prod
  let A : Set (ℝₗ × ℝₗ) := {p : ℝₗ × ℝₗ | p.1 + p.2 = 0}
  have hAcl : IsClosed A := SorgenfreyLine.isClosed_antidiagonal 0
  have : RealcompactSpace A := TopologyByExample.IsClosed.realcompactSpace hAcl
  have : DiscreteTopology A := by
    rw [discreteTopology_iff_forall_isClosed]
    intro s
    have hs : IsClosed ((Subtype.val : A → ℝₗ × ℝₗ) '' s) :=
      SorgenfreyLine.isClosed_of_subset_antidiagonal (c := 0) fun p hp ↦ by
        obtain ⟨q, -, rfl⟩ := hp
        exact q.property
    have hpre : (Subtype.val : A → ℝₗ × ℝₗ) ⁻¹' ((Subtype.val : A → ℝₗ × ℝₗ) '' s) = s :=
      preimage_image_eq s Subtype.val_injective
    rw [← hpre]
    exact hs.preimage continuous_subtype_val
  have hAcard : #(ULift.{u} A) = 𝔠 := by
    rw [Cardinal.mk_uLift, SorgenfreyLine.cardinal_antidiagonal 0, Cardinal.lift_continuum]
  have heq : Nonempty (X ≃ ULift.{u} A) := Cardinal.eq.1 (hcard.trans hAcard.symm)
  obtain ⟨e⟩ := heq
  let h : X ≃ₜ A :=
    { toEquiv := e.trans Equiv.ulift
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact (Homeomorph.realcompactSpace_iff h).2 inferInstance

/-! ### Sum and product transfers -/

/-- A binary disjoint sum is realcompact if and only if both summands are realcompact. -/
theorem realcompactSpace_sum_iff :
    RealcompactSpace (X ⊕ Y) ↔ RealcompactSpace X ∧ RealcompactSpace Y := by
  constructor
  · intro h
    exact ⟨RealcompactSpace.of_closedEmbedding (IsClosedEmbedding.inl (Y := Y)),
      RealcompactSpace.of_closedEmbedding (IsClosedEmbedding.inr (X := X))⟩
  · rintro ⟨hX, hY⟩
    let ι := (C(X, ℝ) ⊕ C(Y, ℝ)) ⊕ Unit
    let f : X ⊕ Y → ι → ℝ := fun p i ↦
      match p, i with
      | Sum.inl x, Sum.inl (Sum.inl fx) => fx x
      | Sum.inl _, Sum.inl (Sum.inr _) => 0
      | Sum.inl _, Sum.inr () => 0
      | Sum.inr _, Sum.inl (Sum.inl _) => 0
      | Sum.inr y, Sum.inl (Sum.inr fy) => fy y
      | Sum.inr _, Sum.inr () => 1
    have hfcont : Continuous f := by
      refine continuous_pi fun i ↦ ?_
      rcases i with (fx | fy) | ⟨⟩
      · exact continuous_sum_dom.2 ⟨fx.continuous, continuous_const⟩
      · exact continuous_sum_dom.2 ⟨continuous_const, fy.continuous⟩
      · exact continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
    have hcl_inl : IsClosedEmbedding (f ∘ Sum.inl) := by
      let pX : (ι → ℝ) → C(X, ℝ) → ℝ := fun z fx ↦ z (Sum.inl (Sum.inl fx))
      have hpX : Continuous pX := continuous_pi fun fx ↦ continuous_apply _
      have hcomp : pX ∘ (f ∘ Sum.inl) = realEvaluation (X := X) := rfl
      have hre := hX.isClosedEmbedding_realEvaluation
      have hprop := isProperMap_of_comp_of_t2 (hfcont.comp continuous_inl) hpX
        (hcomp.symm ▸ hre.isProperMap)
      exact .of_continuous_injective_isClosedMap (hfcont.comp continuous_inl)
        (Function.Injective.of_comp (f := pX) (hcomp.symm ▸ hre.injective)) hprop.isClosedMap
    have hcl_inr : IsClosedEmbedding (f ∘ Sum.inr) := by
      let pY : (ι → ℝ) → C(Y, ℝ) → ℝ := fun z fy ↦ z (Sum.inl (Sum.inr fy))
      have hpY : Continuous pY := continuous_pi fun fy ↦ continuous_apply _
      have hcomp : pY ∘ (f ∘ Sum.inr) = realEvaluation (X := Y) := rfl
      have hre := hY.isClosedEmbedding_realEvaluation
      have hprop := isProperMap_of_comp_of_t2 (hfcont.comp continuous_inr) hpY
        (hcomp.symm ▸ hre.isProperMap)
      exact .of_continuous_injective_isClosedMap (hfcont.comp continuous_inr)
        (Function.Injective.of_comp (f := pY) (hcomp.symm ▸ hre.injective)) hprop.isClosedMap
    have hfinj : Function.Injective f := by
      rintro (x₁ | y₁) (x₂ | y₂) h
      · exact congrArg Sum.inl (hcl_inl.injective h)
      · have := congrFun h (Sum.inr ())
        simp [f] at this
      · have := congrFun h (Sum.inr ())
        simp [f] at this
      · exact congrArg Sum.inr (hcl_inr.injective h)
    have hfclosed : IsClosedMap f := by
      intro s hs
      have h1 : IsClosed (Sum.inl ⁻¹' s) := hs.preimage continuous_inl
      have h2 : IsClosed (Sum.inr ⁻¹' s) := hs.preimage continuous_inr
      have himg : f '' s =
          ((f ∘ Sum.inl) '' (Sum.inl ⁻¹' s)) ∪ ((f ∘ Sum.inr) '' (Sum.inr ⁻¹' s)) := by
        ext z
        constructor
        · rintro ⟨x | y, hxy, rfl⟩
          · exact Or.inl ⟨x, hxy, rfl⟩
          · exact Or.inr ⟨y, hxy, rfl⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
          · exact ⟨Sum.inl x, hx, rfl⟩
          · exact ⟨Sum.inr y, hy, rfl⟩
      rw [himg]
      exact (hcl_inl.isClosedMap _ h1).union (hcl_inr.isClosedMap _ h2)
    exact RealcompactSpace.of_isClosedEmbedding
      (.of_continuous_injective_isClosedMap hfcont hfinj hfclosed)

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- A product of nonempty spaces is countable if and only if both factors are countable. -/
theorem countable_prod_iff [Nonempty X] [Nonempty Y] :
    Countable (X × Y) ↔ Countable X ∧ Countable Y := by
  constructor
  · intro _
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact ⟨Function.Injective.countable (Prod.mk_left_injective y₀),
      Function.Injective.countable (Prod.mk_right_injective x₀)⟩
  · rintro ⟨_, _⟩
    exact inferInstance

/-- A retract of a paracompact space is paracompact. -/
private theorem paracompactSpace_of_retract [ParacompactSpace Y] {i : X → Y} {r : Y → X}
    (hi : Continuous i) (hr : Continuous r) (hri : Function.LeftInverse r i) :
    ParacompactSpace X := by
  rw [paracompactSpace_iff_sets]
  intro U hUo hU
  let U' : Set (Set Y) := (fun u ↦ r ⁻¹' u) '' U
  have hU'o : ∀ u' ∈ U', IsOpen u' := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hUo u hu).preimage hr
  have hU'c : ⋃₀ U' = univ := by
    ext y
    simp only [mem_sUnion, mem_univ, iff_true]
    obtain ⟨u, hu, hyu⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ (r y))
    exact ⟨r ⁻¹' u, ⟨u, hu, rfl⟩, hyu⟩
  obtain ⟨V', hV'o, hV'c, hV'lf, hV'U⟩ := paracompactSpace_iff_sets.1 ‹_› U' hU'o hU'c
  let V : Set (Set X) := (fun v' ↦ i ⁻¹' v') '' V'
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v', hv', rfl⟩
    exact (hV'o v' hv').preimage hi
  · ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    obtain ⟨v', hv', hxv'⟩ := mem_sUnion.1 (hV'c.symm ▸ mem_univ (i x))
    exact ⟨i ⁻¹' v', ⟨v', hv', rfl⟩, hxv'⟩
  · rw [locallyFinite_subtype_iff]
    intro x
    obtain ⟨t, ht, htf⟩ := (locallyFinite_subtype_iff.1 hV'lf) (i x)
    refine ⟨i ⁻¹' t, hi.continuousAt.preimage_mem_nhds ht, ?_⟩
    have hsub : {v ∈ V | (v ∩ i ⁻¹' t).Nonempty} ⊆
        (fun v' ↦ i ⁻¹' v') '' {v' ∈ V' | (v' ∩ t).Nonempty} := by
      rintro _ ⟨⟨v', hv', rfl⟩, ⟨z, hzv', hzt⟩⟩
      exact ⟨v', ⟨hv', ⟨i z, hzv', hzt⟩⟩, rfl⟩
    exact (htf.image _).subset hsub
  · rintro _ ⟨v', hv', rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hv'u⟩ := hV'U v' hv'
    exact ⟨u, hu, fun x hx ↦ by simpa [hri x] using hv'u hx⟩

/-- A retract of a countably paracompact space is countably paracompact. -/
private theorem countablyParacompactSpace_of_retract [CountablyParacompactSpace Y]
    {i : X → Y} {r : Y → X} (hi : Continuous i) (hr : Continuous r)
    (hri : Function.LeftInverse r i) : CountablyParacompactSpace X := by
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  let U' : Set (Set Y) := (fun u ↦ r ⁻¹' u) '' U
  have hU'c_cnt : U'.Countable := hUc.image _
  have hU'o : ∀ u' ∈ U', IsOpen u' := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hUo u hu).preimage hr
  have hU'c : ⋃₀ U' = univ := by
    ext y
    simp only [mem_sUnion, mem_univ, iff_true]
    obtain ⟨u, hu, hyu⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ (r y))
    exact ⟨r ⁻¹' u, ⟨u, hu, rfl⟩, hyu⟩
  obtain ⟨V', hV'o, hV'c, hV'lf, hV'U⟩ :=
    CountablyParacompactSpace.locallyFinite_refinement U' hU'c_cnt hU'o hU'c
  let V : Set (Set X) := (fun v' ↦ i ⁻¹' v') '' V'
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v', hv', rfl⟩
    exact (hV'o v' hv').preimage hi
  · ext x
    simp only [mem_sUnion, mem_univ, iff_true]
    obtain ⟨v', hv', hxv'⟩ := mem_sUnion.1 (hV'c.symm ▸ mem_univ (i x))
    exact ⟨i ⁻¹' v', ⟨v', hv', rfl⟩, hxv'⟩
  · rw [locallyFinite_subtype_iff]
    intro x
    obtain ⟨t, ht, htf⟩ := (locallyFinite_subtype_iff.1 hV'lf) (i x)
    refine ⟨i ⁻¹' t, hi.continuousAt.preimage_mem_nhds ht, ?_⟩
    have hsub : {v ∈ V | (v ∩ i ⁻¹' t).Nonempty} ⊆
        (fun v' ↦ i ⁻¹' v') '' {v' ∈ V' | (v' ∩ t).Nonempty} := by
      rintro _ ⟨⟨v', hv', rfl⟩, ⟨z, hzv', hzt⟩⟩
      exact ⟨v', ⟨hv', ⟨i z, hzv', hzt⟩⟩, rfl⟩
    exact (htf.image _).subset hsub
  · rintro _ ⟨v', hv', rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hv'u⟩ := hV'U v' hv'
    exact ⟨u, hu, fun x hx ↦ by simpa [hri x] using hv'u hx⟩

/-- If `X × Y` is paracompact and `Y` is nonempty, then `X` is paracompact (Engelking 5.1.29). -/
theorem paracompactSpace_of_paracompactSpace_prod_left [Nonempty Y]
    (_ : ParacompactSpace (X × Y)) : ParacompactSpace X := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact paracompactSpace_of_retract
    (continuous_id.prodMk (continuous_const (y := y₀))) continuous_fst fun _ ↦ rfl

/-- If `X × Y` is paracompact and `X` is nonempty, then `Y` is paracompact (Engelking 5.1.29). -/
theorem paracompactSpace_of_paracompactSpace_prod_right [Nonempty X]
    (_ : ParacompactSpace (X × Y)) : ParacompactSpace Y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact paracompactSpace_of_retract
    ((continuous_const (y := x₀)).prodMk continuous_id) continuous_snd fun _ ↦ rfl

/-- If `X × Y` is countably paracompact and `Y` is nonempty, then `X` is countably paracompact
(Engelking 5.2.2). -/
theorem countablyParacompactSpace_of_countablyParacompactSpace_prod_left [Nonempty Y]
    (_ : CountablyParacompactSpace (X × Y)) : CountablyParacompactSpace X := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact countablyParacompactSpace_of_retract
    (continuous_id.prodMk (continuous_const (y := y₀))) continuous_fst fun _ ↦ rfl

/-- If `X × Y` is countably paracompact and `X` is nonempty, then `Y` is countably paracompact
(Engelking 5.2.2). -/
theorem countablyParacompactSpace_of_countablyParacompactSpace_prod_right [Nonempty X]
    (_ : CountablyParacompactSpace (X × Y)) : CountablyParacompactSpace Y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact countablyParacompactSpace_of_retract
    ((continuous_const (y := x₀)).prodMk continuous_id) continuous_snd fun _ ↦ rfl

/-- A binary disjoint sum is a Baire space if and only if both summands are Baire spaces. -/
theorem baireSpace_sum_iff : BaireSpace (X ⊕ Y) ↔ BaireSpace X ∧ BaireSpace Y := by
  constructor
  · intro _
    exact ⟨(IsOpenEmbedding.inl (Y := Y)).baireSpace, (IsOpenEmbedding.inr (X := X)).baireSpace⟩
  · rintro ⟨hX, hY⟩
    refine ⟨fun f hf hd ↦ dense_iff_inter_open.2 fun U hUo hUne ↦ ?_⟩
    rcases hUne with ⟨x | y, hxy⟩
    · have h1 : Dense (⋂ n, Sum.inl ⁻¹' f n) :=
        hX.baire_property _ (fun n ↦ (hf n).preimage continuous_inl) fun n ↦
          dense_iff_inter_open.2 fun V hVo hVne ↦ by
            obtain ⟨z, hzV, hzf⟩ := (hd n).inter_open_nonempty (Sum.inl '' V)
              ((IsOpenEmbedding.inl (Y := Y)).isOpenMap _ hVo) (hVne.image Sum.inl)
            obtain ⟨v, hv, rfl⟩ := hzV
            exact ⟨v, hv, hzf⟩
      obtain ⟨x', hx'U, hx'f⟩ := h1.inter_open_nonempty (Sum.inl ⁻¹' U)
        (hUo.preimage continuous_inl) ⟨x, hxy⟩
      exact ⟨Sum.inl x', hx'U, mem_iInter.2 fun n ↦ mem_iInter.1 hx'f n⟩
    · have h2 : Dense (⋂ n, Sum.inr ⁻¹' f n) :=
        hY.baire_property _ (fun n ↦ (hf n).preimage continuous_inr) fun n ↦
          dense_iff_inter_open.2 fun V hVo hVne ↦ by
            obtain ⟨z, hzV, hzf⟩ := (hd n).inter_open_nonempty (Sum.inr '' V)
              ((IsOpenEmbedding.inr (X := X)).isOpenMap _ hVo) (hVne.image Sum.inr)
            obtain ⟨v, hv, rfl⟩ := hzV
            exact ⟨v, hv, hzf⟩
      obtain ⟨y', hy'U, hy'f⟩ := h2.inter_open_nonempty (Sum.inr ⁻¹' U)
        (hUo.preimage continuous_inr) ⟨y, hxy⟩
      exact ⟨Sum.inr y', hy'U, mem_iInter.2 fun n ↦ mem_iInter.1 hy'f n⟩

/-- A binary disjoint sum is hereditarily Lindelöf if and only if both summands are. -/
theorem hereditarilyLindelofSpace_sum_iff :
    HereditarilyLindelofSpace (X ⊕ Y) ↔
      HereditarilyLindelofSpace X ∧ HereditarilyLindelofSpace Y := by
  constructor
  · intro h
    refine ⟨⟨fun s _ ↦ ?_⟩, ⟨fun s _ ↦ ?_⟩⟩
    · have h1 : IsLindelof (Sum.inl '' s) :=
        h.isHereditarilyLindelof_univ.isLindelof_subset (subset_univ _)
      exact (IsOpenEmbedding.inl (Y := Y)).isInducing.isLindelof_iff.2 h1
    · have h2 : IsLindelof (Sum.inr '' s) :=
        h.isHereditarilyLindelof_univ.isLindelof_subset (subset_univ _)
      exact (IsOpenEmbedding.inr (X := X)).isInducing.isLindelof_iff.2 h2
  · rintro ⟨hX, hY⟩
    refine ⟨fun s _ ↦ ?_⟩
    have hs : s = (Sum.inl '' (Sum.inl ⁻¹' s)) ∪ (Sum.inr '' (Sum.inr ⁻¹' s)) := by
      ext (x | y) <;> simp
    rw [hs]
    exact ((hX.isHereditarilyLindelof_univ.isLindelof_subset (subset_univ _)).image
      continuous_inl).union
      ((hY.isHereditarilyLindelof_univ.isLindelof_subset (subset_univ _)).image continuous_inr)

/-- A binary disjoint sum is metacompact if and only if both summands are metacompact. -/
theorem metacompactSpace_sum_iff :
    MetacompactSpace (X ⊕ Y) ↔ MetacompactSpace X ∧ MetacompactSpace Y := by
  constructor
  · intro h
    refine ⟨⟨fun U hUo hU ↦ ?_⟩, ⟨fun U hUo hU ↦ ?_⟩⟩
    · let U' : Set (Set (X ⊕ Y)) := (fun u ↦ Sum.inl '' u) '' U ∪ {range Sum.inr}
      have hU'o : ∀ u ∈ U', IsOpen u := by
        rintro _ (⟨u, hu, rfl⟩ | rfl)
        · exact (IsOpenEmbedding.inl (Y := Y)).isOpenMap _ (hUo u hu)
        · exact isOpen_range_inr
      have hU'c : ⋃₀ U' = univ := by
        ext (x | y)
        · simp only [mem_sUnion, mem_univ, iff_true]
          obtain ⟨u, hu, hxu⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ x)
          exact ⟨Sum.inl '' u, Or.inl ⟨u, hu, rfl⟩, ⟨x, hxu, rfl⟩⟩
        · simp only [mem_sUnion, mem_univ, iff_true]
          exact ⟨range Sum.inr, Or.inr rfl, ⟨y, rfl⟩⟩
      obtain ⟨V', hV'o, hV'c, hV'f, hV'U⟩ := h.pointFinite_refinement U' hU'o hU'c
      let V : Set (Set X) := {v | ∃ w ∈ V', v = Sum.inl ⁻¹' w ∧ v.Nonempty}
      refine ⟨V, ?_, ?_, ?_, ?_⟩
      · rintro v ⟨w, hw, rfl, -⟩
        exact (hV'o w hw).preimage continuous_inl
      · ext x
        simp only [mem_sUnion, mem_univ, iff_true]
        obtain ⟨w, hw, hxw⟩ := mem_sUnion.1 (hV'c.symm ▸ mem_univ (Sum.inl x))
        exact ⟨Sum.inl ⁻¹' w, ⟨w, hw, rfl, ⟨x, hxw⟩⟩, hxw⟩
      · intro x
        let f : {v : V | x ∈ (v : Set X)} → {w : V' | Sum.inl x ∈ (w : Set (X ⊕ Y))} :=
          fun v ↦
            ⟨⟨v.val.property.choose, v.val.property.choose_spec.1⟩, by
              change Sum.inl x ∈ v.val.property.choose
              have hx : x ∈ (v.val : Set X) := v.property
              rw [v.val.property.choose_spec.2.1] at hx
              exact hx⟩
        have hfinj : Function.Injective f := by
          intro a b hab
          have hchoose : a.val.property.choose = b.val.property.choose :=
            congrArg (fun z : {w : V' | Sum.inl x ∈ (w : Set (X ⊕ Y))} ↦ z.val.val) hab
          apply Subtype.ext
          apply Subtype.ext
          rw [a.val.property.choose_spec.2.1, b.val.property.choose_spec.2.1, hchoose]
        have : Finite {w : V' | Sum.inl x ∈ (w : Set (X ⊕ Y))} := (hV'f (Sum.inl x)).to_subtype
        exact Set.finite_coe_iff.1 (Finite.of_injective f hfinj)
      · rintro v ⟨w, hw, rfl, ⟨x, hxw⟩⟩
        obtain ⟨u', hu', hwu'⟩ := hV'U w hw
        rcases hu' with ⟨u, hu, rfl⟩ | rfl
        · refine ⟨u, hu, fun y hy ↦ ?_⟩
          obtain ⟨z, hz, hzy⟩ := hwu' hy
          exact Sum.inl_injective hzy ▸ hz
        · obtain ⟨y, hy⟩ := hwu' hxw
          exact absurd hy (by simp)
    · let U' : Set (Set (X ⊕ Y)) := (fun u ↦ Sum.inr '' u) '' U ∪ {range Sum.inl}
      have hU'o : ∀ u ∈ U', IsOpen u := by
        rintro _ (⟨u, hu, rfl⟩ | rfl)
        · exact (IsOpenEmbedding.inr (X := X)).isOpenMap _ (hUo u hu)
        · exact isOpen_range_inl
      have hU'c : ⋃₀ U' = univ := by
        ext (x | y)
        · simp only [mem_sUnion, mem_univ, iff_true]
          exact ⟨range Sum.inl, Or.inr rfl, ⟨x, rfl⟩⟩
        · simp only [mem_sUnion, mem_univ, iff_true]
          obtain ⟨u, hu, hyu⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ y)
          exact ⟨Sum.inr '' u, Or.inl ⟨u, hu, rfl⟩, ⟨y, hyu, rfl⟩⟩
      obtain ⟨V', hV'o, hV'c, hV'f, hV'U⟩ := h.pointFinite_refinement U' hU'o hU'c
      let V : Set (Set Y) := {v | ∃ w ∈ V', v = Sum.inr ⁻¹' w ∧ v.Nonempty}
      refine ⟨V, ?_, ?_, ?_, ?_⟩
      · rintro v ⟨w, hw, rfl, -⟩
        exact (hV'o w hw).preimage continuous_inr
      · ext y
        simp only [mem_sUnion, mem_univ, iff_true]
        obtain ⟨w, hw, hyw⟩ := mem_sUnion.1 (hV'c.symm ▸ mem_univ (Sum.inr y))
        exact ⟨Sum.inr ⁻¹' w, ⟨w, hw, rfl, ⟨y, hyw⟩⟩, hyw⟩
      · intro y
        let f : {v : V | y ∈ (v : Set Y)} → {w : V' | Sum.inr y ∈ (w : Set (X ⊕ Y))} :=
          fun v ↦
            ⟨⟨v.val.property.choose, v.val.property.choose_spec.1⟩, by
              change Sum.inr y ∈ v.val.property.choose
              have hy : y ∈ (v.val : Set Y) := v.property
              rw [v.val.property.choose_spec.2.1] at hy
              exact hy⟩
        have hfinj : Function.Injective f := by
          intro a b hab
          have hchoose : a.val.property.choose = b.val.property.choose :=
            congrArg (fun z : {w : V' | Sum.inr y ∈ (w : Set (X ⊕ Y))} ↦ z.val.val) hab
          apply Subtype.ext
          apply Subtype.ext
          rw [a.val.property.choose_spec.2.1, b.val.property.choose_spec.2.1, hchoose]
        have : Finite {w : V' | Sum.inr y ∈ (w : Set (X ⊕ Y))} := (hV'f (Sum.inr y)).to_subtype
        exact Set.finite_coe_iff.1 (Finite.of_injective f hfinj)
      · rintro v ⟨w, hw, rfl, ⟨y, hyw⟩⟩
        obtain ⟨u', hu', hwu'⟩ := hV'U w hw
        rcases hu' with ⟨u, hu, rfl⟩ | rfl
        · refine ⟨u, hu, fun z hz ↦ ?_⟩
          obtain ⟨w', hw', hwz⟩ := hwu' hz
          exact Sum.inr_injective hwz ▸ hw'
        · obtain ⟨x, hx⟩ := hwu' hyw
          exact absurd hx (by simp)
  · rintro ⟨hX, hY⟩
    refine ⟨fun U hUo hU ↦ ?_⟩
    obtain ⟨VX, hVXo, hVXc, hVXf, hVXU⟩ := hX.pointFinite_refinement
      ((fun u ↦ Sum.inl ⁻¹' u) '' U)
      (by rintro _ ⟨u, hu, rfl⟩; exact (hUo u hu).preimage continuous_inl)
      (by
        ext x
        simp only [mem_sUnion, mem_univ, iff_true]
        obtain ⟨u, hu, hxu⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ (Sum.inl x))
        exact ⟨Sum.inl ⁻¹' u, ⟨u, hu, rfl⟩, hxu⟩)
    obtain ⟨VY, hVYo, hVYc, hVYf, hVYU⟩ := hY.pointFinite_refinement
      ((fun u ↦ Sum.inr ⁻¹' u) '' U)
      (by rintro _ ⟨u, hu, rfl⟩; exact (hUo u hu).preimage continuous_inr)
      (by
        ext y
        simp only [mem_sUnion, mem_univ, iff_true]
        obtain ⟨u, hu, hyu⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ (Sum.inr y))
        exact ⟨Sum.inr ⁻¹' u, ⟨u, hu, rfl⟩, hyu⟩)
    let V : Set (Set (X ⊕ Y)) := ((fun v ↦ Sum.inl '' v) '' VX) ∪ ((fun v ↦ Sum.inr '' v) '' VY)
    refine ⟨V, ?_, ?_, ?_, ?_⟩
    · rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact (IsOpenEmbedding.inl (Y := Y)).isOpenMap _ (hVXo v hv)
      · exact (IsOpenEmbedding.inr (X := X)).isOpenMap _ (hVYo v hv)
    · ext (x | y)
      · simp only [mem_sUnion, mem_univ, iff_true]
        obtain ⟨v, hv, hxv⟩ := mem_sUnion.1 (hVXc.symm ▸ mem_univ x)
        exact ⟨Sum.inl '' v, Or.inl ⟨v, hv, rfl⟩, ⟨x, hxv, rfl⟩⟩
      · simp only [mem_sUnion, mem_univ, iff_true]
        obtain ⟨v, hv, hyv⟩ := mem_sUnion.1 (hVYc.symm ▸ mem_univ y)
        exact ⟨Sum.inr '' v, Or.inr ⟨v, hv, rfl⟩, ⟨y, hyv, rfl⟩⟩
    · rintro (x | y)
      · refine (hVXf x).of_surjective
          (f := fun v : {v : VX | x ∈ (v : Set X)} ↦
            ⟨⟨Sum.inl '' (v.val : Set X), Or.inl ⟨v.val, v.val.property, rfl⟩⟩,
              ⟨x, v.property, rfl⟩⟩) ?_
        rintro ⟨⟨w, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)⟩, hw⟩
        · obtain ⟨x', hx', hxx'⟩ := hw
          exact ⟨⟨⟨v, hv⟩, Sum.inl_injective hxx' ▸ hx'⟩, rfl⟩
        · obtain ⟨y, -, hy⟩ := hw
          exact absurd hy (by simp)
      · refine (hVYf y).of_surjective
          (f := fun v : {v : VY | y ∈ (v : Set Y)} ↦
            ⟨⟨Sum.inr '' (v.val : Set Y), Or.inr ⟨v.val, v.val.property, rfl⟩⟩,
              ⟨y, v.property, rfl⟩⟩) ?_
        rintro ⟨⟨w, (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)⟩, hw⟩
        · obtain ⟨x, -, hx⟩ := hw
          exact absurd hx (by simp)
        · obtain ⟨y', hy', hyy'⟩ := hw
          exact ⟨⟨⟨v, hv⟩, Sum.inr_injective hyy' ▸ hy'⟩, rfl⟩
    · rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVXU v hv
        exact ⟨u, hu, image_subset_iff.2 hvu⟩
      · obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVYU v hv
        exact ⟨u, hu, image_subset_iff.2 hvu⟩

/-! ### P-spaces, anticompact spaces, and KC spaces -/

/-- Every `T₁` P-space is anticompact: any infinite compact subset contains a countably infinite
subset, which is closed and discrete in a `T₁` P-space. -/
theorem anticompactSpace_of_pSpace_of_t1Space [PSpace X] [T1Space X] : AnticompactSpace X := by
  refine ⟨fun K hK ↦ ?_⟩
  by_contra hinf
  have : Infinite K := Set.infinite_coe_iff.2 hinf
  let f : ℕ ↪ K := Infinite.natEmbedding K
  have hf : Function.Injective f := f.injective
  let A : Set X := range (Subtype.val ∘ f)
  have hAsub : A ⊆ K := by
    rintro _ ⟨n, rfl⟩
    exact (f n).property
  have hclosed : ∀ s : Set X, s.Countable → IsClosed s := by
    intro s hs
    rw [← isOpen_compl_iff]
    have heq : sᶜ = ⋂ x : s, ({(x : X)} : Set X)ᶜ := by
      ext y
      simp only [mem_compl_iff, mem_iInter, mem_singleton_iff, Subtype.forall]
      constructor
      · intro hy x hx heq; exact hy (heq ▸ hx)
      · intro h hy; exact h y hy rfl
    rw [heq]
    have : Countable s := hs.to_subtype
    exact PSpace.isOpen_iInter _ fun x ↦ isClosed_singleton.isOpen_compl
  have hAclosed : IsClosed A := hclosed A (countable_range _)
  have hAcomp : IsCompact A := hK.of_isClosed_subset hAclosed hAsub
  have hAopen : ∀ n : ℕ, IsOpen (A \ {(f n : X)})ᶜ := fun n ↦
    (hclosed (A \ {(f n : X)}) ((countable_range _).mono sdiff_subset)).isOpen_compl
  have hAcov : A ⊆ ⋃ n : ℕ, (A \ {(f n : X)})ᶜ := by
    rintro _ ⟨n, rfl⟩
    exact mem_iUnion.2 ⟨n, fun h ↦ h.2 rfl⟩
  obtain ⟨t, ht⟩ := hAcomp.elim_finite_subcover (fun n ↦ (A \ {(f n : X)})ᶜ) hAopen hAcov
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset t
  have hmem := ht (mem_range_self m)
  rw [mem_iUnion₂] at hmem
  obtain ⟨k, hkt, hmk⟩ := hmem
  apply hmk
  refine ⟨mem_range_self m, ?_⟩
  intro heq
  have hmk_eq : m = k := hf (Subtype.ext heq)
  exact hm (hmk_eq ▸ hkt)

/-- Every `T₁` anticompact space is a KC space: compact sets are finite and hence closed. -/
theorem kcSpace_of_anticompactSpace_of_t1Space [AnticompactSpace X] [T1Space X] : KCSpace X :=
  ⟨fun s hs ↦ (AnticompactSpace.finite_of_isCompact s hs).isClosed⟩

/-- Every weakly locally compact `T₁` anticompact space is discrete: each point has a finite
compact neighbourhood, and removing the finitely many other points leaves an open singleton. -/
theorem discreteTopology_of_anticompactSpace_of_t1Space_of_weaklyLocallyCompactSpace
    [AnticompactSpace X] [T1Space X] [WeaklyLocallyCompactSpace X] : DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
  have hfin : (K \ {x}).Finite := (AnticompactSpace.finite_of_isCompact K hKc).subset sdiff_subset
  have hopen : IsOpen (K \ {x})ᶜ := hfin.isClosed.isOpen_compl
  have hmem : ({x} : Set X) ∈ 𝓝 x := by
    filter_upwards [hKx, hopen.mem_nhds (by simp)] with y hyK hyc
    by_contra hyx
    exact hyc ⟨hyK, hyx⟩
  exact (isOpen_singleton_iff_nhds_eq_pure x).2
    (le_antisymm (le_pure_iff.2 hmem) (pure_le_nhds x))

/-! ### Countable functionally Hausdorff spaces are submetrizable -/

/-- Every countable functionally Hausdorff space is submetrizable: the countably many continuous
real functions separating distinct pairs of points embed it continuously and injectively into a
countable power of `ℝ`, which is metrizable. -/
theorem submetrizableSpace_of_countable_of_functionallyHausdorffSpace
    [Countable X] [FunctionallyHausdorffSpace X] : SubmetrizableSpace X := by
  classical
  let P := {p : X × X // p.1 ≠ p.2}
  have : Countable P := Subtype.countable
  choose sep hsep using fun p : P ↦
    (functionallyHausdorffSpace_iff_real (X := X)).1 inferInstance p.val.1 p.val.2 p.property
  let e : X → (P → ℝ) := fun x p ↦ sep p x
  have hecont : Continuous e := continuous_pi fun p ↦ (sep p).continuous
  have heinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    exact hsep ⟨(x, y), hne⟩ (congrFun hxy ⟨(x, y), hne⟩)
  refine ⟨⟨TopologicalSpace.induced e inferInstance, hecont.le_induced, ?_⟩⟩
  let _ : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  exact Topology.IsEmbedding.metrizableSpace (f := e) ⟨⟨rfl⟩, heinj⟩

/-! ### Ulam's non-measurability step, Shirota's theorem, and submetrizable realcompactness -/

/-- If `X` is realcompact, every real-convergent ultrafilter on `X` converges to a point of `X`. -/
private theorem tendsto_of_realConvergent_of_realcompactSpace [RealcompactSpace X]
    {F : Ultrafilter X} (hF : RealConvergent (F : Filter X)) :
    ∃ x : X, (F : Filter X) ≤ 𝓝 x := by
  choose z hz using hF
  have hte : Tendsto (realEvaluation (X := X)) (F : Filter X) (𝓝 z) :=
    tendsto_pi_nhds.2 hz
  have hmem : z ∈ closure (range (realEvaluation (X := X))) :=
    mem_closure_of_tendsto hte (Eventually.of_forall fun x ↦ mem_range_self x)
  rw [RealcompactSpace.isClosedEmbedding_realEvaluation.isClosed_range.closure_eq] at hmem
  obtain ⟨x, hx⟩ := hmem
  refine ⟨x, ?_⟩
  have hle : Tendsto (realEvaluation (X := X)) (F : Filter X) (𝓝 (realEvaluation x)) :=
    hx.symm ▸ hte
  exact (RealcompactSpace.isClosedEmbedding_realEvaluation.isInducing.tendsto_nhds_iff
    (f := id)).2 hle

/-- Ulam's non-measurability step: if the discrete space `S` is realcompact, then the discrete
space `S → Bool` is also realcompact. -/
private theorem realcompactSpace_discrete_bool_fun {S : Type u} [TopologicalSpace S]
    [DiscreteTopology S] [RealcompactSpace S] [TopologicalSpace (S → Bool)]
    [DiscreteTopology (S → Bool)] : RealcompactSpace (S → Bool) := by
  classical
  rcases isEmpty_or_nonempty S with hS | hSne
  · have : Subsingleton (S → Bool) := inferInstance
    have : CompactSpace (S → Bool) := Finite.compactSpace
    exact inferInstance
  · obtain ⟨s₀⟩ := hSne
    refine RealcompactSpace.of_real_ultrafilters fun F hF ↦ ?_
    let f : S → Bool := fun s ↦ decide ({x : S → Bool | x s = true} ∈ F)
    have hnot : ∀ s : S, {x : S → Bool | x s ≠ f s} ∉ F := by
      intro s
      by_cases hs : {x : S → Bool | x s = true} ∈ F
      · have hfs : f s = true := by simp [f, hs]
        intro hmem
        have : ({x : S → Bool | x s = true} ∩ {x : S → Bool | x s ≠ f s}) ∈ F :=
          Filter.inter_mem hs hmem
        obtain ⟨x, hx1, hx2⟩ := F.neBot'.nonempty_of_mem this
        exact hx2 (hx1.trans hfs.symm)
      · have hfs : f s = false := by simp [f, hs]
        intro hmem
        apply hs
        exact Filter.mem_of_superset hmem fun x hx ↦ by
          cases hxs : x s
          · exact absurd (hxs.trans hfs.symm) hx
          · exact hxs
    by_contra hnoconv
    push Not at hnoconv
    have hfnot : ({f} : Set (S → Bool)) ∉ F := by
      intro hmem
      exact hnoconv f (by rw [nhds_discrete]; exact le_pure_iff.2 hmem)
    have hfc : ({f} : Set (S → Bool))ᶜ ∈ F := Ultrafilter.compl_mem_iff_notMem.2 hfnot
    let g : (S → Bool) → S := fun x ↦
      if h : x ≠ f then (Function.ne_iff.1 h).choose else s₀
    have hGrc : RealConvergent ((F.map g : Ultrafilter S) : Filter S) := by
      intro φ
      exact hF ⟨φ ∘ g, φ.continuous.comp continuous_of_discreteTopology⟩
    obtain ⟨s, hs⟩ := tendsto_of_realConvergent_of_realcompactSpace hGrc
    have hs_mem : ({s} : Set S) ∈ F.map g := hs (by rw [nhds_discrete]; exact mem_pure.2 rfl)
    have hpre : g ⁻¹' {s} ∈ F := hs_mem
    have hinter : ({f}ᶜ ∩ g ⁻¹' {s}) ∈ F := Filter.inter_mem hfc hpre
    apply hnot s
    refine Filter.mem_of_superset hinter fun x hx ↦ ?_
    have hne : x ≠ f := hx.1
    have hgx : g x = s := hx.2
    have hspec : x (Function.ne_iff.1 hne).choose ≠ f (Function.ne_iff.1 hne).choose :=
      (Function.ne_iff.1 hne).choose_spec
    have hgs : (Function.ne_iff.1 hne).choose = s := by
      simpa [g, hne] using hgx
    rwa [hgs] at hspec

/-- Every discrete space of cardinality at most `2 ^ 𝔠` is realcompact (Ulam's theorem). -/
private theorem realcompactSpace_discrete_of_mk_le_two_pow_continuum [DiscreteTopology X]
    (hcard : Cardinal.mk X ≤ 2 ^ Cardinal.continuum) : RealcompactSpace X := by
  let _ : TopologicalSpace (ULift.{u} ℕ) := ⊥
  have : DiscreteTopology (ULift.{u} ℕ) := ⟨rfl⟩
  have : Countable (ULift.{u} ℕ) := Equiv.ulift.countable_iff.2 inferInstance
  have : LindelofSpace (ULift.{u} ℕ) := inferInstance
  have : RealcompactSpace (ULift.{u} ℕ) := realcompactSpace_of_lindelofSpace
  let _ : TopologicalSpace (ULift.{u} ℕ → Bool) := ⊥
  have : DiscreteTopology (ULift.{u} ℕ → Bool) := ⟨rfl⟩
  have : RealcompactSpace (ULift.{u} ℕ → Bool) := realcompactSpace_discrete_bool_fun
  let _ : TopologicalSpace ((ULift.{u} ℕ → Bool) → Bool) := ⊥
  have : DiscreteTopology ((ULift.{u} ℕ → Bool) → Bool) := ⟨rfl⟩
  have : RealcompactSpace ((ULift.{u} ℕ → Bool) → Bool) := realcompactSpace_discrete_bool_fun
  have hmk : Cardinal.mk ((ULift.{u} ℕ → Bool) → Bool) = 2 ^ Cardinal.continuum.{u} := by
    simp [Cardinal.two_power_aleph0]
  rw [← hmk] at hcard
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hcard
  have hcl : IsClosedEmbedding e :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology e.injective
      fun s _ ↦ isClosed_discrete _
  exact RealcompactSpace.of_closedEmbedding hcl

/-- Stone's σ-discrete open refinement of an open cover of a metric space, equipped with
continuous bump functions `g n i` supported on `V n i` and locally finite weighted sums. -/
private theorem exists_sigma_discrete_metric_refinement {M : Type u} [MetricSpace M]
    (U : M → Set M) (hUo : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) :
    ∃ (V : ℕ → M → Set M) (g : ℕ → M → M → ℝ) (sumWeight : ℕ → (M → ℝ) → M → ℝ),
      (∀ n i, V n i ⊆ U i) ∧
      (∀ n i j, i ≠ j → Disjoint (V n i) (V n j)) ∧
      (∀ n i z, 0 ≤ g n i z) ∧
      (∀ n i z, g n i z ≤ 1) ∧
      (∀ n i z, 0 < g n i z ↔ z ∈ V n i) ∧
      (∀ n (w : M → ℝ) i z, z ∈ V n i → sumWeight n w z = w i * g n i z) ∧
      (∀ n (w : M → ℝ) z, (¬∃ i, z ∈ V n i) → sumWeight n w z = 0) ∧
      (∀ n (w : M → ℝ), Continuous (sumWeight n w)) ∧
      (∀ z, ∃ n i, z ∈ V n i) := by
  classical
  let r : M → M → Prop := WellOrderingRel
  have hwf : WellFounded r := (inferInstance : IsWellOrder M WellOrderingRel).wf
  let C : ℕ → M → Set M := fun n i ↦
    {x : M | Metric.ball x ((1 / 2 : ℝ) ^ n) ⊆ U i} \ ⋃ (j : M) (_ : r j i), U j
  let V : ℕ → M → Set M := fun n i ↦
    ⋃ x ∈ C n i, Metric.ball x ((1 / 2 : ℝ) ^ (n + 2))
  have hVsub : ∀ n i, V n i ⊆ U i := by
    intro n i z hz
    obtain ⟨x, hxC, hzx⟩ := mem_iUnion₂.1 hz
    apply hxC.1
    exact Metric.ball_subset_ball
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)) hzx
  have hCsep : ∀ n i j, i ≠ j → ∀ x ∈ C n i, ∀ y ∈ C n j, (1 / 2 : ℝ) ^ n ≤ dist x y := by
    intro n i j hij x hx y hy
    rcases trichotomous_of r i j with hlt | rfl | hgt
    · by_contra hdist
      push Not at hdist
      have hyUi : y ∈ U i := hx.1 (by simpa [Metric.mem_ball, dist_comm] using hdist)
      exact hy.2 (mem_iUnion₂.2 ⟨i, hlt, hyUi⟩)
    · exact absurd rfl hij
    · by_contra hdist
      push Not at hdist
      have hxUj : x ∈ U j := hy.1 (by simpa [Metric.mem_ball] using hdist)
      exact hx.2 (mem_iUnion₂.2 ⟨j, hgt, hxUj⟩)
  have hVsep : ∀ n i j, i ≠ j → ∀ a ∈ V n i, ∀ b ∈ V n j, (1 / 2 : ℝ) ^ (n + 1) < dist a b := by
    intro n i j hij a ha b hb
    obtain ⟨x, hxC, hax⟩ := mem_iUnion₂.1 ha
    obtain ⟨y, hyC, hby⟩ := mem_iUnion₂.1 hb
    have hxy := hCsep n i j hij x hxC y hyC
    have htri1 : dist x y ≤ dist x b + dist b y := dist_triangle x b y
    have htri2 : dist x b ≤ dist x a + dist a b := dist_triangle x a b
    rw [Metric.mem_ball] at hax hby
    rw [dist_comm] at hax
    have hpow : (1 / 2 : ℝ) ^ n =
        (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 2) := by ring
    linarith
  have hball_uniq : ∀ n z₀ i j,
      (Metric.ball z₀ ((1 / 2 : ℝ) ^ (n + 2)) ∩ V n i).Nonempty →
      (Metric.ball z₀ ((1 / 2 : ℝ) ^ (n + 2)) ∩ V n j).Nonempty → i = j := by
    rintro n z₀ i j ⟨a, haB, haV⟩ ⟨b, hbB, hbV⟩
    by_contra hij
    have hgt := hVsep n i j hij a haV b hbV
    rw [Metric.mem_ball] at haB hbB
    have hle : dist a b < (1 / 2 : ℝ) ^ (n + 1) := by
      have htri : dist a b ≤ dist a z₀ + dist z₀ b := dist_triangle a z₀ b
      rw [dist_comm z₀ b] at htri
      have hpow : (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) := by ring
      linarith
    linarith
  have hVdisj : ∀ n i j, i ≠ j → Disjoint (V n i) (V n j) := by
    intro n i j hij
    rw [Set.disjoint_left]
    intro a ha hb
    have hgt := hVsep n i j hij a ha a hb
    rw [dist_self] at hgt
    exact absurd hgt (not_lt.2 (by positivity))
  let g : ℕ → M → M → ℝ := fun n i z ↦
    if (C n i).Nonempty then max 0 ((1 / 2 : ℝ) ^ (n + 2) - Metric.infDist z (C n i)) else 0
  have hg_cont : ∀ n i, Continuous (g n i) := by
    intro n i
    dsimp only [g]
    split_ifs
    · exact continuous_const.max (continuous_const.sub (Metric.continuous_infDist_pt (C n i)))
    · exact continuous_const
  have hg_nonneg : ∀ n i z, 0 ≤ g n i z := by
    intro n i z
    dsimp only [g]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hg_le_one : ∀ n i z, g n i z ≤ 1 := by
    intro n i z
    dsimp only [g]
    split_ifs
    · refine max_le (by norm_num) ?_
      have h1 : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have h2 : 0 ≤ Metric.infDist z (C n i) := Metric.infDist_nonneg
      linarith
    · norm_num
  have hg_pos_iff : ∀ n i z, 0 < g n i z ↔ z ∈ V n i := by
    intro n i z
    dsimp only [g]
    split_ifs with hne
    · rw [lt_max_iff, lt_self_iff_false, false_or, sub_pos, Metric.infDist_lt_iff hne]
      constructor
      · rintro ⟨x, hxC, hzx⟩; exact mem_iUnion₂.2 ⟨x, hxC, hzx⟩
      · intro hz; obtain ⟨x, hxC, hzx⟩ := mem_iUnion₂.1 hz; exact ⟨x, hxC, hzx⟩
    · constructor
      · intro h; exact absurd h (lt_irrefl 0)
      · intro hz; obtain ⟨x, hxC, -⟩ := mem_iUnion₂.1 hz; exact absurd ⟨x, hxC⟩ hne
  have hg_eq_zero_of_notMem : ∀ n i z, z ∉ V n i → g n i z = 0 := fun n i z hz ↦
    le_antisymm (not_lt.1 fun h ↦ hz ((hg_pos_iff n i z).1 h)) (hg_nonneg n i z)
  let sumWeight : ℕ → (M → ℝ) → M → ℝ := fun n w z ↦
    if h : ∃ i, z ∈ V n i then w h.choose * g n h.choose z else 0
  have hsumWeight_eq : ∀ n (w : M → ℝ) i z, z ∈ V n i → sumWeight n w z = w i * g n i z := by
    intro n w i z hz
    have hex : ∃ j, z ∈ V n j := ⟨i, hz⟩
    dsimp only [sumWeight]
    rw [dite_eq_left hex]
    have heq : hex.choose = i := by
      by_contra hne
      exact (Set.disjoint_left.1 (hVdisj n hex.choose i hne)) hex.choose_spec hz
    rw [heq]
  have hsumWeight_zero : ∀ n (w : M → ℝ) z, (¬∃ i, z ∈ V n i) → sumWeight n w z = 0 :=
    fun _ _ _ h ↦ dite_eq_right h
  have hsumWeight_cont : ∀ n (w : M → ℝ), Continuous (sumWeight n w) := by
    intro n w
    rw [continuous_iff_continuousAt]
    intro z₀
    by_cases hex : ∃ i, (Metric.ball z₀ ((1 / 2 : ℝ) ^ (n + 2)) ∩ V n i).Nonempty
    · obtain ⟨i, hi⟩ := hex
      have hEq : sumWeight n w =ᶠ[𝓝 z₀] fun z ↦ w i * g n i z := by
        filter_upwards [Metric.ball_mem_nhds z₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2))]
          with z hzB
        by_cases hzV : z ∈ V n i
        · exact hsumWeight_eq n w i z hzV
        · have hnone : ¬∃ j, z ∈ V n j := by
            rintro ⟨j, hzj⟩
            exact hzV ((hball_uniq n z₀ j i ⟨z, hzB, hzj⟩ hi) ▸ hzj)
          rw [hsumWeight_zero n w z hnone, hg_eq_zero_of_notMem n i z hzV, mul_zero]
      exact (continuousAt_congr hEq).2 ((continuous_const.mul (hg_cont n i)).continuousAt)
    · have hEq : sumWeight n w =ᶠ[𝓝 z₀] fun _ ↦ 0 := by
        filter_upwards [Metric.ball_mem_nhds z₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2))]
          with z hzB
        exact hsumWeight_zero n w z fun ⟨j, hzj⟩ ↦ hex ⟨j, z, hzB, hzj⟩
      exact (continuousAt_congr hEq).2 continuous_const.continuousAt
  refine ⟨V, g, sumWeight, hVsub, hVdisj, hg_nonneg, hg_le_one, hg_pos_iff, hsumWeight_eq,
    hsumWeight_zero, hsumWeight_cont, fun z ↦ ?_⟩
  have hex : ∃ i, z ∈ U i := ⟨z, hxU z⟩
  let i := hwf.min {i | z ∈ U i} hex
  have hzi : z ∈ U i := hwf.min_mem {i | z ∈ U i} hex
  have hmin : ∀ j, r j i → z ∉ U j := fun j hji hj ↦ hwf.not_lt_min {i | z ∈ U i} hj hji
  obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.1 (hUo i) z hzi
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hεpos (by norm_num : (1 / 2 : ℝ) < 1)
  have hzC : z ∈ C n i := by
    refine ⟨(Metric.ball_subset_ball hn.le).trans hεball, fun hmem ↦ ?_⟩
    obtain ⟨j, hji, hzj⟩ := mem_iUnion₂.1 hmem
    exact hmin j hji hzj
  exact ⟨n, i, mem_iUnion₂.2 ⟨z, hzC, Metric.mem_ball_self (by positivity)⟩⟩

/-- Every metric space of cardinality at most `2 ^ 𝔠` is realcompact (Shirota's theorem). -/
private theorem realcompactSpace_of_metricSpace_of_mk_le_two_pow_continuum
    {M : Type u} [MetricSpace M] (hcard : Cardinal.mk M ≤ 2 ^ Cardinal.continuum) :
    RealcompactSpace M := by
  classical
  refine RealcompactSpace.of_real_ultrafilters fun F hF ↦ ?_
  by_contra hnoconv
  push Not at hnoconv
  have hopen : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ∉ F := by
    intro x
    have hnotle := hnoconv x
    rw [le_nhds_iff] at hnotle
    push Not at hnotle
    obtain ⟨U, hxU, hUo, hUF⟩ := hnotle
    exact ⟨U, hUo, hxU, hUF⟩
  choose U hUo hxU hUnF using hopen
  obtain ⟨V, g, sumWeight, hVsub, hVdisj, hg_nonneg, hg_le_one, hg_pos_iff,
    hsumWeight_eq, hsumWeight_zero, hsumWeight_cont, hVcov⟩ :=
    exists_sigma_discrete_metric_refinement U hUo hxU
  let f : ℕ → M → ℝ := fun n ↦ sumWeight n (fun _ ↦ 1)
  have hf_cont : ∀ n, Continuous (f n) := fun n ↦ hsumWeight_cont n (fun _ ↦ 1)
  have hf_nonneg : ∀ n z, 0 ≤ f n z := by
    intro n z
    by_cases h : ∃ i, z ∈ V n i
    · obtain ⟨i, hi⟩ := h
      rw [show f n z = 1 * g n i z from hsumWeight_eq n (fun _ ↦ 1) i z hi, one_mul]
      exact hg_nonneg n i z
    · rw [show f n z = 0 from hsumWeight_zero n (fun _ ↦ 1) z h]
  have hf_le_one : ∀ n z, f n z ≤ 1 := by
    intro n z
    by_cases h : ∃ i, z ∈ V n i
    · obtain ⟨i, hi⟩ := h
      rw [show f n z = 1 * g n i z from hsumWeight_eq n (fun _ ↦ 1) i z hi, one_mul]
      exact hg_le_one n i z
    · rw [show f n z = 0 from hsumWeight_zero n (fun _ ↦ 1) z h]; norm_num
  have hcover_pos : ∀ z : M, ∃ n, 0 < f n z := by
    intro z
    obtain ⟨n, i, hzV⟩ := hVcov z
    refine ⟨n, ?_⟩
    rw [show f n z = 1 * g n i z from hsumWeight_eq n (fun _ ↦ 1) i z hzV, one_mul]
    exact (hg_pos_iff n i z).2 hzV
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hterm_norm : ∀ (n : ℕ) (z : M), ‖(1 / 2 : ℝ) ^ n * f n z‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n z
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nonneg n z))]
    exact mul_le_of_le_one_right (by positivity) (hf_le_one n z)
  have hterm_summable : ∀ z : M, Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * f n z) :=
    fun z ↦ Summable.of_norm_bounded hgeom (fun n ↦ hterm_norm n z)
  let Gfun : M → ℝ := fun z ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * f n z
  have hGcont : Continuous Gfun :=
    continuous_tsum (fun n ↦ continuous_const.mul (hf_cont n)) hgeom hterm_norm
  have hGpos : ∀ z : M, 0 < Gfun z := by
    intro z
    obtain ⟨k, hk⟩ := hcover_pos z
    exact (mul_pos (by positivity) hk).trans_le
      ((hterm_summable z).le_tsum k fun j _ ↦ mul_nonneg (by positivity) (hf_nonneg j z))
  obtain ⟨L, hGL⟩ := hF ⟨Gfun, hGcont⟩
  have hLpos : 0 < L := by
    have hLnn : 0 ≤ L := ge_of_tendsto hGL (Eventually.of_forall fun z ↦ (hGpos z).le)
    rcases hLnn.eq_or_lt with rfl | hpos
    · obtain ⟨Mlim, hinv⟩ := hF ⟨fun z ↦ (Gfun z)⁻¹, hGcont.inv₀ fun z ↦ (hGpos z).ne'⟩
      have hmul : Tendsto (fun z ↦ Gfun z * (Gfun z)⁻¹) (F : Filter M) (𝓝 (0 * Mlim)) :=
        hGL.mul hinv
      have hone : (fun z ↦ Gfun z * (Gfun z)⁻¹) = fun _ ↦ (1 : ℝ) :=
        funext fun z ↦ mul_inv_cancel₀ (hGpos z).ne'
      rw [hone, zero_mul] at hmul
      exact absurd (tendsto_nhds_unique tendsto_const_nhds hmul) one_ne_zero
    · exact hpos
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < L / 4 by linarith)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have htail : ∀ z : M, Gfun z ≤ (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * f k z) + L / 2 := by
    intro z
    have hsplit := (hterm_summable z).sum_add_tsum_nat_add N
    dsimp only [Gfun]
    rw [← hsplit]
    have hle : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N) * f (k + N) z) ≤ L / 2 := by
      have h1 : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N) * f (k + N) z) ≤
          ∑' k : ℕ, (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k := by
        refine ((hterm_summable z).comp_injective (add_left_injective N)).tsum_le_tsum
          (fun k ↦ ?_) (hgeom.mul_left _)
        rw [pow_add, mul_comm ((1 / 2 : ℝ) ^ k) ((1 / 2 : ℝ) ^ N), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (by positivity) (hf_le_one (k + N) z)) (by positivity)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)] at h1
      have h2 : (1 / 2 : ℝ) ^ N * (1 - 1 / 2)⁻¹ = 2 * (1 / 2 : ℝ) ^ N := by ring
      linarith
    linarith
  choose c hc using fun k : ℕ ↦ hF ⟨f k, hf_cont k⟩
  have hsum_lim_all : ∀ K : ℕ, Tendsto (fun z ↦ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k * f k z)
      (F : Filter M) (𝓝 (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k * c k)) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add ((hc k).const_mul _)
  have hsum_ge : L / 2 ≤ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * c k := by
    have hle : L ≤ (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * c k) + L / 2 :=
      le_of_tendsto_of_tendsto hGL ((hsum_lim_all N).add_const (L / 2)) (Eventually.of_forall htail)
    linarith
  have hex_pos : ∃ m ∈ Finset.range N, 0 < c m := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k * c k ≤ 0 :=
      Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity) (hall k hk)
    linarith
  obtain ⟨m, -, hcm⟩ := hex_pos
  have hWmem : {z : M | 0 < f m z} ∈ F := hc m (Ioi_mem_nhds hcm)
  have hWex : ∀ z, 0 < f m z → ∃ i, z ∈ V m i := by
    intro z hz
    by_contra hnone
    have : f m z = 0 := hsumWeight_zero m (fun _ ↦ 1) z hnone
    linarith
  let I' := {i : M // (V m i).Nonempty}
  have hI'ne : Nonempty I' := by
    obtain ⟨z, hz⟩ := F.neBot'.nonempty_of_mem hWmem
    obtain ⟨i, hi⟩ := hWex z hz
    exact ⟨⟨i, ⟨z, hi⟩⟩⟩
  obtain ⟨i_def⟩ := hI'ne
  let hmap : M → I' := fun z ↦
    if h : ∃ i, z ∈ V m i then ⟨h.choose, ⟨z, h.choose_spec⟩⟩ else i_def
  let _ : TopologicalSpace I' := ⊥
  have : DiscreteTopology I' := ⟨rfl⟩
  have hI'card : Cardinal.mk I' ≤ 2 ^ Cardinal.continuum := by
    refine le_trans ?_ hcard
    refine (Cardinal.le_def _ _).2 ⟨⟨fun i ↦ i.property.choose, ?_⟩⟩
    intro a b hab
    dsimp only at hab
    apply Subtype.ext
    by_contra hne
    have ha : a.property.choose ∈ V m a.val := a.property.choose_spec
    rw [hab] at ha
    exact (Set.disjoint_left.1 (hVdisj m a.val b.val hne)) ha b.property.choose_spec
  have : RealcompactSpace I' := realcompactSpace_discrete_of_mk_le_two_pow_continuum hI'card
  have hG'rc : RealConvergent ((F.map hmap : Ultrafilter I') : Filter I') := by
    intro φ
    let w : M → ℝ := fun i ↦ if h : (V m i).Nonempty then φ ⟨i, h⟩ else 0
    obtain ⟨r₀, hr₀⟩ := hF ⟨sumWeight m w, hsumWeight_cont m w⟩
    refine ⟨r₀ / c m, ?_⟩
    have hdiv : Tendsto (fun z ↦ sumWeight m w z / f m z) (F : Filter M) (𝓝 (r₀ / c m)) :=
      hr₀.div (hc m) hcm.ne'
    refine hdiv.congr' ?_
    filter_upwards [hWmem] with z hz
    obtain ⟨i, hzi⟩ := hWex z hz
    have hhm : hmap z = ⟨i, ⟨z, hzi⟩⟩ := by
      have hex : ∃ j, z ∈ V m j := ⟨i, hzi⟩
      dsimp only [hmap]
      rw [dite_eq_left hex]
      apply Subtype.ext
      by_contra hne
      exact (Set.disjoint_left.1 (hVdisj m hex.choose i hne)) hex.choose_spec hzi
    have hsw : sumWeight m w z = φ ⟨i, ⟨z, hzi⟩⟩ * g m i z := by
      rw [hsumWeight_eq m w i z hzi]
      simp [w, show (V m i).Nonempty from ⟨z, hzi⟩]
    have hfm : f m z = g m i z := by
      rw [show f m z = 1 * g m i z from hsumWeight_eq m (fun _ ↦ 1) i z hzi, one_mul]
    have hgm_ne : g m i z ≠ 0 := by
      rw [← hfm]
      exact hz.ne'
    change sumWeight m w z / f m z = φ (hmap z)
    rw [hsw, hfm, mul_div_cancel_right₀ _ hgm_ne, hhm]
  obtain ⟨i₀, hi₀⟩ := tendsto_of_realConvergent_of_realcompactSpace hG'rc
  have hi₀mem : ({i₀} : Set I') ∈ F.map hmap :=
    hi₀ (by rw [nhds_discrete]; exact mem_pure.2 rfl)
  have hpre : hmap ⁻¹' {i₀} ∈ F := hi₀mem
  have hVmem : V m i₀.val ∈ F := by
    refine Filter.mem_of_superset (Filter.inter_mem hWmem hpre) fun z ⟨hzW, hzh⟩ ↦ ?_
    obtain ⟨i, hzi⟩ := hWex z hzW
    have hex : ∃ j, z ∈ V m j := ⟨i, hzi⟩
    have hval : (hmap z).val = i₀.val := congrArg Subtype.val hzh
    have hchoose : (hmap z).val = hex.choose := by simp [hmap, hex]
    rw [← hval, hchoose]
    exact hex.choose_spec
  exact hUnF i₀.val (Filter.mem_of_superset hVmem (hVsub m i₀.val))

/-- Gillman–Jerison 8.17: if a Tychonoff space admits a continuous injection into a realcompact
metric space, then it is realcompact. -/
private theorem realcompactSpace_of_continuous_injective_metric {M : Type u} [MetricSpace M]
    [RealcompactSpace M] [CompletelyRegularSpace X] {f : X → M}
    (hf : Continuous f) (hinj : Function.Injective f) : RealcompactSpace X := by
  classical
  have : T2Space X := T2Space.of_injective_continuous hinj hf
  have : T35Space X := ⟨⟩
  refine RealcompactSpace.of_real_ultrafilters fun F hF ↦ ?_
  have hF' : RealConvergent ((F.map f : Ultrafilter M) : Filter M) := fun φ ↦
    hF ⟨φ ∘ f, φ.continuous.comp hf⟩
  obtain ⟨y₀, hy₀⟩ := tendsto_of_realConvergent_of_realcompactSpace hF'
  by_cases hrange : ∃ x₀ : X, f x₀ = y₀
  · obtain ⟨x₀, rfl⟩ := hrange
    refine ⟨x₀, ?_⟩
    by_contra hnot
    rw [le_nhds_iff] at hnot
    push Not at hnot
    obtain ⟨V, hx₀V, hVo, hVnF⟩ := hnot
    have hVc : Vᶜ ∈ F := Ultrafilter.compl_mem_iff_notMem.2 hVnF
    obtain ⟨h, hhcont, hhx₀, hhV⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen x₀ V hVo hx₀V
    let d : X → ℝ := fun x ↦ dist (f x) (f x₀)
    have hd_cont : Continuous d := hf.dist continuous_const
    have hd_tendsto : Tendsto d (F : Filter X) (𝓝 0) := by
      have h0 : Tendsto (fun y : M ↦ dist y (f x₀)) (F.map f : Filter M)
          (𝓝 (dist (f x₀) (f x₀))) :=
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp hy₀
      simpa [d, Function.comp_def, dist_self] using h0
    let k : X → ℝ := fun x ↦ d x + (1 - (h x : ℝ))
    have hk_cont : Continuous k :=
      hd_cont.add (continuous_const.sub (continuous_subtype_val.comp hhcont))
    have hk_pos : ∀ x : X, 0 < k x := by
      intro x
      have h1 : 0 ≤ 1 - (h x : ℝ) := sub_nonneg.2 (h x).property.2
      rcases eq_or_ne x₀ x with rfl | hne
      · have h0 : (h x₀ : ℝ) = 0 := congrArg Subtype.val hhx₀
        simp [k, d, h0]
      · have hdp : 0 < d x := dist_pos.2 (fun heq ↦ hne (hinj heq).symm)
        linarith
    have hk_zero : Tendsto k (F : Filter X) (𝓝 0) := by
      have hh_zero : Tendsto (fun x ↦ 1 - (h x : ℝ)) (F : Filter X) (𝓝 0) := by
        refine tendsto_nhds.2 fun s hs h0s ↦ Filter.mem_of_superset hVc fun x hx ↦ ?_
        have h1 : (h x : ℝ) = 1 := congrArg Subtype.val (hhV hx)
        simpa [h1] using h0s
      simpa [k] using hd_tendsto.add hh_zero
    obtain ⟨L, hL⟩ := hF ⟨fun x ↦ (k x)⁻¹, hk_cont.inv₀ fun x ↦ (hk_pos x).ne'⟩
    have hmul : Tendsto (fun x ↦ k x * (k x)⁻¹) (F : Filter X) (𝓝 (0 * L)) := hk_zero.mul hL
    have hone : (fun x ↦ k x * (k x)⁻¹) = fun _ ↦ (1 : ℝ) :=
      funext fun x ↦ mul_inv_cancel₀ (hk_pos x).ne'
    rw [hone, zero_mul] at hmul
    exact absurd (tendsto_nhds_unique tendsto_const_nhds hmul) one_ne_zero
  · exfalso
    let d : X → ℝ := fun x ↦ dist (f x) y₀
    have hd_cont : Continuous d := hf.dist continuous_const
    have hd_pos : ∀ x : X, 0 < d x := fun x ↦ dist_pos.2 fun heq ↦ hrange ⟨x, heq⟩
    have hd_zero : Tendsto d (F : Filter X) (𝓝 0) := by
      have h0 : Tendsto (fun y : M ↦ dist y y₀) (F.map f : Filter M) (𝓝 (dist y₀ y₀)) :=
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp hy₀
      simpa [d, Function.comp_def, dist_self] using h0
    obtain ⟨L, hL⟩ := hF ⟨fun x ↦ (d x)⁻¹, hd_cont.inv₀ fun x ↦ (hd_pos x).ne'⟩
    have hmul : Tendsto (fun x ↦ d x * (d x)⁻¹) (F : Filter X) (𝓝 (0 * L)) := hd_zero.mul hL
    have hone : (fun x ↦ d x * (d x)⁻¹) = fun _ ↦ (1 : ℝ) :=
      funext fun x ↦ mul_inv_cancel₀ (hd_pos x).ne'
    rw [hone, zero_mul] at hmul
    exact absurd (tendsto_nhds_unique tendsto_const_nhds hmul) one_ne_zero

/-- Every completely regular submetrizable space of cardinality at most `2 ^ 𝔠` is realcompact
(Ulam, Shirota, Gillman–Jerison 8.17, Engelking 3.11.B). -/
theorem realcompactSpace_of_submetrizableSpace_of_completelyRegularSpace_of_mk_le_two_pow_continuum
    [hsub : SubmetrizableSpace X] [CompletelyRegularSpace X]
    (hcard : Cardinal.mk X ≤ 2 ^ Cardinal.continuum) : RealcompactSpace X := by
  obtain ⟨t', hle, hmet⟩ := hsub.exists_metrizable_le
  have hm : ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t' :=
    ⟨@metrizableSpaceMetric X t' hmet, rfl⟩
  obtain ⟨m, rfl⟩ := hm
  have hrc' : @RealcompactSpace X m.toUniformSpace.toTopologicalSpace :=
    @realcompactSpace_of_metricSpace_of_mk_le_two_pow_continuum X m hcard
  exact @realcompactSpace_of_continuous_injective_metric X _ X m hrc' _ id
    (@continuous_id_of_le X _ m.toUniformSpace.toTopologicalSpace hle) Function.injective_id

/-! ### Linearly orderable spaces with CCC or separability (Engelking 3.12.4) -/

/-- In a linear order with the order topology and the countable chain condition, every initial
segment `Set.Iio a` has a countable cofinal subset. -/
private theorem exists_countable_cofinal_Iio_of_ccc {α : Type u} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α]
    (hccc : ∀ S : Set (Set α), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    (a : α) : ∃ s ⊆ Iio a, s.Countable ∧ ∀ b < a, ∃ c ∈ s, b ≤ c := by
  classical
  by_cases hmax : ∃ m < a, ∀ b < a, b ≤ m
  · obtain ⟨m, hma, hm⟩ := hmax
    exact ⟨{m}, singleton_subset_iff.2 hma, countable_singleton m, fun b hb ↦ ⟨m, rfl, hm b hb⟩⟩
  · push Not at hmax
    let A : Set (Set α) :=
      {U | ∃ u v : α, u < v ∧ v < a ∧ U = Ioo u v ∧ U.Nonempty}
    let P : Set (Set (Set α)) := {S | S ⊆ A ∧ S.PairwiseDisjoint id}
    have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
      intro c hcP hch
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
      · rintro U ⟨s, hsc, hUs⟩
        exact (hcP hsc).1 hUs
      · rintro U ⟨s₁, hs₁, hUs₁⟩ V ⟨s₂, hs₂, hVs₂⟩ hne
        rcases hch.total hs₁ hs₂ with h12 | h21
        · exact (hcP hs₂).2 (h12 hUs₁) hVs₂ hne
        · exact (hcP hs₁).2 hUs₁ (h21 hVs₂) hne
    obtain ⟨S, ⟨hSA, hSdisj⟩, hSmax⟩ := zorn_subset P hchain
    have hScnt : S.Countable := hccc S (fun U hU ↦ by
      obtain ⟨u, v, -, -, rfl, hne⟩ := hSA hU
      exact ⟨isOpen_Ioo, hne⟩) hSdisj
    have : Countable S := hScnt.to_subtype
    choose u v huv hva hUeq hUne using fun U : S ↦ hSA U.property
    refine ⟨range v, range_subset_iff.2 hva, countable_range v, fun b hba ↦ ?_⟩
    by_contra hnobd
    push Not at hnobd
    obtain ⟨c, hca, hbc⟩ := hmax b hba
    obtain ⟨d, hda, hcd⟩ := hmax c hca
    let W : Set α := Ioo b d
    have hWA : W ∈ A := ⟨b, d, hbc.trans hcd, hda, rfl, ⟨c, hbc, hcd⟩⟩
    have hWdisj : ∀ U ∈ S, Disjoint W U := by
      intro U hU
      rw [Set.disjoint_left]
      intro z hzW hzU
      have hUeq' : U = Ioo (u ⟨U, hU⟩) (v ⟨U, hU⟩) := hUeq ⟨U, hU⟩
      rw [hUeq'] at hzU
      have hvb : v ⟨U, hU⟩ < b := hnobd (v ⟨U, hU⟩) (mem_range_self _)
      exact (hzU.2.trans hvb).not_gt hzW.1
    have hWnot : W ∉ S := fun hWS ↦
      (Set.disjoint_left.1 (hWdisj W hWS)) ⟨hbc, hcd⟩ ⟨hbc, hcd⟩
    have hS'P : insert W S ∈ P := by
      refine ⟨insert_subset hWA hSA, ?_⟩
      rintro U (rfl | hU) V (rfl | hV) hne
      · exact absurd rfl hne
      · exact hWdisj V hV
      · exact (hWdisj U hU).symm
      · exact hSdisj hU hV hne
    have hsub : insert W S ⊆ S := hSmax hS'P (subset_insert W S)
    exact hWnot (hsub (mem_insert W S))

/-- Every linearly orderable space with the countable chain condition is first countable
(Engelking 3.12.4(a)). -/
theorem firstCountableTopology_of_linearlyOrderable_of_ccc
    (hord : ∃ o : LinearOrder X, letI := o; OrderTopology X)
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) :
    FirstCountableTopology X := by
  obtain ⟨o, ho⟩ := hord
  let _ : LinearOrder X := o
  have : OrderTopology X := ho
  refine firstCountableTopology_of_countable_cofinal (exists_countable_cofinal_Iio_of_ccc hccc) ?_
  intro a
  have hccc_dual : ∀ S : Set (Set Xᵒᵈ), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := hccc
  obtain ⟨s, hsa, hsc, hs⟩ :=
    exists_countable_cofinal_Iio_of_ccc (α := Xᵒᵈ) hccc_dual (OrderDual.toDual a)
  exact ⟨s, hsa, hsc, fun b hb ↦ hs (OrderDual.toDual b) hb⟩

/-- Coinitial countable subset for sets with open half-open intervals `[x, y)` under CCC. -/
private theorem exists_countable_coinitial_of_isOpen_Ico {α : Type u} [LinearOrder α]
    [TopologicalSpace α]
    (hccc : ∀ S : Set (Set α), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    (E : Set α) (hEopen : ∀ x ∈ E, ∀ y ∈ E, x < y → IsOpen (Ico x y)) :
    ∃ s ⊆ E, s.Countable ∧ ∀ y ∈ E, ∃ x ∈ s, x ≤ y := by
  classical
  by_cases hmin : ∃ m ∈ E, ∀ y ∈ E, m ≤ y
  · obtain ⟨m, hmE, hm⟩ := hmin
    exact ⟨{m}, singleton_subset_iff.2 hmE, countable_singleton m, fun y hy ↦ ⟨m, rfl, hm y hy⟩⟩
  · push Not at hmin
    let A : Set (Set α) := {U | ∃ a ∈ E, ∃ b ∈ E, a < b ∧ U = Ico a b}
    let P : Set (Set (Set α)) := {S | S ⊆ A ∧ S.PairwiseDisjoint id}
    have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
      intro c hcP hch
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
      · rintro U ⟨s, hsc, hUs⟩
        exact (hcP hsc).1 hUs
      · rintro U ⟨s₁, hs₁, hUs₁⟩ V ⟨s₂, hs₂, hVs₂⟩ hne
        rcases hch.total hs₁ hs₂ with h12 | h21
        · exact (hcP hs₂).2 (h12 hUs₁) hVs₂ hne
        · exact (hcP hs₁).2 hUs₁ (h21 hVs₂) hne
    obtain ⟨S, ⟨hSA, hSdisj⟩, hSmax⟩ := zorn_subset P hchain
    have hScnt : S.Countable := hccc S (fun U hU ↦ by
      obtain ⟨a, haE, b, hbE, hab, rfl⟩ := hSA hU
      exact ⟨hEopen a haE b hbE hab, ⟨a, left_mem_Ico.2 hab⟩⟩) hSdisj
    have : Countable S := hScnt.to_subtype
    choose a haE b hbE hab hUeq using fun U : S ↦ hSA U.property
    refine ⟨range a, range_subset_iff.2 haE, countable_range a, fun y hyE ↦ ?_⟩
    by_contra hnobd
    push Not at hnobd
    obtain ⟨x, hxE, hxy⟩ := hmin y hyE
    let W : Set α := Ico x y
    have hWA : W ∈ A := ⟨x, hxE, y, hyE, hxy, rfl⟩
    have hWdisj : ∀ U ∈ S, Disjoint W U := by
      intro U hU
      rw [Set.disjoint_left]
      intro z hzW hzU
      have hUeq' : U = Ico (a ⟨U, hU⟩) (b ⟨U, hU⟩) := hUeq ⟨U, hU⟩
      rw [hUeq'] at hzU
      have hya : y < a ⟨U, hU⟩ := hnobd (a ⟨U, hU⟩) (mem_range_self _)
      exact (hzW.2.trans hya).not_ge hzU.1
    have hWnot : W ∉ S := fun hWS ↦
      (Set.disjoint_left.1 (hWdisj W hWS)) (left_mem_Ico.2 hxy) (left_mem_Ico.2 hxy)
    have hS'P : insert W S ∈ P := by
      refine ⟨insert_subset hWA hSA, ?_⟩
      rintro U (rfl | hU) V (rfl | hV) hne
      · exact absurd rfl hne
      · exact hWdisj V hV
      · exact (hWdisj U hU).symm
      · exact hSdisj hU hV hne
    exact hWnot ((hSmax hS'P (subset_insert W S)) (mem_insert W S))

/-- Cofinal countable subset for sets with open half-open intervals `(x, y]` under CCC. -/
private theorem exists_countable_cofinal_of_isOpen_Ioc {α : Type u} [LinearOrder α]
    [TopologicalSpace α]
    (hccc : ∀ S : Set (Set α), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    (E : Set α) (hEopen : ∀ x ∈ E, ∀ y ∈ E, x < y → IsOpen (Ioc x y)) :
    ∃ s ⊆ E, s.Countable ∧ ∀ y ∈ E, ∃ x ∈ s, y ≤ x := by
  classical
  by_cases hmax : ∃ m ∈ E, ∀ y ∈ E, y ≤ m
  · obtain ⟨m, hmE, hm⟩ := hmax
    exact ⟨{m}, singleton_subset_iff.2 hmE, countable_singleton m, fun y hy ↦ ⟨m, rfl, hm y hy⟩⟩
  · push Not at hmax
    let A : Set (Set α) := {U | ∃ a ∈ E, ∃ b ∈ E, a < b ∧ U = Ioc a b}
    let P : Set (Set (Set α)) := {S | S ⊆ A ∧ S.PairwiseDisjoint id}
    have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
      intro c hcP hch
      refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
      · rintro U ⟨s, hsc, hUs⟩
        exact (hcP hsc).1 hUs
      · rintro U ⟨s₁, hs₁, hUs₁⟩ V ⟨s₂, hs₂, hVs₂⟩ hne
        rcases hch.total hs₁ hs₂ with h12 | h21
        · exact (hcP hs₂).2 (h12 hUs₁) hVs₂ hne
        · exact (hcP hs₁).2 hUs₁ (h21 hVs₂) hne
    obtain ⟨S, ⟨hSA, hSdisj⟩, hSmax⟩ := zorn_subset P hchain
    have hScnt : S.Countable := hccc S (fun U hU ↦ by
      obtain ⟨a, haE, b, hbE, hab, rfl⟩ := hSA hU
      exact ⟨hEopen a haE b hbE hab, ⟨b, right_mem_Ioc.2 hab⟩⟩) hSdisj
    have : Countable S := hScnt.to_subtype
    choose a haE b hbE hab hUeq using fun U : S ↦ hSA U.property
    refine ⟨range b, range_subset_iff.2 hbE, countable_range b, fun y hyE ↦ ?_⟩
    by_contra hnobd
    push Not at hnobd
    obtain ⟨x, hxE, hyx⟩ := hmax y hyE
    let W : Set α := Ioc y x
    have hWA : W ∈ A := ⟨y, hyE, x, hxE, hyx, rfl⟩
    have hWdisj : ∀ U ∈ S, Disjoint W U := by
      intro U hU
      rw [Set.disjoint_left]
      intro z hzW hzU
      have hUeq' : U = Ioc (a ⟨U, hU⟩) (b ⟨U, hU⟩) := hUeq ⟨U, hU⟩
      rw [hUeq'] at hzU
      have hby : b ⟨U, hU⟩ < y := hnobd (b ⟨U, hU⟩) (mem_range_self _)
      exact (hzU.2.trans_lt hby).not_gt hzW.1
    have hWnot : W ∉ S := fun hWS ↦
      (Set.disjoint_left.1 (hWdisj W hWS)) (right_mem_Ioc.2 hyx) (right_mem_Ioc.2 hyx)
    have hS'P : insert W S ∈ P := by
      refine ⟨insert_subset hWA hSA, ?_⟩
      rintro U (rfl | hU) V (rfl | hV) hne
      · exact absurd rfl hne
      · exact hWdisj V hV
      · exact (hWdisj U hU).symm
      · exact hSdisj hU hV hne
    exact hWnot ((hSmax hS'P (subset_insert W S)) (mem_insert W S))

/-- Every open neighbourhood in an order topology contains an open order-convex neighbourhood. -/
private theorem exists_open_ordConnected_nhd {α : Type u} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {x : α} {u : Set α} (huo : IsOpen u) (hxu : x ∈ u) :
    ∃ J : Set α, IsOpen J ∧ x ∈ J ∧ OrdConnected J ∧ J ⊆ u := by
  have hmem : u ∈ 𝓝 x := huo.mem_nhds hxu
  rw [nhds_eq_order] at hmem
  obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := mem_inf_iff.1 hmem
  have h₁ : Nonempty (Iio x) →
      ∃ J₁ : Set α, IsOpen J₁ ∧ x ∈ J₁ ∧ OrdConnected J₁ ∧ J₁ ⊆ s₁ := by
    intro _
    rw [iInf_subtype', mem_iInf_of_directed] at hs₁
    · obtain ⟨⟨b, hba⟩, hb⟩ := hs₁
      exact ⟨Ioi b, isOpen_Ioi, hba, ordConnected_Ioi, hb⟩
    · intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
      exact ⟨⟨max b₁ b₂, max_lt hb₁ hb₂⟩,
        principal_mono.2 (Ioi_subset_Ioi (le_max_left _ _)),
        principal_mono.2 (Ioi_subset_Ioi (le_max_right _ _))⟩
  have h₂ : Nonempty (Ioi x) →
      ∃ J₂ : Set α, IsOpen J₂ ∧ x ∈ J₂ ∧ OrdConnected J₂ ∧ J₂ ⊆ s₂ := by
    intro _
    rw [iInf_subtype', mem_iInf_of_directed] at hs₂
    · obtain ⟨⟨b, hba⟩, hb⟩ := hs₂
      exact ⟨Iio b, isOpen_Iio, hba, ordConnected_Iio, hb⟩
    · intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
      exact ⟨⟨min b₁ b₂, lt_min hb₁ hb₂⟩,
        principal_mono.2 (Iio_subset_Iio (min_le_left _ _)),
        principal_mono.2 (Iio_subset_Iio (min_le_right _ _))⟩
  rcases isEmpty_or_nonempty (Iio x) with hIio | hIione
  · rcases isEmpty_or_nonempty (Ioi x) with hIoi | hIoine
    · refine ⟨univ, isOpen_univ, mem_univ x, ordConnected_univ, fun y _ ↦ ?_⟩
      have hyx : y = x := by
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · exact absurd ⟨y, hlt⟩ (not_nonempty_iff.2 hIio)
        · rfl
        · exact absurd ⟨y, hgt⟩ (not_nonempty_iff.2 hIoi)
      exact hyx ▸ hxu
    · have hs₁u : s₁ = univ := by
        have : (⨅ b ∈ Iio x, 𝓟 (Ioi b)) = ⊤ :=
          iInf_eq_top.2 fun b ↦ iInf_eq_top.2 fun hb ↦ absurd ⟨b, hb⟩ (not_nonempty_iff.2 hIio)
        rw [this] at hs₁
        exact mem_top.1 hs₁
      obtain ⟨J₂, hJ₂o, hxJ₂, hJ₂c, hJ₂s⟩ := h₂ hIoine
      exact ⟨J₂, hJ₂o, hxJ₂, hJ₂c, fun y hy ↦ hsub.symm ▸ ⟨hs₁u.symm ▸ mem_univ y, hJ₂s hy⟩⟩
  · rcases isEmpty_or_nonempty (Ioi x) with hIoi | hIoine
    · have hs₂u : s₂ = univ := by
        have : (⨅ b ∈ Ioi x, 𝓟 (Iio b)) = ⊤ :=
          iInf_eq_top.2 fun b ↦ iInf_eq_top.2 fun hb ↦ absurd ⟨b, hb⟩ (not_nonempty_iff.2 hIoi)
        rw [this] at hs₂
        exact mem_top.1 hs₂
      obtain ⟨J₁, hJ₁o, hxJ₁, hJ₁c, hJ₁s⟩ := h₁ hIione
      exact ⟨J₁, hJ₁o, hxJ₁, hJ₁c, fun y hy ↦ hsub.symm ▸ ⟨hJ₁s hy, hs₂u.symm ▸ mem_univ y⟩⟩
    · obtain ⟨J₁, hJ₁o, hxJ₁, hJ₁c, hJ₁s⟩ := h₁ hIione
      obtain ⟨J₂, hJ₂o, hxJ₂, hJ₂c, hJ₂s⟩ := h₂ hIoine
      exact ⟨J₁ ∩ J₂, hJ₁o.inter hJ₂o, ⟨hxJ₁, hxJ₂⟩, hJ₁c.inter hJ₂c,
        fun y ⟨h1, h2⟩ ↦ hsub.symm ▸ ⟨hJ₁s h1, hJ₂s h2⟩⟩

/-- Helper covering the one-sided boundary piece `R_right` in a CCC linear order. -/
private theorem exists_countable_cover_right_piece {α : Type u} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α]
    (hccc : ∀ S : Set (Set α), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    {U : Set (Set α)} {R V₂ : Set α} (hV₂conv : OrdConnected V₂) (hV₂disj : Disjoint R V₂)
    (J : R → Set α) (hJo : ∀ x, IsOpen (J x)) (hxJ : ∀ x, x.val ∈ J x)
    (hJc : ∀ x, OrdConnected (J x)) (uR : R → Set α) (huRU : ∀ x, uR x ∈ U)
    (hJuR : ∀ x, J x ⊆ uR x) :
    ∃ T ⊆ U, T.Countable ∧
      {x | ∃ hx : x ∈ R, (J ⟨x, hx⟩ ∩ Iio x) = ∅ ∧ (J ⟨x, hx⟩ ∩ Ioi x ∩ V₂).Nonempty} ⊆ ⋃₀ T := by
  classical
  let E : Set α :=
    {x | ∃ hx : x ∈ R, (J ⟨x, hx⟩ ∩ Iio x) = ∅ ∧ (J ⟨x, hx⟩ ∩ Ioi x ∩ V₂).Nonempty}
  have hopenIco : ∀ x ∈ E, ∀ y ∈ E, x < y → IsOpen (Ico x y) := by
    rintro x ⟨hx, hL, hRg⟩ y ⟨hy, -, hRgY⟩ hxy
    obtain ⟨z₂, ⟨hz₂J, -⟩, hz₂V₂⟩ := hRg
    obtain ⟨w₂, ⟨-, hw₂y⟩, hw₂V₂⟩ := hRgY
    have hyz₂ : y < z₂ := by
      by_contra hge
      push Not at hge
      exact Set.disjoint_left.1 hV₂disj hy (hV₂conv.out hz₂V₂ hw₂V₂ ⟨hge, hw₂y.le⟩)
    have heq : Ico x y = J ⟨x, hx⟩ ∩ Iio y := by
      ext z
      constructor
      · rintro ⟨hxz, hzy⟩
        exact ⟨(hJc ⟨x, hx⟩).out (hxJ ⟨x, hx⟩) hz₂J ⟨hxz, hzy.le.trans hyz₂.le⟩, hzy⟩
      · rintro ⟨hzJ, hzy⟩
        refine ⟨?_, hzy⟩
        by_contra hlt
        push Not at hlt
        have : z ∈ J ⟨x, hx⟩ ∩ Iio x := ⟨hzJ, hlt⟩
        rw [hL] at this
        exact this
    rw [heq]
    exact (hJo ⟨x, hx⟩).inter isOpen_Iio
  obtain ⟨s, hsE, hscnt, hscoin⟩ := exists_countable_coinitial_of_isOpen_Ico hccc E hopenIco
  have : Countable s := hscnt.to_subtype
  let f : s → Set α := fun z ↦ uR ⟨z.val, (hsE z.property).choose⟩
  refine ⟨range f, range_subset_iff.2 fun z ↦ huRU _, countable_range f, fun y hy ↦ ?_⟩
  obtain ⟨x, hxs, hxy⟩ := hscoin y hy
  refine mem_sUnion.2 ⟨f ⟨x, hxs⟩, mem_range_self _, hJuR _ ?_⟩
  obtain ⟨hx, -, hRg⟩ := hsE hxs
  obtain ⟨hyR, -, hRgY⟩ := hy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact hxJ ⟨x, hx⟩
  · obtain ⟨z₂, ⟨hz₂J, -⟩, hz₂V₂⟩ := hRg
    obtain ⟨w₂, ⟨-, hw₂y⟩, hw₂V₂⟩ := hRgY
    have hyz₂ : y < z₂ := by
      by_contra hge
      push Not at hge
      exact Set.disjoint_left.1 hV₂disj hyR (hV₂conv.out hz₂V₂ hw₂V₂ ⟨hge, hw₂y.le⟩)
    exact (hJc ⟨x, hx⟩).out (hxJ ⟨x, hx⟩) hz₂J ⟨hlt.le, hyz₂.le⟩

/-- Helper covering the one-sided boundary piece `R_left` in a CCC linear order. -/
private theorem exists_countable_cover_left_piece {α : Type u} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α]
    (hccc : ∀ S : Set (Set α), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    {U : Set (Set α)} {R V₁ : Set α} (hV₁conv : OrdConnected V₁) (hV₁disj : Disjoint R V₁)
    (J : R → Set α) (hJo : ∀ x, IsOpen (J x)) (hxJ : ∀ x, x.val ∈ J x)
    (hJc : ∀ x, OrdConnected (J x)) (uR : R → Set α) (huRU : ∀ x, uR x ∈ U)
    (hJuR : ∀ x, J x ⊆ uR x) :
    ∃ T ⊆ U, T.Countable ∧
      {x | ∃ hx : x ∈ R, (J ⟨x, hx⟩ ∩ Ioi x) = ∅ ∧ (J ⟨x, hx⟩ ∩ Iio x ∩ V₁).Nonempty} ⊆ ⋃₀ T := by
  classical
  let E : Set α :=
    {x | ∃ hx : x ∈ R, (J ⟨x, hx⟩ ∩ Ioi x) = ∅ ∧ (J ⟨x, hx⟩ ∩ Iio x ∩ V₁).Nonempty}
  have hopenIoc : ∀ x ∈ E, ∀ y ∈ E, x < y → IsOpen (Ioc x y) := by
    rintro x ⟨hx, -, hLx⟩ y ⟨hy, hRg, hLy⟩ hxy
    obtain ⟨z₁, ⟨hz₁J, -⟩, hz₁V₁⟩ := hLy
    obtain ⟨w₁, ⟨-, hw₁x⟩, hw₁V₁⟩ := hLx
    have hz₁x : z₁ < x := by
      by_contra hge
      push Not at hge
      exact Set.disjoint_left.1 hV₁disj hx (hV₁conv.out hw₁V₁ hz₁V₁ ⟨hw₁x.le, hge⟩)
    have heq : Ioc x y = J ⟨y, hy⟩ ∩ Ioi x := by
      ext z
      constructor
      · rintro ⟨hxz, hzy⟩
        exact ⟨(hJc ⟨y, hy⟩).out hz₁J (hxJ ⟨y, hy⟩) ⟨hz₁x.le.trans hxz.le, hzy⟩, hxz⟩
      · rintro ⟨hzJ, hxz⟩
        refine ⟨hxz, ?_⟩
        by_contra hgt
        push Not at hgt
        have : z ∈ J ⟨y, hy⟩ ∩ Ioi y := ⟨hzJ, hgt⟩
        rw [hRg] at this
        exact this
    rw [heq]
    exact (hJo ⟨y, hy⟩).inter isOpen_Ioi
  obtain ⟨s, hsE, hscnt, hscof⟩ := exists_countable_cofinal_of_isOpen_Ioc hccc E hopenIoc
  have : Countable s := hscnt.to_subtype
  let f : s → Set α := fun z ↦ uR ⟨z.val, (hsE z.property).choose⟩
  refine ⟨range f, range_subset_iff.2 fun z ↦ huRU _, countable_range f, fun y hy ↦ ?_⟩
  obtain ⟨x, hxs, hyx⟩ := hscof y hy
  refine mem_sUnion.2 ⟨f ⟨x, hxs⟩, mem_range_self _, hJuR _ ?_⟩
  obtain ⟨hx, -, hLx⟩ := hsE hxs
  obtain ⟨hyR, -, hLy⟩ := hy
  rcases hyx.eq_or_lt with rfl | hlt
  · exact hxJ ⟨y, hx⟩
  · obtain ⟨z₁, ⟨hz₁J, -⟩, hz₁V₁⟩ := hLx
    obtain ⟨w₁, ⟨-, hw₁y⟩, hw₁V₁⟩ := hLy
    have hz₁y : z₁ < y := by
      by_contra hge
      push Not at hge
      exact Set.disjoint_left.1 hV₁disj hyR (hV₁conv.out hw₁V₁ hz₁V₁ ⟨hw₁y.le, hge⟩)
    exact (hJc ⟨x, hx⟩).out hz₁J (hxJ ⟨x, hx⟩) ⟨hz₁y.le, hlt.le⟩

/-- In a CCC linearly ordered space, every family of open sets has a countable subfamily with
the same union. -/
private theorem exists_countable_subcover_union_of_ccc {α : Type u} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α]
    (hccc : ∀ S : Set (Set α), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    (U : Set (Set α)) (hUo : ∀ u ∈ U, IsOpen u) :
    ∃ V ⊆ U, V.Countable ∧ ⋃₀ V = ⋃₀ U := by
  classical
  let W := ⋃₀ U
  let A : Set (Set α) :=
    {V | IsOpen V ∧ V.Nonempty ∧ OrdConnected V ∧ ∃ u ∈ U, V ⊆ u}
  let P : Set (Set (Set α)) := {S | S ⊆ A ∧ S.PairwiseDisjoint id}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · rintro V ⟨s, hsc, hVs⟩
      exact (hcP hsc).1 hVs
    · rintro V₁ ⟨s₁, hs₁, hVs₁⟩ V₂ ⟨s₂, hs₂, hVs₂⟩ hne
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hcP hs₂).2 (h12 hVs₁) hVs₂ hne
      · exact (hcP hs₁).2 hVs₁ (h21 hVs₂) hne
  obtain ⟨S, ⟨hSA, hSdisj⟩, hSmax⟩ := zorn_subset P hchain
  have hScnt : S.Countable := hccc S (fun V hV ↦ ⟨(hSA hV).1, (hSA hV).2.1⟩) hSdisj
  have : Countable S := hScnt.to_subtype
  choose uS huSU hVuS using fun V : S ↦ (hSA V.property).2.2.2
  let V₀ : Set (Set α) := range uS
  have hV₀sub : V₀ ⊆ U := range_subset_iff.2 huSU
  have hV₀cnt : V₀.Countable := countable_range uS
  have hSsubV₀ : ∀ V ∈ S, V ⊆ ⋃₀ V₀ := fun V hV ↦
    (hVuS ⟨V, hV⟩).trans (subset_sUnion_of_mem (mem_range_self (⟨V, hV⟩ : S)))
  have hmeetsS : ∀ I : Set α, IsOpen I → I.Nonempty → OrdConnected I →
      (∃ u ∈ U, I ⊆ u) → ∃ V ∈ S, (I ∩ V).Nonempty := by
    intro I hIo hIne hIconv hIu
    by_contra hnone
    push Not at hnone
    have hIdisj : ∀ V ∈ S, Disjoint I V := fun V hV ↦
      Set.disjoint_iff_inter_eq_empty.2 (hnone V hV)
    have hInot : I ∉ S := fun hIS ↦ hIne.ne_empty (inter_self I ▸ hnone I hIS)
    have hS'P : insert I S ∈ P := by
      refine ⟨insert_subset ⟨hIo, hIne, hIconv, hIu⟩ hSA, ?_⟩
      rintro V₁ (rfl | hV₁) V₂ (rfl | hV₂) hne
      · exact absurd rfl hne
      · exact hIdisj V₂ hV₂
      · exact (hIdisj V₁ hV₁).symm
      · exact hSdisj hV₁ hV₂ hne
    exact hInot ((hSmax hS'P (subset_insert I S)) (mem_insert I S))
  let R : Set α := W \ ⋃₀ V₀
  have hJ : ∀ x ∈ R, ∃ J : Set α, IsOpen J ∧ x ∈ J ∧ OrdConnected J ∧ ∃ u ∈ U, J ⊆ u := by
    intro x hxR
    obtain ⟨u, huU, hxu⟩ := mem_sUnion.1 hxR.1
    obtain ⟨J, hJo, hxJ, hJc, hJu⟩ := exists_open_ordConnected_nhd (hUo u huU) hxu
    exact ⟨J, hJo, hxJ, hJc, u, huU, hJu⟩
  choose J hJo hxJ hJc uR huRU hJuR using fun x : R ↦ hJ x.val x.property
  let R_iso : Set α := {x | ∃ hx : x ∈ R, (J ⟨x, hx⟩ ∩ Iio x) = ∅ ∧ (J ⟨x, hx⟩ ∩ Ioi x) = ∅}
  have hRiso_open : ∀ x ∈ R_iso, IsOpen ({x} : Set α) := by
    rintro x ⟨hx, hL, hRg⟩
    have heq : J ⟨x, hx⟩ = {x} := by
      ext y
      constructor
      · intro hy
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · have hmem : y ∈ J ⟨x, hx⟩ ∩ Iio x := ⟨hy, hlt⟩
          rw [hL] at hmem
          exact hmem.elim
        · rfl
        · have hmem : y ∈ J ⟨x, hx⟩ ∩ Ioi x := ⟨hy, hgt⟩
          rw [hRg] at hmem
          exact hmem.elim
      · rintro rfl; exact hxJ ⟨y, hx⟩
    exact heq ▸ hJo ⟨x, hx⟩
  have hRiso_cnt : R_iso.Countable := by
    have hsing : ((fun x ↦ ({x} : Set α)) '' R_iso).Countable :=
      hccc _ (by rintro _ ⟨x, hx, rfl⟩; exact ⟨hRiso_open x hx, singleton_nonempty x⟩)
        (by
          rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
          exact disjoint_singleton.2 fun hxy ↦ hne (congrArg _ hxy))
    exact countable_of_injective_of_countable_image singleton_injective.injOn hsing
  let V_iso : Set (Set α) := {u | ∃ (x : R), x.val ∈ R_iso ∧ u = uR x}
  have hViso_sub : V_iso ⊆ U := by rintro _ ⟨x, -, rfl⟩; exact huRU x
  have hViso_cnt : V_iso.Countable := by
    have : Countable R_iso := hRiso_cnt.to_subtype
    have : Countable {x : R // x.val ∈ R_iso} :=
      Function.Injective.countable (f := fun z : {x : R // x.val ∈ R_iso} ↦
        (⟨z.val.val, z.property⟩ : R_iso))
        (fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (fun t : R_iso ↦ t.val) hab)))
    have heq : V_iso = range (fun x : {x : R // x.val ∈ R_iso} ↦ uR x.val) := by
      ext u
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [heq]; exact countable_range _
  let R_both (V₁ V₂ : S) : Set R :=
    {x : R | (J x ∩ Iio x.val ∩ V₁.val).Nonempty ∧ (J x ∩ Ioi x.val ∩ V₂.val).Nonempty}
  have hRboth_cov : ∀ p : S × S, ∃ T ⊆ U, T.Countable ∧ ∀ x ∈ R_both p.1 p.2, x.val ∈ ⋃₀ T := by
    rintro ⟨V₁, V₂⟩
    by_cases hne : (R_both V₁ V₂).Nonempty
    · by_cases htwo : ∃ a ∈ R_both V₁ V₂, ∃ b ∈ R_both V₁ V₂, a.val < b.val
      · obtain ⟨a, ha, b, hb, hab⟩ := htwo
        refine ⟨{uR a, uR b}, by rintro u (rfl | rfl); exacts [huRU a, huRU b],
          (countable_singleton _).insert _, fun y hy ↦ ?_⟩
        rcases le_or_gt y.val a.val with hya | hay
        · obtain ⟨z₁, ⟨hz₁J, hz₁b⟩, hz₁V₁⟩ := hb.1
          have hz₁y : z₁ < y.val := by
            obtain ⟨w₁, ⟨-, hw₁y⟩, hw₁V₁⟩ := hy.1
            by_contra hge
            push Not at hge
            have hyV₁ : y.val ∈ V₁.val := (hSA V₁.property).2.2.1.out hw₁V₁ hz₁V₁ ⟨hw₁y.le, hge⟩
            exact y.property.2 (hSsubV₀ V₁.val V₁.property hyV₁)
          have hyJb : y.val ∈ J b := (hJc b).out hz₁J (hxJ b) ⟨hz₁y.le, (hya.trans_lt hab).le⟩
          exact mem_sUnion.2 ⟨uR b, by simp, hJuR b hyJb⟩
        · obtain ⟨z₂, ⟨hz₂J, hz₂a⟩, hz₂V₂⟩ := ha.2
          have hyz₂ : y.val < z₂ := by
            obtain ⟨w₂, ⟨-, hw₂y⟩, hw₂V₂⟩ := hy.2
            by_contra hge
            push Not at hge
            have hyV₂ : y.val ∈ V₂.val := (hSA V₂.property).2.2.1.out hz₂V₂ hw₂V₂ ⟨hge, hw₂y.le⟩
            exact y.property.2 (hSsubV₀ V₂.val V₂.property hyV₂)
          have hyJa : y.val ∈ J a := (hJc a).out (hxJ a) hz₂J ⟨hay.le, hyz₂.le⟩
          exact mem_sUnion.2 ⟨uR a, by simp, hJuR a hyJa⟩
      · obtain ⟨a, ha⟩ := hne
        refine ⟨{uR a}, singleton_subset_iff.2 (huRU a), countable_singleton _, fun y hy ↦ ?_⟩
        have hya : y = a := by
          apply Subtype.ext
          rcases lt_trichotomy y.val a.val with hlt | heq | hgt
          · exact absurd ⟨y, hy, a, ha, hlt⟩ htwo
          · exact heq
          · exact absurd ⟨a, ha, y, hy, hgt⟩ htwo
        rw [hya]
        exact mem_sUnion.2 ⟨uR a, rfl, hJuR a (hxJ a)⟩
    · exact ⟨∅, empty_subset _, countable_empty, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩
  choose Tboth hTboth_sub hTboth_cnt hTboth_cov using hRboth_cov
  have hRdisjS : ∀ V ∈ S, Disjoint R V := fun V hV ↦
    Set.disjoint_left.2 fun x hxR hxV ↦ hxR.2 (hSsubV₀ V hV hxV)
  choose Tright hTright_sub hTright_cnt hTright_cov using fun V₂ : S ↦
    exists_countable_cover_right_piece hccc (hSA V₂.property).2.2.1 (hRdisjS V₂.val V₂.property)
      J hJo hxJ hJc uR huRU hJuR
  choose Tleft hTleft_sub hTleft_cnt hTleft_cov using fun V₁ : S ↦
    exists_countable_cover_left_piece hccc (hSA V₁.property).2.2.1 (hRdisjS V₁.val V₁.property)
      J hJo hxJ hJc uR huRU hJuR
  let Vfinal : Set (Set α) :=
    V₀ ∪ V_iso ∪ (⋃ p : S × S, Tboth p) ∪ (⋃ V₂ : S, Tright V₂) ∪ (⋃ V₁ : S, Tleft V₁)
  refine ⟨Vfinal, ?_, ?_, subset_antisymm (sUnion_mono ?_) ?_⟩
  · refine union_subset (union_subset (union_subset (union_subset hV₀sub hViso_sub)
      (iUnion_subset hTboth_sub)) (iUnion_subset hTright_sub)) (iUnion_subset hTleft_sub)
  · exact (((hV₀cnt.union hViso_cnt).union (countable_iUnion hTboth_cnt)).union
      (countable_iUnion hTright_cnt)).union (countable_iUnion hTleft_cnt)
  · refine union_subset (union_subset (union_subset (union_subset hV₀sub hViso_sub)
      (iUnion_subset hTboth_sub)) (iUnion_subset hTright_sub)) (iUnion_subset hTleft_sub)
  · intro x hxW
    by_cases hxV₀ : x ∈ ⋃₀ V₀
    · exact sUnion_mono (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left))) hxV₀
    · have hxR : x ∈ R := ⟨hxW, hxV₀⟩
      rcases (J ⟨x, hxR⟩ ∩ Iio x).eq_empty_or_nonempty with hL | hLne
      · rcases (J ⟨x, hxR⟩ ∩ Ioi x).eq_empty_or_nonempty with hRg | hRgne
        · have hmem : uR ⟨x, hxR⟩ ∈ V_iso := ⟨⟨x, hxR⟩, ⟨hxR, hL, hRg⟩, rfl⟩
          exact mem_sUnion.2 ⟨uR ⟨x, hxR⟩,
            Or.inl (Or.inl (Or.inl (Or.inr hmem))), hJuR ⟨x, hxR⟩ (hxJ ⟨x, hxR⟩)⟩
        · obtain ⟨V₂, hV₂S, hV₂m⟩ := hmeetsS (J ⟨x, hxR⟩ ∩ Ioi x)
            ((hJo ⟨x, hxR⟩).inter isOpen_Ioi) hRgne
            ((hJc ⟨x, hxR⟩).inter ordConnected_Ioi)
            ⟨uR ⟨x, hxR⟩, huRU ⟨x, hxR⟩, inter_subset_left.trans (hJuR ⟨x, hxR⟩)⟩
          have hcov := hTright_cov ⟨V₂, hV₂S⟩ ⟨hxR, hL, hV₂m⟩
          obtain ⟨u, hu, hxu⟩ := mem_sUnion.1 hcov
          exact mem_sUnion.2 ⟨u, Or.inl (Or.inr (mem_iUnion.2 ⟨⟨V₂, hV₂S⟩, hu⟩)), hxu⟩
      · rcases (J ⟨x, hxR⟩ ∩ Ioi x).eq_empty_or_nonempty with hRg | hRgne
        · obtain ⟨V₁, hV₁S, hV₁m⟩ := hmeetsS (J ⟨x, hxR⟩ ∩ Iio x)
            ((hJo ⟨x, hxR⟩).inter isOpen_Iio) hLne
            ((hJc ⟨x, hxR⟩).inter ordConnected_Iio)
            ⟨uR ⟨x, hxR⟩, huRU ⟨x, hxR⟩, inter_subset_left.trans (hJuR ⟨x, hxR⟩)⟩
          have hcov := hTleft_cov ⟨V₁, hV₁S⟩ ⟨hxR, hRg, hV₁m⟩
          obtain ⟨u, hu, hxu⟩ := mem_sUnion.1 hcov
          exact mem_sUnion.2 ⟨u, Or.inr (mem_iUnion.2 ⟨⟨V₁, hV₁S⟩, hu⟩), hxu⟩
        · obtain ⟨V₁, hV₁S, hV₁m⟩ := hmeetsS (J ⟨x, hxR⟩ ∩ Iio x)
            ((hJo ⟨x, hxR⟩).inter isOpen_Iio) hLne
            ((hJc ⟨x, hxR⟩).inter ordConnected_Iio)
            ⟨uR ⟨x, hxR⟩, huRU ⟨x, hxR⟩, inter_subset_left.trans (hJuR ⟨x, hxR⟩)⟩
          obtain ⟨V₂, hV₂S, hV₂m⟩ := hmeetsS (J ⟨x, hxR⟩ ∩ Ioi x)
            ((hJo ⟨x, hxR⟩).inter isOpen_Ioi) hRgne
            ((hJc ⟨x, hxR⟩).inter ordConnected_Ioi)
            ⟨uR ⟨x, hxR⟩, huRU ⟨x, hxR⟩, inter_subset_left.trans (hJuR ⟨x, hxR⟩)⟩
          have hcov := hTboth_cov (⟨V₁, hV₁S⟩, ⟨V₂, hV₂S⟩) ⟨x, hxR⟩ ⟨hV₁m, hV₂m⟩
          obtain ⟨u, hu, hxu⟩ := mem_sUnion.1 hcov
          exact mem_sUnion.2 ⟨u, Or.inl (Or.inl (Or.inr
            (mem_iUnion.2 ⟨(⟨V₁, hV₁S⟩, ⟨V₂, hV₂S⟩), hu⟩))), hxu⟩

/-- Every linearly orderable space with the countable chain condition is hereditarily Lindelöf
(Engelking 3.12.4(c)). -/
theorem hereditarilyLindelofSpace_of_linearlyOrderable_of_ccc
    (hord : ∃ o : LinearOrder X, letI := o; OrderTopology X)
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) :
    HereditarilyLindelofSpace X := by
  classical
  obtain ⟨o, ho⟩ := hord
  let _ : LinearOrder X := o
  have : OrderTopology X := ho
  refine ⟨fun s _ ↦ ?_⟩
  rw [isLindelof_iff_countable_subcover]
  intro ι U hUo hsU
  obtain ⟨V, hVU, hVcnt, hVeq⟩ :=
    exists_countable_subcover_union_of_ccc hccc (range U) (forall_mem_range.2 hUo)
  choose idx hidx using fun v : V ↦ hVU v.property
  have : Countable V := hVcnt.to_subtype
  refine ⟨range idx, countable_range idx, fun x hxs ↦ ?_⟩
  have hxU : x ∈ ⋃₀ range U := by
    rw [sUnion_range]
    exact hsU hxs
  rw [← hVeq] at hxU
  obtain ⟨v, hvV, hxv⟩ := mem_sUnion.1 hxU
  exact mem_iUnion₂.2 ⟨idx ⟨v, hvV⟩, mem_range_self _, by rwa [hidx ⟨v, hvV⟩]⟩

/-- Every connected separable linearly orderable space is second countable. -/
theorem secondCountableTopology_of_linearlyOrderable_of_preconnected_of_separable
    [PreconnectedSpace X] [SeparableSpace X]
    (hord : ∃ o : LinearOrder X, letI := o; OrderTopology X) :
    SecondCountableTopology X := by
  classical
  obtain ⟨o, ho⟩ := hord
  let _ : LinearOrder X := o
  have : OrderTopology X := ho
  have hdense_ord : DenselyOrdered X := by
    refine ⟨fun a b hab ↦ ?_⟩
    by_contra hemp
    push Not at hemp
    have hcov : a ⋖ b := ⟨hab, fun c hac hcb ↦ (hemp c hac).not_gt hcb⟩
    have hclopen : IsClopen (Iic a) := ⟨isClosed_Iic, hcov.Iio_eq ▸ isOpen_Iio⟩
    rcases isClopen_iff.1 hclopen with h0 | h1
    · exact (h0.subset (le_refl a)).elim
    · have : b ∈ Iic a := h1.symm ▸ mem_univ b
      exact hab.not_ge this
  obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense X
  let B : Set (Set X) :=
    (fun p : X × X ↦ Ioo p.1 p.2) '' (D ×ˢ D) ∪ (Iio '' D) ∪ (Ioi '' D) ∪ {univ}
  have hBcnt : B.Countable :=
    (((hDcnt.prod hDcnt).image _).union (hDcnt.image _)).union (hDcnt.image _)
      |>.union (countable_singleton _)
  have hBopen : ∀ u ∈ B, IsOpen u := by
    rintro u (((⟨⟨a, b⟩, -, rfl⟩ | ⟨a, -, rfl⟩) | ⟨a, -, rfl⟩) | rfl)
    · exact isOpen_Ioo
    · exact isOpen_Iio
    · exact isOpen_Ioi
    · exact isOpen_univ
  have hBbasis : IsTopologicalBasis B := by
    refine isTopologicalBasis_of_isOpen_of_nhds hBopen fun x U hxU hUo ↦ ?_
    have : Nonempty X := ⟨x⟩
    have hmem : U ∈ 𝓝 x := hUo.mem_nhds hxU
    rw [nhds_eq_order] at hmem
    obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := mem_inf_iff.1 hmem
    rcases isEmpty_or_nonempty (Iio x) with hIio | hIione
    · rcases isEmpty_or_nonempty (Ioi x) with hIoi | hIoine
      · refine ⟨univ, Or.inr rfl, mem_univ x, fun y _ ↦ ?_⟩
        have hyx : y = x := by
          rcases lt_trichotomy y x with hlt | rfl | hgt
          · exact absurd ⟨y, hlt⟩ (not_nonempty_iff.2 hIio)
          · rfl
          · exact absurd ⟨y, hgt⟩ (not_nonempty_iff.2 hIoi)
        exact hyx ▸ hxU
      · have hs₁u : s₁ = univ := by
          have : (⨅ b ∈ Iio x, 𝓟 (Ioi b)) = ⊤ :=
            iInf_eq_top.2 fun b ↦ iInf_eq_top.2 fun hb ↦ absurd ⟨b, hb⟩ (not_nonempty_iff.2 hIio)
          rw [this] at hs₁; exact mem_top.1 hs₁
        rw [iInf_subtype', mem_iInf_of_directed] at hs₂
        · obtain ⟨⟨b, hxb⟩, hb⟩ := hs₂
          obtain ⟨c, hxc, hcb⟩ := hdense_ord.dense x b hxb
          obtain ⟨d, hdI, hdD⟩ := hDdense.inter_open_nonempty (Ioo x b) isOpen_Ioo ⟨c, hxc, hcb⟩
          refine ⟨Iio d, Or.inl (Or.inl (Or.inr ⟨d, hdD, rfl⟩)), hdI.1, fun y hy ↦ ?_⟩
          exact hsub.symm ▸ ⟨hs₁u.symm ▸ mem_univ y, hb (hy.trans hdI.2)⟩
        · intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
          exact ⟨⟨min b₁ b₂, lt_min hb₁ hb₂⟩,
            principal_mono.2 (Iio_subset_Iio (min_le_left _ _)),
            principal_mono.2 (Iio_subset_Iio (min_le_right _ _))⟩
    · rcases isEmpty_or_nonempty (Ioi x) with hIoi | hIoine
      · have hs₂u : s₂ = univ := by
          have : (⨅ b ∈ Ioi x, 𝓟 (Iio b)) = ⊤ :=
            iInf_eq_top.2 fun b ↦ iInf_eq_top.2 fun hb ↦ absurd ⟨b, hb⟩ (not_nonempty_iff.2 hIoi)
          rw [this] at hs₂; exact mem_top.1 hs₂
        rw [iInf_subtype', mem_iInf_of_directed] at hs₁
        · obtain ⟨⟨a, hax⟩, ha⟩ := hs₁
          obtain ⟨c, hac, hcx⟩ := hdense_ord.dense a x hax
          obtain ⟨d, hdI, hdD⟩ := hDdense.inter_open_nonempty (Ioo a x) isOpen_Ioo ⟨c, hac, hcx⟩
          refine ⟨Ioi d, Or.inl (Or.inr ⟨d, hdD, rfl⟩), hdI.2, fun y hy ↦ ?_⟩
          exact hsub.symm ▸ ⟨ha (hdI.1.trans hy), hs₂u.symm ▸ mem_univ y⟩
        · intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
          exact ⟨⟨max b₁ b₂, max_lt hb₁ hb₂⟩,
            principal_mono.2 (Ioi_subset_Ioi (le_max_left _ _)),
            principal_mono.2 (Ioi_subset_Ioi (le_max_right _ _))⟩
      · rw [iInf_subtype', mem_iInf_of_directed] at hs₁
        · rw [iInf_subtype', mem_iInf_of_directed] at hs₂
          · obtain ⟨⟨a, hax⟩, ha⟩ := hs₁
            obtain ⟨⟨b, hxb⟩, hb⟩ := hs₂
            obtain ⟨c₁, hac₁, hc₁x⟩ := hdense_ord.dense a x hax
            obtain ⟨c₂, hxc₂, hc₂b⟩ := hdense_ord.dense x b hxb
            obtain ⟨d₁, hd₁I, hd₁D⟩ :=
              hDdense.inter_open_nonempty (Ioo a x) isOpen_Ioo ⟨c₁, hac₁, hc₁x⟩
            obtain ⟨d₂, hd₂I, hd₂D⟩ :=
              hDdense.inter_open_nonempty (Ioo x b) isOpen_Ioo ⟨c₂, hxc₂, hc₂b⟩
            refine ⟨Ioo d₁ d₂, Or.inl (Or.inl (Or.inl ⟨(d₁, d₂), ⟨hd₁D, hd₂D⟩, rfl⟩)),
              ⟨hd₁I.2, hd₂I.1⟩, fun y ⟨h1, h2⟩ ↦
                hsub.symm ▸ ⟨ha (hd₁I.1.trans h1), hb (h2.trans hd₂I.2)⟩⟩
          · intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
            exact ⟨⟨min b₁ b₂, lt_min hb₁ hb₂⟩,
              principal_mono.2 (Iio_subset_Iio (min_le_left _ _)),
              principal_mono.2 (Iio_subset_Iio (min_le_right _ _))⟩
        · intro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
          exact ⟨⟨max b₁ b₂, max_lt hb₁ hb₂⟩,
            principal_mono.2 (Ioi_subset_Ioi (le_max_left _ _)),
            principal_mono.2 (Ioi_subset_Ioi (le_max_right _ _))⟩
  exact hBbasis.secondCountableTopology hBcnt

end TopologyByExample
