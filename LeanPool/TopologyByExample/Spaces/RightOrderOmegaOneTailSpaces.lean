/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Operators.PointBlowUp
import LeanPool.TopologyByExample.Operators.Product
import LeanPool.TopologyByExample.Operators.ProductTransfers
import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
import LeanPool.TopologyByExample.Spaces.Circle
public import LeanPool.TopologyByExample.Spaces.CombSpace
public import LeanPool.TopologyByExample.Spaces.HalfDisc
public import LeanPool.TopologyByExample.Spaces.HewittStarIndiscreteLoop
import LeanPool.TopologyByExample.Spaces.IndiscretePair
public import LeanPool.TopologyByExample.Spaces.KhalimskyOmegaOne
public import LeanPool.TopologyByExample.Spaces.KirchSpace
public import LeanPool.TopologyByExample.Spaces.LongCircle
public import LeanPool.TopologyByExample.Spaces.NovakNotNormal
import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Spaces.OpenNatHewittStar
import LeanPool.TopologyByExample.Spaces.PosetTwoZeros
public import LeanPool.TopologyByExample.Spaces.SierpinskiCircle
import LeanPool.TopologyByExample.Theorems.HalfDiscArcs
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
import LeanPool.TopologyByExample.Theorems.Indiscrete
import LeanPool.TopologyByExample.Theorems.OnePointCompletelyNormal
import LeanPool.TopologyByExample.Theorems.PathToArc
public import LeanPool.TopologyByExample.Theorems.RightOrderOmegaOneTail

/-!
# Minimal `RightOrderOmegaOneTail` instantiations for Parcel 3A

This file instantiates `TopologyByExample.RightOrderOmegaOneTail` on 22 ZFC base spaces spanning
all combinations of `(T₀, completely normal, arc connected, locally connected, locally path
connected, locally arc connected, scattered)` needed to resolve every residual ultraconnected,
non-compact, countably metacompact combination in the 30-property study.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

private theorem hasIsolatedPoint_sum_unit {X : Type*} [TopologicalSpace X] :
    HasIsolatedPoint (X ⊕ Unit) := by
  refine ⟨Sum.inr (), isOpen_sum_iff.2 ⟨?_, ?_⟩⟩
  · have : (Sum.inl ⁻¹' ({Sum.inr ()} : Set (X ⊕ Unit))) = ∅ := by ext x; simp
    rw [this]; exact isOpen_empty
  · have : (Sum.inr ⁻¹' ({Sum.inr ()} : Set (X ⊕ Unit))) = univ := by ext u; simp
    rw [this]; exact isOpen_univ

private theorem cardinalityLessThanContinuum_of_countable {X : Type*} [Countable X] :
    CardinalityLessThanContinuum X :=
  Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum

private theorem pathPreconnectedSpace_of_preconnected_locallyPathConnected {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] [LocallyPathConnectedSpace X] :
    PathPreconnectedSpace X := by
  refine ⟨fun x y ↦ ?_⟩
  let C : Set X := pathComponent x
  have hCo : IsOpen C := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨V, hVnhds, hVpc, -⟩ :=
      (hasBasis_self.1 (LocallyPathConnectedSpace.path_connected_basis z)) univ Filter.univ_mem
    refine Filter.mem_of_superset hVnhds fun w hw ↦ ?_
    exact hz.trans (hVpc.joinedIn z (mem_of_mem_nhds hVnhds) w hw).joined
  have hCc : IsClosed C := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨V, hVnhds, hVpc, -⟩ :=
      (hasBasis_self.1 (LocallyPathConnectedSpace.path_connected_basis z)) univ Filter.univ_mem
    refine Filter.mem_of_superset hVnhds fun w hw hwC ↦ ?_
    exact hz (hwC.trans (hVpc.joinedIn w hw z (mem_of_mem_nhds hVnhds)).joined)
  have hCuniv : C = univ := IsClopen.eq_univ ⟨hCc, hCo⟩ ⟨x, Joined.refl x⟩
  change y ∈ C
  rw [hCuniv]
  exact mem_univ y

private theorem locallyPathConnectedSpace_of_locallyArcConnectedSpace {X : Type*}
    [TopologicalSpace X] [LocallyArcConnectedSpace X] : LocallyPathConnectedSpace X := by
  constructor
  intro x
  rw [hasBasis_self]
  intro S hS
  obtain ⟨U, hUS, hUo, hxU⟩ := mem_nhds_iff.1 hS
  obtain ⟨V, hVo, hxV, hVU, hVarc⟩ := LocallyArcConnectedSpace.exists_open x U hUo hxU
  refine ⟨V, hVo.mem_nhds hxV, ⟨x, hxV, fun y hy ↦ ?_⟩, hVU.trans hUS⟩
  by_cases hxy : x = y
  · subst hxy; exact JoinedIn.refl hxV
  · obtain ⟨p, -⟩ :=
      hVarc.exists_injective_path ⟨x, hxV⟩ ⟨y, hy⟩ (fun h ↦ hxy (congrArg Subtype.val h))
    exact ⟨p.map continuous_subtype_val, fun t ↦ (p t).property⟩

private theorem not_t0Space_sum_left {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : ¬T0Space X) : ¬T0Space (X ⊕ Y) := fun hT ↦
  h (t0Space_sum_iff.1 hT).1

private theorem not_completelyNormalSpace_sum_left {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : ¬CompletelyNormalSpace X) : ¬CompletelyNormalSpace (X ⊕ Y) :=
  fun hCN ↦ h (completelyNormalSpace_sum_iff.1 hCN).1

private theorem not_t0Space_prod_indiscrete {X : Type*} [TopologicalSpace X] [Nonempty X] :
    ¬T0Space (X × WithTopology Bool ⊤) := fun _ ↦
  IndiscreteTopology.not_t0Space (X := WithTopology Bool ⊤)
    (t0Space_prod_iff.1 ‹_›).2

private theorem not_completelyNormalSpace_prod_indiscrete {X : Type*} [TopologicalSpace X]
    (h : ¬CompletelyNormalSpace X) : ¬CompletelyNormalSpace (X × WithTopology Bool ⊤) := fun hCN ↦
  h (completelyNormalSpace_prod_iff_of_indiscreteTopology.1 hCN)

private theorem not_locallyConnectedSpace_prod_indiscrete {X : Type*} [TopologicalSpace X]
    [Nonempty X] (h : ¬LocallyConnectedSpace X) :
    ¬LocallyConnectedSpace (X × WithTopology Bool ⊤) := fun hLC ↦
  h (locallyConnectedSpace_prod_iff.1 hLC).1

private theorem not_locallyConnectedSpace_rat : ¬LocallyConnectedSpace ℚ := fun _ ↦ by
  have : DiscreteTopology ℚ := discreteTopology_of_locallyConnectedSpace
  have hopen : IsOpen ({(0 : ℚ)} : Set ℚ) := isOpen_discrete {0}
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen 0 rfl
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  let q : ℚ := 1 / ((n : ℚ) + 1)
  have hq0 : q ≠ 0 := div_ne_zero one_ne_zero hn_pos.ne'
  have hdist : dist q 0 < ε := by
    rw [Rat.dist_eq]
    have hposR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((q : ℚ) : ℝ) - ((0 : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by simp [q]
    rw [hcast, abs_of_pos (div_pos one_pos hposR), div_lt_iff₀ hposR]
    have h1 : (1 : ℝ) < ((n : ℝ) + 1) * ε := by
      have : (1 / ε : ℝ) < (n : ℝ) + 1 := lt_trans hn (by linarith)
      rwa [div_lt_iff₀ hε] at this
    linarith
  exact hq0 (hsub hdist)

private theorem not_scatteredSpace_rat : ¬ScatteredSpace ℚ := fun hS ↦ by
  have hpp : Preperfect (univ : Set ℚ) := fun q _ ↦ by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn_pos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    let r : ℚ := q + 1 / ((n : ℚ) + 1)
    refine ⟨r, ⟨hsub ?_, trivial⟩, fun h ↦ ?_⟩
    · rw [Metric.mem_ball, Rat.dist_eq]
      have hposR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcast : ((r : ℚ) : ℝ) - ((q : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by simp [r]
      rw [hcast, abs_of_pos (div_pos one_pos hposR), div_lt_iff₀ hposR]
      have h1 : (1 : ℝ) < ((n : ℝ) + 1) * ε := by
        have : (1 / ε : ℝ) < (n : ℝ) + 1 := lt_trans hn (by linarith)
        rwa [div_lt_iff₀ hε] at this
      linarith
    · have : (1 / ((n : ℚ) + 1) : ℚ) = 0 := by linarith [show r = q from h]
      exact (div_ne_zero one_ne_zero hn_pos.ne') this
  have hemp : (univ : Set ℚ) = ∅ := hS.eq_empty_of_preperfect univ hpp
  exact (Set.univ_nonempty (α := ℚ)).ne_empty hemp

private theorem circle_nontrivial : Nontrivial Circle :=
  ⟨⟨1, -1, by
    intro h
    have hv := congrArg (fun z : Circle ↦ (z : ℂ)) h
    norm_num at hv⟩⟩

/-- The circle has a closed point. -/
theorem circle_hasClosedPoint : HasClosedPoint Circle :=
  ⟨1, isClosed_singleton⟩

private theorem not_pathPreconnectedSpace_of_t2_countable {X : Type*} [TopologicalSpace X]
    [T2Space X] [Countable X] [Nontrivial X] : ¬PathPreconnectedSpace X := fun _ ↦ by
  have : ArcConnectedSpace X := arcConnectedSpace_of_t2_pathPreconnected
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨γ, hγ⟩ := ArcConnectedSpace.exists_injective_path x y hxy
  have hcard : Cardinal.mk (ULift unitInterval) ≤ Cardinal.mk X :=
    Cardinal.mk_le_of_injective (fun a b h ↦ ULift.ext (hγ h))
  have hcont : Cardinal.continuum = Cardinal.mk (ULift unitInterval) := by
    rw [Cardinal.mk_uLift, show Cardinal.mk unitInterval = Cardinal.continuum from
      Cardinal.mk_Icc_real zero_lt_one, Cardinal.lift_continuum]
  exact Cardinal.aleph0_lt_continuum.not_ge
    ((hcont.le.trans hcard).trans Cardinal.mk_le_aleph0)

private theorem totallyDisconnectedSpace_of_extremallyDisconnected_t2 {X : Type*}
    [TopologicalSpace X] [T2Space X] [ExtremallyDisconnected X] :
    TotallyDisconnectedSpace X := by
  refine ⟨fun s _ hs x hx y hy ↦ ?_⟩
  by_contra hxy
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := t2_separation hxy
  have hclU : IsClopen (closure U) := ⟨isClosed_closure, ExtremallyDisconnected.open_closure U hUo⟩
  have hsub : s ⊆ closure U ∪ (closure U)ᶜ := fun _ _ ↦ em _
  have hxs : (s ∩ closure U).Nonempty := ⟨x, hx, subset_closure hxU⟩
  have hmem := hs.subset_left_of_subset_union hclU.isOpen hclU.isClosed.isOpen_compl
    disjoint_compl_right hsub hxs hy
  exact (hUV.closure_left hVo).le_bot ⟨hmem, hyV⟩

/-! ## Section 1: T₀, completely normal (`1000000110`) -/

/-- `RightOrderOmegaOneTail` over `ℚ`. -/
abbrev OmegaOneTailRationals : Type := RightOrderOmegaOneTail ℚ

namespace OmegaOneTailRationals
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailRationals := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailRationals := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailRationals := inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailRationals := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailRationals := inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailRationals := inferInstance
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailRationals :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailRationals :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailRationals :=
  RightOrderOmegaOneTail.not_biconnectedSpace
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailRationals :=
  RightOrderOmegaOneTail.not_arcConnectedSpace_of_cardinalityLessThanContinuum
    cardinalityLessThanContinuum_of_countable
/-- Not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace OmegaOneTailRationals := fun h ↦
  not_locallyConnectedSpace_rat (RightOrderOmegaOneTail.locallyConnectedSpace_iff.1 h)
/-- Not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace OmegaOneTailRationals := fun h ↦
  not_scatteredSpace_rat (RightOrderOmegaOneTail.scatteredSpace_iff.1 h)
end OmegaOneTailRationals

/-- `RightOrderOmegaOneTail` over `ω₁`. -/
abbrev OmegaOneTailOmegaOne : Type := RightOrderOmegaOneTail OmegaOne

namespace OmegaOneTailOmegaOne
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailOmegaOne := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailOmegaOne := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailOmegaOne := inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailOmegaOne := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailOmegaOne := inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailOmegaOne := inferInstance
/-- Scattered. -/
theorem scatteredSpace : ScatteredSpace OmegaOneTailOmegaOne := by
  have : ScatteredSpace OmegaOne := OmegaOne.scatteredSpace
  exact inferInstance
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailOmegaOne :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailOmegaOne :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailOmegaOne :=
  RightOrderOmegaOneTail.not_biconnectedSpace
/-- Not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace OmegaOneTailOmegaOne := fun h ↦ by
  have : LocallyConnectedSpace OmegaOne := RightOrderOmegaOneTail.locallyConnectedSpace_iff.1 h
  have : DiscreteTopology OmegaOne := discreteTopology_of_locallyConnectedSpace
  obtain ⟨b, hb⟩ := OmegaOne.bddAbove_of_isClosed isClosed_univ (fun x _ ↦ isOpen_discrete {x})
  obtain ⟨y, hy⟩ := exists_gt b
  exact (hy.trans_le (hb (mem_univ y))).false
end OmegaOneTailOmegaOne

/-- `RightOrderOmegaOneTail` over the Bernstein connected set. -/
abbrev OmegaOneTailBernstein : Type := RightOrderOmegaOneTail BernsteinPlane.carrier

namespace OmegaOneTailBernstein
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailBernstein := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailBernstein := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailBernstein := inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailBernstein := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailBernstein := inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailBernstein := inferInstance
/-- Locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace OmegaOneTailBernstein := by
  have : LocallyConnectedSpace BernsteinPlane.carrier := BernsteinPlane.locallyConnectedSpace
  exact RightOrderOmegaOneTail.locallyConnectedSpace_iff.2 ‹_›
/-- Not locally path connected. -/
theorem not_locallyPathConnectedSpace : ¬LocallyPathConnectedSpace OmegaOneTailBernstein :=
  fun h ↦ by
    have : LocallyPathConnectedSpace BernsteinPlane.carrier :=
      RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.1 h
    have : PathPreconnectedSpace BernsteinPlane.carrier :=
      pathPreconnectedSpace_of_preconnected_locallyPathConnected
    have : TotallyPathDisconnectedSpace BernsteinPlane.carrier :=
      BernsteinPlane.totally_path_disconnected
    have : Subsingleton BernsteinPlane.carrier := TotallyPathDisconnectedSpace.subsingleton
    exact BernsteinPlane.not_sigmaCompactSpace inferInstance
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailBernstein := by
  have : TotallyPathDisconnectedSpace BernsteinPlane.carrier :=
    BernsteinPlane.totally_path_disconnected
  exact RightOrderOmegaOneTail.not_arcConnectedSpace_of_totallyPathDisconnectedSpace
/-- Not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace OmegaOneTailBernstein := fun h ↦ by
  have : ScatteredSpace BernsteinPlane.carrier := RightOrderOmegaOneTail.scatteredSpace_iff.1 h
  have : Subsingleton BernsteinPlane.carrier := subsingleton_of_preconnected_totallyDisconnected
  exact BernsteinPlane.not_sigmaCompactSpace inferInstance
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailBernstein :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailBernstein :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailBernstein :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailBernstein

/-- `RightOrderOmegaOneTail` over `Circle ⊕ Unit`. -/
abbrev OmegaOneTailCirclePlusPoint : Type := RightOrderOmegaOneTail (Circle ⊕ Unit)

namespace OmegaOneTailCirclePlusPoint
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailCirclePlusPoint := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailCirclePlusPoint := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailCirclePlusPoint := inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailCirclePlusPoint := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailCirclePlusPoint := by
  have : CompletelyNormalSpace (Circle ⊕ Unit) :=
    completelyNormalSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
  exact inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailCirclePlusPoint := inferInstance
/-- Locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace OmegaOneTailCirclePlusPoint := by
  have : LocallyArcConnectedSpace Circle := locallyArcConnectedSpace_circle
  have : LocallyPathConnectedSpace Circle :=
    locallyPathConnectedSpace_of_locallyArcConnectedSpace
  have : LocallyPathConnectedSpace (Circle ⊕ Unit) :=
    locallyPathConnectedSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
  exact RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.2 ‹_›
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailCirclePlusPoint :=
  RightOrderOmegaOneTail.not_arcConnectedSpace_of_hasIsolatedPoint hasIsolatedPoint_sum_unit
/-- Not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace OmegaOneTailCirclePlusPoint := fun h ↦ by
  have : ScatteredSpace (Circle ⊕ Unit) := RightOrderOmegaOneTail.scatteredSpace_iff.1 h
  have : ScatteredSpace Circle :=
    ScatteredSpace.of_injective (Sum.inl_injective (α := Circle) (β := Unit)) continuous_inl
  have : Subsingleton Circle := subsingleton_of_preconnected_totallyDisconnected
  exact Circle.not_finite inferInstance
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailCirclePlusPoint :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailCirclePlusPoint :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailCirclePlusPoint :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailCirclePlusPoint

/-- `RightOrderOmegaOneTail` over the comb space. -/
abbrev OmegaOneTailComb : Type := RightOrderOmegaOneTail CombSpace

namespace OmegaOneTailComb
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailComb := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailComb := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailComb := inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailComb := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailComb := inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailComb := inferInstance
/-- Arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OmegaOneTailComb := by
  have : ArcConnectedSpace CombSpace := arcConnectedSpace_of_t2_pathPreconnected
  exact inferInstance
/-- Not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace OmegaOneTailComb := fun h ↦
  CombSpace.not_locallyConnectedSpace (RightOrderOmegaOneTail.locallyConnectedSpace_iff.1 h)
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailComb :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailComb :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailComb :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailComb

/-- `RightOrderOmegaOneTail` over the long circle. -/
abbrev OmegaOneTailLongCircle : Type := RightOrderOmegaOneTail (OnePoint OpenLongRay)

namespace OmegaOneTailLongCircle
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailLongCircle := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailLongCircle := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailLongCircle := inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailLongCircle := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailLongCircle := by
  have : CompletelyNormalSpace (OnePoint OpenLongRay) := completelyNormalSpace_onePoint
  exact inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailLongCircle := inferInstance
/-- Arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OmegaOneTailLongCircle := by
  have : PathPreconnectedSpace (OnePoint OpenLongRay) := LongCircle.pathPreconnectedSpace
  have : ArcConnectedSpace (OnePoint OpenLongRay) := arcConnectedSpace_of_t2_pathPreconnected
  exact inferInstance
/-- Locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace OmegaOneTailLongCircle := by
  have : LocallyConnectedSpace (OnePoint OpenLongRay) := LongCircle.locallyConnectedSpace
  exact RightOrderOmegaOneTail.locallyConnectedSpace_iff.2 ‹_›
/-- Not locally path connected. -/
theorem not_locallyPathConnectedSpace : ¬LocallyPathConnectedSpace OmegaOneTailLongCircle :=
  fun h ↦ LongCircle.not_locallyPathConnectedSpace
    (RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.1 h)
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailLongCircle :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailLongCircle :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailLongCircle :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailLongCircle

/-- `RightOrderOmegaOneTail` over the Sierpiński circle. -/
abbrev OmegaOneTailSierpinskiCircle : Type := RightOrderOmegaOneTail SierpinskiCircle

namespace OmegaOneTailSierpinskiCircle
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailSierpinskiCircle := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailSierpinskiCircle := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailSierpinskiCircle := by
  have : T0Space SierpinskiCircle := SierpinskiCircle.t0Space
  exact inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailSierpinskiCircle := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailSierpinskiCircle := by
  have : CompletelyNormalSpace SierpinskiCircle := SierpinskiCircle.completelyNormalSpace
  exact inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailSierpinskiCircle := inferInstance
/-- Arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OmegaOneTailSierpinskiCircle := by
  have : ArcConnectedSpace SierpinskiCircle := SierpinskiCircle.arcConnectedSpace
  exact inferInstance
/-- Locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace OmegaOneTailSierpinskiCircle := by
  have : LocallyPathConnectedSpace SierpinskiCircle := SierpinskiCircle.locallyPathConnectedSpace
  exact RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.2 ‹_›
/-- Not locally arc connected. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace OmegaOneTailSierpinskiCircle :=
  RightOrderOmegaOneTail.not_locallyArcConnectedSpace_of_not
    SierpinskiCircle.not_locallyArcConnectedSpace
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailSierpinskiCircle :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailSierpinskiCircle :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailSierpinskiCircle :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailSierpinskiCircle

/-- `RightOrderOmegaOneTail` over the unit circle. -/
abbrev OmegaOneTailCircle : Type := RightOrderOmegaOneTail Circle

namespace OmegaOneTailCircle
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailCircle := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailCircle := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailCircle := inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailCircle := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailCircle := inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailCircle := inferInstance
/-- Arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OmegaOneTailCircle := by
  have : Nontrivial Circle := circle_nontrivial
  have : ArcConnectedSpace Circle := arcConnectedSpace_circle
  exact inferInstance
/-- Locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace OmegaOneTailCircle := by
  have : Nontrivial Circle := circle_nontrivial
  have : ArcConnectedSpace Circle := arcConnectedSpace_circle
  have : LocallyArcConnectedSpace Circle := locallyArcConnectedSpace_circle
  exact inferInstance
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailCircle :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailCircle :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailCircle :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailCircle

/-! ## Section 2: Non-T₀, completely normal (`0000000110`) -/

/-- `RightOrderOmegaOneTail` over `ℚ × IndiscretePair`. -/
abbrev OmegaOneTailRationalsIndiscrete : Type :=
  RightOrderOmegaOneTail (ℚ × WithTopology Bool ⊤)

namespace OmegaOneTailRationalsIndiscrete
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailRationalsIndiscrete := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailRationalsIndiscrete := inferInstance
/-- Not T₀. -/
theorem not_t0Space : ¬T0Space OmegaOneTailRationalsIndiscrete := fun h ↦
  not_t0Space_prod_indiscrete (RightOrderOmegaOneTail.t0Space_iff.1 h)
/-- Not regular. -/
theorem not_regularSpace : ¬RegularSpace OmegaOneTailRationalsIndiscrete :=
  RightOrderOmegaOneTail.not_regularSpace
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailRationalsIndiscrete := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailRationalsIndiscrete := by
  have : CompletelyNormalSpace (ℚ × WithTopology Bool ⊤) :=
    completelyNormalSpace_prod_iff_of_indiscreteTopology.2 inferInstance
  exact inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailRationalsIndiscrete :=
  inferInstance
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailRationalsIndiscrete :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailRationalsIndiscrete :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailRationalsIndiscrete :=
  RightOrderOmegaOneTail.not_biconnectedSpace
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailRationalsIndiscrete :=
  RightOrderOmegaOneTail.not_arcConnectedSpace_of_cardinalityLessThanContinuum
    cardinalityLessThanContinuum_of_countable
/-- Not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace OmegaOneTailRationalsIndiscrete :=
  fun h ↦ not_locallyConnectedSpace_prod_indiscrete not_locallyConnectedSpace_rat
    (RightOrderOmegaOneTail.locallyConnectedSpace_iff.1 h)
end OmegaOneTailRationalsIndiscrete

/-- `RightOrderOmegaOneTail` over `(Bernstein × IndiscretePair) ⊕ Unit`. -/
abbrev OmegaOneTailBernsteinIndiscrete : Type :=
  RightOrderOmegaOneTail ((BernsteinPlane.carrier × WithTopology Bool ⊤) ⊕ Unit)

namespace OmegaOneTailBernsteinIndiscrete
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailBernsteinIndiscrete := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailBernsteinIndiscrete := inferInstance
/-- Not T₀. -/
theorem not_t0Space : ¬T0Space OmegaOneTailBernsteinIndiscrete := fun h ↦
  not_t0Space_sum_left not_t0Space_prod_indiscrete (RightOrderOmegaOneTail.t0Space_iff.1 h)
/-- Not regular. -/
theorem not_regularSpace : ¬RegularSpace OmegaOneTailBernsteinIndiscrete :=
  RightOrderOmegaOneTail.not_regularSpace
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailBernsteinIndiscrete := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailBernsteinIndiscrete := by
  have : CompletelyNormalSpace (BernsteinPlane.carrier × WithTopology Bool ⊤) :=
    completelyNormalSpace_prod_iff_of_indiscreteTopology.2 inferInstance
  have : CompletelyNormalSpace ((BernsteinPlane.carrier × WithTopology Bool ⊤) ⊕ Unit) :=
    completelyNormalSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
  exact inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailBernsteinIndiscrete :=
  inferInstance
/-- Locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace OmegaOneTailBernsteinIndiscrete := by
  have : LocallyConnectedSpace BernsteinPlane.carrier := BernsteinPlane.locallyConnectedSpace
  have : LocallyConnectedSpace (BernsteinPlane.carrier × WithTopology Bool ⊤) :=
    locallyConnectedSpace_prod_iff.2 ⟨inferInstance, inferInstance⟩
  have : LocallyConnectedSpace ((BernsteinPlane.carrier × WithTopology Bool ⊤) ⊕ Unit) :=
    locallyConnectedSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
  exact RightOrderOmegaOneTail.locallyConnectedSpace_iff.2 ‹_›
/-- Not locally path connected. -/
theorem not_locallyPathConnectedSpace :
    ¬LocallyPathConnectedSpace OmegaOneTailBernsteinIndiscrete := fun h ↦ by
  have : LocallyPathConnectedSpace BernsteinPlane.carrier :=
    (locallyPathConnectedSpace_prod_iff.1
      (locallyPathConnectedSpace_sum_iff.1
        (RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.1 h)).1).1
  have : PathPreconnectedSpace BernsteinPlane.carrier :=
    pathPreconnectedSpace_of_preconnected_locallyPathConnected
  have : TotallyPathDisconnectedSpace BernsteinPlane.carrier :=
    BernsteinPlane.totally_path_disconnected
  have : Subsingleton BernsteinPlane.carrier := TotallyPathDisconnectedSpace.subsingleton
  exact BernsteinPlane.not_sigmaCompactSpace inferInstance
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailBernsteinIndiscrete :=
  RightOrderOmegaOneTail.not_arcConnectedSpace_of_hasIsolatedPoint hasIsolatedPoint_sum_unit
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailBernsteinIndiscrete :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailBernsteinIndiscrete :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailBernsteinIndiscrete :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailBernsteinIndiscrete

/-- `RightOrderOmegaOneTail` over `IndiscretePair`. -/
abbrev OmegaOneTailIndiscretePair : Type := RightOrderOmegaOneTail (WithTopology Bool ⊤)

namespace OmegaOneTailIndiscretePair
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailIndiscretePair := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailIndiscretePair := inferInstance
/-- Not T₀. -/
theorem not_t0Space : ¬T0Space OmegaOneTailIndiscretePair := fun h ↦
  IndiscreteTopology.not_t0Space (X := WithTopology Bool ⊤)
    (RightOrderOmegaOneTail.t0Space_iff.1 h)
/-- Not regular. -/
theorem not_regularSpace : ¬RegularSpace OmegaOneTailIndiscretePair :=
  RightOrderOmegaOneTail.not_regularSpace
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailIndiscretePair := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailIndiscretePair := inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailIndiscretePair := inferInstance
/-- Locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace OmegaOneTailIndiscretePair :=
  RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.2 inferInstance
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailIndiscretePair :=
  RightOrderOmegaOneTail.not_arcConnectedSpace_of_cardinalityLessThanContinuum
    cardinalityLessThanContinuum_of_countable
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailIndiscretePair :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailIndiscretePair :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailIndiscretePair :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailIndiscretePair

/-- `RightOrderOmegaOneTail` over `IndiscreteLoopBlowUp Circle`. -/
abbrev OmegaOneTailIndiscreteLoopCircle : Type :=
  letI : HasClosedPoint Circle := circle_hasClosedPoint
  RightOrderOmegaOneTail (IndiscreteLoopBlowUp Circle)

namespace OmegaOneTailIndiscreteLoopCircle
private local instance : HasClosedPoint Circle := circle_hasClosedPoint

/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailIndiscreteLoopCircle := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailIndiscreteLoopCircle := inferInstance
/-- Not T₀. -/
theorem not_t0Space : ¬T0Space OmegaOneTailIndiscreteLoopCircle := fun h ↦
  IndiscreteLoopBlowUp.not_t0Space (X := Circle) (RightOrderOmegaOneTail.t0Space_iff.1 h)
/-- Not regular. -/
theorem not_regularSpace : ¬RegularSpace OmegaOneTailIndiscreteLoopCircle :=
  RightOrderOmegaOneTail.not_regularSpace
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailIndiscreteLoopCircle := inferInstance
/-- Completely normal. -/
theorem completelyNormalSpace : CompletelyNormalSpace OmegaOneTailIndiscreteLoopCircle := by
  have : CompletelyNormalSpace (IndiscreteLoopBlowUp Circle) :=
    IndiscreteLoopBlowUp.completelyNormalSpace_iff.2 inferInstance
  exact inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailIndiscreteLoopCircle :=
  inferInstance
/-- Arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OmegaOneTailIndiscreteLoopCircle := by
  have : ArcConnectedSpace Circle := arcConnectedSpace_circle
  have : ArcConnectedSpace (IndiscreteLoopBlowUp Circle) :=
    IndiscreteLoopBlowUp.arcConnectedSpace_iff.2 inferInstance
  have : Nontrivial (IndiscreteLoopBlowUp Circle) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact IndiscreteLoopBlowUp.not_t0Space (X := Circle) inferInstance
  exact inferInstance
/-- Locally path connected. -/
theorem locallyPathConnectedSpace :
    LocallyPathConnectedSpace OmegaOneTailIndiscreteLoopCircle := by
  have : LocallyArcConnectedSpace Circle := locallyArcConnectedSpace_circle
  have : LocallyPathConnectedSpace Circle :=
    locallyPathConnectedSpace_of_locallyArcConnectedSpace
  have : LocallyPathConnectedSpace (IndiscreteLoopBlowUp Circle) :=
    IndiscreteLoopBlowUp.locallyPathConnectedSpace_iff.2 inferInstance
  exact RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.2 ‹_›
/-- Not locally arc connected. -/
theorem not_locallyArcConnectedSpace :
    ¬LocallyArcConnectedSpace OmegaOneTailIndiscreteLoopCircle :=
  RightOrderOmegaOneTail.not_locallyArcConnectedSpace_of_not
    (IndiscreteLoopBlowUp.not_locallyArcConnectedSpace (X := Circle))
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailIndiscreteLoopCircle :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailIndiscreteLoopCircle :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailIndiscreteLoopCircle :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailIndiscreteLoopCircle

/-! ## Section 3: T₀, non-completely-normal (`1000000100`) -/

/-- `RightOrderOmegaOneTail` over the Novák space. -/
abbrev OmegaOneTailNovak : Type := RightOrderOmegaOneTail NovakSpace.Carrier

namespace OmegaOneTailNovak
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailNovak := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailNovak := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailNovak := inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailNovak := inferInstance
/-- Not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace OmegaOneTailNovak := fun h ↦
  NovakSpace.not_completelyNormalSpace (RightOrderOmegaOneTail.completelyNormalSpace_iff.1 h)
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailNovak := inferInstance
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailNovak :=
  RightOrderOmegaOneTail.not_arcConnectedSpace_of_hasIsolatedPoint NovakSpace.hasIsolatedPoint
/-- Not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace OmegaOneTailNovak := fun h ↦ by
  have : LocallyConnectedSpace NovakSpace.Carrier :=
    RightOrderOmegaOneTail.locallyConnectedSpace_iff.1 h
  have : ExtremallyDisconnected NovakSpace.Carrier := NovakSpace.extremallyDisconnected
  have : TotallyDisconnectedSpace NovakSpace.Carrier :=
    totallyDisconnectedSpace_of_extremallyDisconnected_t2
  have : DiscreteTopology NovakSpace.Carrier := discreteTopology_of_locallyConnectedSpace
  exact NovakSpace.not_completelyNormalSpace inferInstance
/-- Not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace OmegaOneTailNovak := fun h ↦
  NovakSpace.not_scatteredSpace (RightOrderOmegaOneTail.scatteredSpace_iff.1 h)
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailNovak :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailNovak :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailNovak :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailNovak

/-- `RightOrderOmegaOneTail` over the Kirch space. -/
abbrev OmegaOneTailKirch : Type := RightOrderOmegaOneTail KirchSpace

namespace OmegaOneTailKirch
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailKirch := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailKirch := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailKirch := inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailKirch := inferInstance
/-- Not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace OmegaOneTailKirch := fun h ↦ by
  have : CompletelyNormalSpace KirchSpace :=
    RightOrderOmegaOneTail.completelyNormalSpace_iff.1 h
  exact KirchSpace.not_t25Space inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailKirch := inferInstance
/-- Locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace OmegaOneTailKirch :=
  RightOrderOmegaOneTail.locallyConnectedSpace_iff.2 KirchSpace.instLocallyConnectedSpace
/-- Not locally path connected. -/
theorem not_locallyPathConnectedSpace : ¬LocallyPathConnectedSpace OmegaOneTailKirch := fun h ↦ by
  have : LocallyPathConnectedSpace KirchSpace :=
    RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.1 h
  have : Nontrivial KirchSpace := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact KirchSpace.not_t25Space inferInstance
  exact not_pathPreconnectedSpace_of_t2_countable (X := KirchSpace)
    pathPreconnectedSpace_of_preconnected_locallyPathConnected
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailKirch :=
  RightOrderOmegaOneTail.not_arcConnectedSpace_of_cardinalityLessThanContinuum
    cardinalityLessThanContinuum_of_countable
/-- Not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace OmegaOneTailKirch := fun h ↦ by
  have : ScatteredSpace KirchSpace := RightOrderOmegaOneTail.scatteredSpace_iff.1 h
  have : Subsingleton KirchSpace := subsingleton_of_preconnected_totallyDisconnected
  exact KirchSpace.not_t25Space inferInstance
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailKirch :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailKirch :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailKirch :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailKirch

/-- `RightOrderOmegaOneTail` over the Khalimsky `ω₁` space. -/
abbrev OmegaOneTailKhalimskyOmegaOne : Type := RightOrderOmegaOneTail KhalimskyOmegaOne

namespace OmegaOneTailKhalimskyOmegaOne
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailKhalimskyOmegaOne := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailKhalimskyOmegaOne := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailKhalimskyOmegaOne := by
  have : ScatteredSpace KhalimskyOmegaOne := KhalimskyOmegaOne.scatteredSpace
  have : T0Space KhalimskyOmegaOne := inferInstance
  exact inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailKhalimskyOmegaOne := inferInstance
/-- Not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace OmegaOneTailKhalimskyOmegaOne :=
  fun h ↦ KhalimskyOmegaOne.not_normalSpace
    (RightOrderOmegaOneTail.completelyNormalSpace_iff.1 h).toNormalSpace
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailKhalimskyOmegaOne :=
  inferInstance
/-- Scattered. -/
theorem scatteredSpace : ScatteredSpace OmegaOneTailKhalimskyOmegaOne := by
  have : ScatteredSpace KhalimskyOmegaOne := KhalimskyOmegaOne.scatteredSpace
  exact inferInstance
/-- Locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace OmegaOneTailKhalimskyOmegaOne :=
  RightOrderOmegaOneTail.locallyConnectedSpace_iff.2 KhalimskyOmegaOne.locallyConnectedSpace
/-- Not locally path connected. -/
theorem not_locallyPathConnectedSpace :
    ¬LocallyPathConnectedSpace OmegaOneTailKhalimskyOmegaOne := fun h ↦ by
  have : LocallyPathConnectedSpace KhalimskyOmegaOne :=
    RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.1 h
  have : PreconnectedSpace KhalimskyOmegaOne := KhalimskyOmegaOne.preconnectedSpace
  exact KhalimskyOmegaOne.not_pathPreconnectedSpace
    pathPreconnectedSpace_of_preconnected_locallyPathConnected
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailKhalimskyOmegaOne :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailKhalimskyOmegaOne :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailKhalimskyOmegaOne :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailKhalimskyOmegaOne

/-- `RightOrderOmegaOneTail` over `HalfDisc ⊕ Unit`. -/
abbrev OmegaOneTailHalfDiscPlusPoint : Type := RightOrderOmegaOneTail (HalfDisc ⊕ Unit)

namespace OmegaOneTailHalfDiscPlusPoint
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailHalfDiscPlusPoint := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailHalfDiscPlusPoint := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailHalfDiscPlusPoint := inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailHalfDiscPlusPoint := inferInstance
/-- Not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace OmegaOneTailHalfDiscPlusPoint :=
  fun h ↦ by
    have : CompletelyNormalSpace HalfDisc :=
      (completelyNormalSpace_sum_iff.1
        (RightOrderOmegaOneTail.completelyNormalSpace_iff.1 h)).1
    exact HalfDisc.not_semiregularSpace inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailHalfDiscPlusPoint :=
  inferInstance
/-- Locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace OmegaOneTailHalfDiscPlusPoint := by
  have : LocallyArcConnectedSpace HalfDisc := HalfDisc.locallyArcConnectedSpace
  have : LocallyPathConnectedSpace HalfDisc :=
    locallyPathConnectedSpace_of_locallyArcConnectedSpace
  have : LocallyPathConnectedSpace (HalfDisc ⊕ Unit) :=
    locallyPathConnectedSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
  exact RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.2 ‹_›
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailHalfDiscPlusPoint :=
  RightOrderOmegaOneTail.not_arcConnectedSpace_of_hasIsolatedPoint hasIsolatedPoint_sum_unit
/-- Not scattered. -/
theorem not_scatteredSpace : ¬ScatteredSpace OmegaOneTailHalfDiscPlusPoint := fun h ↦ by
  have : ScatteredSpace (HalfDisc ⊕ Unit) := RightOrderOmegaOneTail.scatteredSpace_iff.1 h
  have : ScatteredSpace HalfDisc :=
    ScatteredSpace.of_injective (Sum.inl_injective (α := HalfDisc) (β := Unit)) continuous_inl
  have : PathPreconnectedSpace HalfDisc := HalfDisc.pathPreconnectedSpace
  have : Subsingleton HalfDisc := subsingleton_of_preconnected_totallyDisconnected
  exact HalfDisc.not_semiregularSpace inferInstance
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailHalfDiscPlusPoint :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailHalfDiscPlusPoint :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailHalfDiscPlusPoint :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailHalfDiscPlusPoint

/-- `RightOrderOmegaOneTail` over `OpenNatHewittStar`. -/
abbrev OmegaOneTailOpenNatHewittStar : Type := RightOrderOmegaOneTail OpenNatHewittStar

namespace OmegaOneTailOpenNatHewittStar
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailOpenNatHewittStar := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailOpenNatHewittStar := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailOpenNatHewittStar := by
  have : T0Space OpenNatHewittStar := OpenNatHewittStar.t0Space
  exact inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailOpenNatHewittStar := inferInstance
/-- Not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace OmegaOneTailOpenNatHewittStar :=
  fun h ↦ OpenNatHewittStar.not_completelyNormalSpace
    (RightOrderOmegaOneTail.completelyNormalSpace_iff.1 h)
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailOpenNatHewittStar :=
  inferInstance
/-- Arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OmegaOneTailOpenNatHewittStar := by
  have : ArcConnectedSpace OpenNatHewittStar := OpenNatHewittStar.arcConnectedSpace
  exact inferInstance
/-- Locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace OmegaOneTailOpenNatHewittStar :=
  RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.2
    OpenNatHewittStar.locallyPathConnectedSpace
/-- Not locally arc connected. -/
theorem not_locallyArcConnectedSpace : ¬LocallyArcConnectedSpace OmegaOneTailOpenNatHewittStar :=
  RightOrderOmegaOneTail.not_locallyArcConnectedSpace_of_not
    OpenNatHewittStar.not_locallyArcConnectedSpace
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailOpenNatHewittStar :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailOpenNatHewittStar :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailOpenNatHewittStar :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailOpenNatHewittStar

/-- `RightOrderOmegaOneTail` over the half-disc topology. -/
abbrev OmegaOneTailHalfDisc : Type := RightOrderOmegaOneTail HalfDisc

namespace OmegaOneTailHalfDisc
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailHalfDisc := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailHalfDisc := inferInstance
/-- T₀. -/
theorem t0Space : T0Space OmegaOneTailHalfDisc := inferInstance
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailHalfDisc := inferInstance
/-- Not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace OmegaOneTailHalfDisc := fun h ↦ by
  have : CompletelyNormalSpace HalfDisc :=
    RightOrderOmegaOneTail.completelyNormalSpace_iff.1 h
  exact HalfDisc.not_semiregularSpace inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailHalfDisc := inferInstance
/-- Arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OmegaOneTailHalfDisc := by
  have : PathPreconnectedSpace HalfDisc := HalfDisc.pathPreconnectedSpace
  have : ArcConnectedSpace HalfDisc := arcConnectedSpace_of_t2_pathPreconnected
  have : Nontrivial HalfDisc := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact HalfDisc.not_semiregularSpace inferInstance
  exact inferInstance
/-- Locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace OmegaOneTailHalfDisc := by
  have : PathPreconnectedSpace HalfDisc := HalfDisc.pathPreconnectedSpace
  have : ArcConnectedSpace HalfDisc := arcConnectedSpace_of_t2_pathPreconnected
  have : LocallyArcConnectedSpace HalfDisc := HalfDisc.locallyArcConnectedSpace
  have : Nontrivial HalfDisc := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact HalfDisc.not_semiregularSpace inferInstance
  exact inferInstance
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailHalfDisc :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailHalfDisc :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailHalfDisc :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailHalfDisc

/-! ## Section 4: Non-T₀, non-completely-normal (`0000000100`) -/

/-- `RightOrderOmegaOneTail` over `(NovakSpace × IndiscretePair) ⊕ Unit`. -/
abbrev OmegaOneTailNovakIndiscrete : Type :=
  RightOrderOmegaOneTail ((NovakSpace.Carrier × WithTopology Bool ⊤) ⊕ Unit)

namespace OmegaOneTailNovakIndiscrete
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailNovakIndiscrete := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailNovakIndiscrete := inferInstance
/-- Not T₀. -/
theorem not_t0Space : ¬T0Space OmegaOneTailNovakIndiscrete := fun h ↦
  not_t0Space_sum_left not_t0Space_prod_indiscrete (RightOrderOmegaOneTail.t0Space_iff.1 h)
/-- Not regular. -/
theorem not_regularSpace : ¬RegularSpace OmegaOneTailNovakIndiscrete :=
  RightOrderOmegaOneTail.not_regularSpace
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailNovakIndiscrete := inferInstance
/-- Not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace OmegaOneTailNovakIndiscrete :=
  fun h ↦ not_completelyNormalSpace_sum_left
    (not_completelyNormalSpace_prod_indiscrete NovakSpace.not_completelyNormalSpace)
    (RightOrderOmegaOneTail.completelyNormalSpace_iff.1 h)
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailNovakIndiscrete := inferInstance
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailNovakIndiscrete :=
  RightOrderOmegaOneTail.not_arcConnectedSpace_of_hasIsolatedPoint hasIsolatedPoint_sum_unit
/-- Not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace OmegaOneTailNovakIndiscrete :=
  fun h ↦ by
    have : LocallyConnectedSpace NovakSpace.Carrier :=
      (locallyConnectedSpace_prod_iff.1
        (locallyConnectedSpace_sum_iff.1
          (RightOrderOmegaOneTail.locallyConnectedSpace_iff.1 h)).1).1
    have : ExtremallyDisconnected NovakSpace.Carrier := NovakSpace.extremallyDisconnected
    have : TotallyDisconnectedSpace NovakSpace.Carrier :=
      totallyDisconnectedSpace_of_extremallyDisconnected_t2
    have : DiscreteTopology NovakSpace.Carrier := discreteTopology_of_locallyConnectedSpace
    exact NovakSpace.not_completelyNormalSpace inferInstance
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailNovakIndiscrete :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailNovakIndiscrete :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailNovakIndiscrete :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailNovakIndiscrete

/-- `RightOrderOmegaOneTail` over `(KirchSpace × IndiscretePair) ⊕ Unit`. -/
abbrev OmegaOneTailKirchIndiscrete : Type :=
  RightOrderOmegaOneTail ((KirchSpace × WithTopology Bool ⊤) ⊕ Unit)

namespace OmegaOneTailKirchIndiscrete
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailKirchIndiscrete := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailKirchIndiscrete := inferInstance
/-- Not T₀. -/
theorem not_t0Space : ¬T0Space OmegaOneTailKirchIndiscrete := fun h ↦
  not_t0Space_sum_left not_t0Space_prod_indiscrete (RightOrderOmegaOneTail.t0Space_iff.1 h)
/-- Not regular. -/
theorem not_regularSpace : ¬RegularSpace OmegaOneTailKirchIndiscrete :=
  RightOrderOmegaOneTail.not_regularSpace
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailKirchIndiscrete := inferInstance
/-- Not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace OmegaOneTailKirchIndiscrete :=
  fun h ↦ by
    have : CompletelyNormalSpace KirchSpace :=
      completelyNormalSpace_prod_iff_of_indiscreteTopology.1
        (completelyNormalSpace_sum_iff.1
          (RightOrderOmegaOneTail.completelyNormalSpace_iff.1 h)).1
    exact KirchSpace.not_t25Space inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailKirchIndiscrete := inferInstance
/-- Locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace OmegaOneTailKirchIndiscrete := by
  have : LocallyConnectedSpace KirchSpace := KirchSpace.instLocallyConnectedSpace
  have : LocallyConnectedSpace (KirchSpace × WithTopology Bool ⊤) :=
    locallyConnectedSpace_prod_iff.2 ⟨inferInstance, inferInstance⟩
  have : LocallyConnectedSpace ((KirchSpace × WithTopology Bool ⊤) ⊕ Unit) :=
    locallyConnectedSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
  exact RightOrderOmegaOneTail.locallyConnectedSpace_iff.2 ‹_›
/-- Not locally path connected. -/
theorem not_locallyPathConnectedSpace : ¬LocallyPathConnectedSpace OmegaOneTailKirchIndiscrete :=
  fun h ↦ by
    have : LocallyPathConnectedSpace KirchSpace :=
      (locallyPathConnectedSpace_prod_iff.1
        (locallyPathConnectedSpace_sum_iff.1
          (RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.1 h)).1).1
    have : Nontrivial KirchSpace := by
      by_contra hnt
      rw [not_nontrivial_iff_subsingleton] at hnt
      exact KirchSpace.not_t25Space inferInstance
    exact not_pathPreconnectedSpace_of_t2_countable (X := KirchSpace)
      pathPreconnectedSpace_of_preconnected_locallyPathConnected
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailKirchIndiscrete :=
  RightOrderOmegaOneTail.not_arcConnectedSpace_of_hasIsolatedPoint hasIsolatedPoint_sum_unit
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailKirchIndiscrete :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailKirchIndiscrete :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailKirchIndiscrete :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailKirchIndiscrete

/-- `RightOrderOmegaOneTail` over `PosetTwoZeros × IndiscretePair`. -/
abbrev OmegaOneTailPosetIndiscrete : Type :=
  RightOrderOmegaOneTail (PosetTwoZeros × WithTopology Bool ⊤)

namespace OmegaOneTailPosetIndiscrete
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailPosetIndiscrete := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailPosetIndiscrete := inferInstance
/-- Not T₀. -/
theorem not_t0Space : ¬T0Space OmegaOneTailPosetIndiscrete := fun h ↦
  not_t0Space_prod_indiscrete (RightOrderOmegaOneTail.t0Space_iff.1 h)
/-- Not regular. -/
theorem not_regularSpace : ¬RegularSpace OmegaOneTailPosetIndiscrete :=
  RightOrderOmegaOneTail.not_regularSpace
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailPosetIndiscrete := inferInstance
/-- Not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace OmegaOneTailPosetIndiscrete :=
  fun h ↦ not_completelyNormalSpace_prod_indiscrete PosetTwoZeros.not_completelyNormalSpace
    (RightOrderOmegaOneTail.completelyNormalSpace_iff.1 h)
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailPosetIndiscrete := inferInstance
/-- Locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace OmegaOneTailPosetIndiscrete := by
  have : LocallyPathConnectedSpace PosetTwoZeros :=
    locallyPathConnectedSpace_of_forall_specializes (PosetTwoZeros.frac 0) fun x ↦
      Topology.IsUpperSet.specializes_iff_le.2 (PosetTwoZeros.le_frac_zero x)
  have : LocallyPathConnectedSpace (PosetTwoZeros × WithTopology Bool ⊤) :=
    locallyPathConnectedSpace_prod_iff.2 ⟨inferInstance, inferInstance⟩
  exact RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.2 ‹_›
/-- Not arc connected. -/
theorem not_arcConnectedSpace : ¬ArcConnectedSpace OmegaOneTailPosetIndiscrete :=
  RightOrderOmegaOneTail.not_arcConnectedSpace_of_cardinalityLessThanContinuum
    cardinalityLessThanContinuum_of_countable
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailPosetIndiscrete :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailPosetIndiscrete :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailPosetIndiscrete :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailPosetIndiscrete

/-- `RightOrderOmegaOneTail` over `HewittStarIndiscreteLoop`. -/
abbrev OmegaOneTailHewittStarIndiscreteLoop : Type :=
  RightOrderOmegaOneTail HewittStarIndiscreteLoop

namespace OmegaOneTailHewittStarIndiscreteLoop
/-- Nonempty. -/
theorem nonempty : Nonempty OmegaOneTailHewittStarIndiscreteLoop := inferInstance
/-- Nontrivial. -/
theorem nontrivial : Nontrivial OmegaOneTailHewittStarIndiscreteLoop := inferInstance
/-- Not T₀. -/
theorem not_t0Space : ¬T0Space OmegaOneTailHewittStarIndiscreteLoop := fun h ↦
  HewittStarIndiscreteLoop.not_t0Space (RightOrderOmegaOneTail.t0Space_iff.1 h)
/-- Not regular. -/
theorem not_regularSpace : ¬RegularSpace OmegaOneTailHewittStarIndiscreteLoop :=
  RightOrderOmegaOneTail.not_regularSpace
/-- Ultraconnected. -/
theorem ultraconnectedSpace : UltraconnectedSpace OmegaOneTailHewittStarIndiscreteLoop :=
  inferInstance
/-- Not completely normal. -/
theorem not_completelyNormalSpace :
    ¬CompletelyNormalSpace OmegaOneTailHewittStarIndiscreteLoop := fun h ↦ by
  have : CompletelyNormalSpace HewittStarIndiscreteLoop :=
    RightOrderOmegaOneTail.completelyNormalSpace_iff.1 h
  have : RegularSpace HewittStarIndiscreteLoop := HewittStarIndiscreteLoop.regularSpace
  exact HewittStarIndiscreteLoop.not_completelyRegularSpace inferInstance
/-- Countably compact. -/
theorem countablyCompactSpace : CountablyCompactSpace OmegaOneTailHewittStarIndiscreteLoop :=
  inferInstance
/-- Arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace OmegaOneTailHewittStarIndiscreteLoop := by
  have : ArcConnectedSpace HewittStarIndiscreteLoop := HewittStarIndiscreteLoop.arcConnectedSpace
  exact inferInstance
/-- Locally path connected. -/
theorem locallyPathConnectedSpace :
    LocallyPathConnectedSpace OmegaOneTailHewittStarIndiscreteLoop :=
  RightOrderOmegaOneTail.locallyPathConnectedSpace_iff.2
    HewittStarIndiscreteLoop.locallyPathConnectedSpace
/-- Not locally arc connected. -/
theorem not_locallyArcConnectedSpace :
    ¬LocallyArcConnectedSpace OmegaOneTailHewittStarIndiscreteLoop :=
  RightOrderOmegaOneTail.not_locallyArcConnectedSpace_of_not
    HewittStarIndiscreteLoop.not_locallyArcConnectedSpace
/-- Not compact. -/
theorem not_compactSpace : ¬CompactSpace OmegaOneTailHewittStarIndiscreteLoop :=
  RightOrderOmegaOneTail.not_compactSpace
/-- Not paracompact. -/
theorem not_paracompactSpace : ¬ParacompactSpace OmegaOneTailHewittStarIndiscreteLoop :=
  RightOrderOmegaOneTail.not_paracompactSpace
/-- Not biconnected. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace OmegaOneTailHewittStarIndiscreteLoop :=
  RightOrderOmegaOneTail.not_biconnectedSpace
end OmegaOneTailHewittStarIndiscreteLoop

end TopologyByExample
