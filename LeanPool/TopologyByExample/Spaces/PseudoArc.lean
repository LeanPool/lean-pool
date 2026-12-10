/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval
public import LeanPool.TopologyByExample.Theorems.CrookedPlaneRefinement
public import LeanPool.TopologyByExample.Theorems.NestedSubcontinua

/-!
# The pseudo-arc and its properties

Consolidated module combining the following components:
- `PseudoArc`: A nondegenerate hereditarily indecomposable planar continuum
- `PseudoArcArcLike`: Small-fiber maps from the constructed continuum to the interval
- `PseudoArcProperties`: Further properties of the pseudo-arc
- `PseudoArcEndpoints`: Prescribing the two endpoints of the plane construction

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model)
working under the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## A nondegenerate hereditarily indecomposable planar continuum -/

noncomputable section
open Set NNReal
open TopologyByExample.PseudoArcChains

namespace TopologyByExample.PseudoArcConstruction

/-- A straight rectangle chain together with a controlled global plane chart. -/
structure ChartChain where
  /-- The number of horizontal spacing intervals. -/
  intervals : ℕ
  /-- The endpoint centers are distinct. -/
  intervals_pos : 0 < intervals
  /-- The vertical radius of the straight links. -/
  height : ℝ
  /-- The links have positive height. -/
  height_pos : 0 < height
  /-- The global plane chart used to draw the chain. -/
  chart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  /-- The chart retains the origin. -/
  chart_zero : chart (0, 0) = (0, 0)
  /-- The chart retains the right endpoint. -/
  chart_one : chart (1, 0) = (1, 0)
  /-- A Lipschitz bound for the chart. -/
  lipschitzBound : ℝ≥0
  /-- The chosen bound is positive. -/
  lipschitzBound_pos : 0 < lipschitzBound
  /-- The chart satisfies the bound. -/
  lipschitz_chart : LipschitzWith lipschitzBound chart

/-- The open plane chain drawn by the chart. -/
def ChartChain.chain (S : ChartChain) : OpenChain (ℝ × ℝ) :=
  (rectangleChain S.intervals (1 / (S.intervals : ℝ)) S.height
    (by have := S.intervals_pos; positivity) S.height_pos).map S.chart

/-- Every drawn chain retains the origin. -/
theorem ChartChain.zero_mem (S : ChartChain) : (0, 0) ∈ S.chain.support := by
  rw [chain, OpenChain.support_map]
  exact ⟨(0, 0), zero_mem_rectangleChain S.intervals _ S.height_pos, S.chart_zero⟩

/-- Every drawn chain retains the right endpoint. -/
theorem ChartChain.one_mem (S : ChartChain) : (1, 0) ∈ S.chain.support := by
  have hN : (S.intervals : ℝ) ≠ 0 := by exact_mod_cast S.intervals_pos.ne'
  rw [chain, OpenChain.support_map]
  refine ⟨(1, 0), ?_, S.chart_one⟩
  simpa only [one_div_mul_cancel hN] using end_mem_rectangleChain S.intervals
    (show 0 < 1 / (S.intervals : ℝ) by have := S.intervals_pos; positivity) S.height_pos

/-- Each drawn chain admits an arbitrarily crooked closure refinement of the same form. -/
theorem ChartChain.exists_next (S : ChartChain) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T : ChartChain, T.chain.ClosureRefines S.chain ∧ T.chain.MetricCrooked ρ := by
  have hK : (0 : ℝ) < S.lipschitzBound := by exact_mod_cast S.lipschitzBound_pos
  obtain ⟨n, hn, ε, η, hε, hη, hrefine, hcrooked⟩ :=
    exists_crooked_plane_refinement S.intervals S.intervals_pos S.height_pos (div_pos hρ hK)
  let w := crookedWalk n
  let g := traversalChart w.normalized w.continuous_normalized ε hε.ne'
  let L : ℝ≥0 := ⟨(w.length : ℝ) / n, by positivity⟩
  let K := max (L + 1) (‖ε‖₊ * (1 + L + 1))
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hg : LipschitzWith K g :=
    lipschitz_traversalChart w.normalized w.continuous_normalized (w.lipschitz_normalized hn) hε.ne'
  let T : ChartChain :=
    { intervals := w.length
      intervals_pos := w.length_pos hn
      height := η
      height_pos := hη
      chart := g.trans S.chart
      chart_zero := by
        change S.chart (g (0, 0)) = (0, 0)
        rw [traversalChart_zero _ _ _ w.normalized_zero, S.chart_zero]
      chart_one := by
        change S.chart (g (1, 0)) = (1, 0)
        rw [traversalChart_one _ _ _ (w.normalized_one hn), S.chart_one]
      lipschitzBound := S.lipschitzBound * K
      lipschitzBound_pos := mul_pos S.lipschitzBound_pos hKpos
      lipschitz_chart := S.lipschitz_chart.comp hg }
  have he : T.chain = (w.planeChain hn ε η hε hη).map S.chart := by
    dsimp only [ChartChain.chain, T, CrookedWalk.planeChain]
    exact (OpenChain.map_map _ _ _).symm
  refine ⟨T, ?_, ?_⟩
  · rw [he]
    exact hrefine.map S.chart
  · rw [he]
    have h := hcrooked.map S.chart S.lipschitzBound_pos S.lipschitz_chart
    simpa only [mul_div_cancel₀ _ hK.ne'] using h

/-- Select one of the proved crooked refinements. -/
def ChartChain.next (S : ChartChain) (ρ : ℝ) (hρ : 0 < ρ) : ChartChain :=
  (S.exists_next hρ).choose

/-- The selected successor is a closure refinement. -/
theorem ChartChain.next_closureRefines (S : ChartChain) (ρ : ℝ) (hρ : 0 < ρ) :
    (S.next ρ hρ).chain.ClosureRefines S.chain := (S.exists_next hρ).choose_spec.1

/-- The selected successor obeys the requested crookedness bound. -/
theorem ChartChain.next_metricCrooked (S : ChartChain) (ρ : ℝ) (hρ : 0 < ρ) :
    (S.next ρ hρ).chain.MetricCrooked ρ := (S.exists_next hρ).choose_spec.2

/-- Start with two overlapping rectangles along the unit interval. -/
def initial : ChartChain where
  intervals := 1
  intervals_pos := by decide
  height := 1
  height_pos := by norm_num
  chart := Homeomorph.refl _
  chart_zero := rfl
  chart_one := rfl
  lipschitzBound := 1
  lipschitzBound_pos := by norm_num
  lipschitz_chart := LipschitzWith.id

/-- The recursively chosen sequence of increasingly crooked plane chains. -/
def stage : ℕ → ChartChain
  | 0 => initial
  | n + 1 => (stage n).next (1 / (n + 2 : ℝ)) (by positivity)

/-- Each stage closure-refines its predecessor. -/
theorem stage_closureRefines (n : ℕ) : (stage (n + 1)).chain.ClosureRefines (stage n).chain :=
  (stage n).next_closureRefines _ _

/-- The successor stages have shrinking crookedness bounds. -/
theorem stage_metricCrooked (n : ℕ) : (stage (n + 1)).chain.MetricCrooked (1 / (n + 2 : ℝ)) :=
  (stage n).next_metricCrooked _ _

/-- The initial chain is bounded. -/
theorem initial_hasMesh : initial.chain.HasMesh 4 := by
  have h := (rectangleChain_hasMesh 1 (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)).map (Homeomorph.refl (ℝ × ℝ))
      (by norm_num : (0 : ℝ≥0) < 1) LipschitzWith.id
  convert h using 1 <;> norm_num [ChartChain.chain, initial]

/-- Every positive error admits a stage crooked to that accuracy. -/
theorem exists_metricCrooked {ε : ℝ} (hε : 0 < ε) : ∃ n, (stage n).chain.MetricCrooked ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n + 1, (stage_metricCrooked n).mono ?_⟩
  have hle : 1 / (n + 2 : ℝ) ≤ 1 / (n + 1 : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  exact (hle.trans_lt hn).le

/-- All sufficiently late stages have any prescribed positive mesh bound. -/
theorem stage_fine (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → (stage n).chain.HasMesh ε := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine ⟨m + 1, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hle : 1 / (k + 2 : ℝ) ≤ 1 / (m + 1 : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hmk : m ≤ k := by omega
    exact_mod_cast (show m + 1 ≤ k + 2 by omega)
  exact ((stage_metricCrooked k).mono (hle.trans_lt hm).le).hasMesh

/-- The planar limit of the constructed chain sequence. -/
def carrier : Set (ℝ × ℝ) := limitSet (fun n ↦ (stage n).chain)

/-- The origin belongs to the constructed limit. -/
theorem zero_mem_carrier : (0, 0) ∈ carrier := mem_limitSet fun n ↦ (stage n).zero_mem

/-- The other endpoint belongs to the constructed limit. -/
theorem one_mem_carrier : (1, 0) ∈ carrier := mem_limitSet fun n ↦ (stage n).one_mem

/-- The constructed planar limit is compact. -/
theorem isCompact_carrier : IsCompact carrier :=
  isCompact_limitSet (fun n ↦ (stage n).chain) stage_closureRefines initial_hasMesh

/-- The constructed planar limit is connected. -/
theorem isConnected_carrier : IsConnected carrier :=
  isConnected_limitSet (fun n ↦ (stage n).chain) stage_closureRefines initial_hasMesh
    stage_fine (fun n ↦ (stage n).zero_mem)

/-- Every subcontinuum of the constructed limit is indecomposable. -/
theorem hereditarily_indecomposable {S A B : Set (ℝ × ℝ)}
    (hS : IsPreconnected S) (hSK : S ⊆ carrier)
    (hAcompact : IsCompact A) (hA : IsPreconnected A)
    (hBcompact : IsCompact B) (hB : IsPreconnected B) (hunion : S = A ∪ B) :
    S = A ∨ S = B :=
  indecomposable_subcontinuum_of_metricCrooked (fun n ↦ (stage n).chain)
    (fun n ↦ iInter_subset _ n) (fun _ ↦ exists_metricCrooked)
    hS hSK hAcompact hA hBcompact hB hunion

/-- The limit is covered by arbitrarily fine finite plane chains. -/
theorem chainable (ε : ℝ) (hε : 0 < ε) :
    ∃ C : OpenChain (ℝ × ℝ), carrier ⊆ C.support ∧ C.HasMesh ε := by
  obtain ⟨n, hn⟩ := exists_metricCrooked hε
  exact ⟨(stage n).chain, iInter_subset _ n, hn.hasMesh⟩

/-- The plane subspace obtained by the crooked-chain construction. -/
abbrev Space := carrier

instance : Nonempty Space := ⟨⟨(0, 0), zero_mem_carrier⟩⟩

instance : Nontrivial Space := by
  refine ⟨⟨⟨(0, 0), zero_mem_carrier⟩, ⟨(1, 0), one_mem_carrier⟩, ?_⟩⟩
  intro h
  have h' := congrArg (fun x : Space ↦ x.val.1) h
  norm_num at h'

instance : CompactSpace Space := isCompact_iff_compactSpace.mp isCompact_carrier

instance : ConnectedSpace Space := isConnected_iff_connectedSpace.mp isConnected_carrier

end TopologyByExample.PseudoArcConstruction
end

/-! ## Small-fiber maps from the constructed continuum to the interval -/

noncomputable section
open Set
open TopologyByExample.PseudoArcChains

namespace TopologyByExample.PseudoArcConstruction

/-- Equal clamped coordinates either agree or lie on the same outer side of the interval. -/
theorem equal_clamp_cases {u v : ℝ}
    (h : projIcc 0 1 (by norm_num) u = projIcc 0 1 (by norm_num) v) :
    (u ≤ 0 ∧ v ≤ 0) ∨ u = v ∨ (1 ≤ u ∧ 1 ≤ v) := by
  by_cases hu₀ : u ≤ 0
  · left
    exact ⟨hu₀, (projIcc_eq_left (by norm_num : (0 : ℝ) < 1)).mp
      (h.symm.trans (projIcc_of_le_left _ hu₀))⟩
  by_cases hu₁ : 1 ≤ u
  · right; right
    exact ⟨hu₁, (projIcc_eq_right (by norm_num : (0 : ℝ) < 1)).mp
      (h.symm.trans (projIcc_of_right_le _ hu₁))⟩
  have hv₀ : ¬v ≤ 0 := by
    intro hv
    exact hu₀ ((projIcc_eq_left (by norm_num : (0 : ℝ) < 1)).mp
      (h.trans (projIcc_of_le_left _ hv)))
  have hv₁ : ¬1 ≤ v := by
    intro hv
    exact hu₁ ((projIcc_eq_right (by norm_num : (0 : ℝ) < 1)).mp
      (h.trans (projIcc_of_right_le _ hv)))
  right; left
  rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩,
    projIcc_of_mem _ ⟨by linarith, by linarith⟩] at h
  exact congrArg Subtype.val h

/-- Equal clamped first coordinates in a straight chain belong to a common link. -/
theorem rectangleChain_common_link (N : ℕ) (hN : 0 < N) {η : ℝ} (hη : 0 < η)
    {u v : ℝ × ℝ}
    (hu : u ∈ (rectangleChain N (1 / (N : ℝ)) η (by positivity) hη).support)
    (hv : v ∈ (rectangleChain N (1 / (N : ℝ)) η (by positivity) hη).support)
    (he : projIcc 0 1 (by norm_num) u.1 = projIcc 0 1 (by norm_num) v.1) :
    ∃ i : Fin (N + 1), u ∈ rectangleLink (1 / (N : ℝ)) η i.val ∧
      v ∈ rectangleLink (1 / (N : ℝ)) η i.val := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let δ := 1 / (N : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδN : δ * N = 1 := by dsimp [δ]; field_simp
  obtain ⟨i, hui⟩ := mem_iUnion.mp hu
  obtain ⟨j, hvj⟩ := mem_iUnion.mp hv
  change u ∈ rectangleLink δ η i.val at hui
  change v ∈ rectangleLink δ η j.val at hvj
  have left_index (k : Fin (N + 1)) {z : ℝ × ℝ}
      (hz : z ∈ rectangleLink δ η k.val) (hz₀ : z.1 ≤ 0) : k.val = 0 := by
    by_contra hk
    have hk₁ : (1 : ℝ) ≤ k.val := by exact_mod_cast (show 1 ≤ k.val by omega)
    have hmul := mul_le_mul_of_nonneg_left hk₁ hδ.le
    have hlow := hz.1.1
    nlinarith
  have right_index (k : Fin (N + 1)) {z : ℝ × ℝ}
      (hz : z ∈ rectangleLink δ η k.val) (hz₁ : 1 ≤ z.1) : k.val = N := by
    by_contra hk
    have hkN : (k.val : ℝ) + 1 ≤ N := by
      have hkbound := k.isLt
      exact_mod_cast (show k.val + 1 ≤ N by omega)
    have hmul := mul_le_mul_of_nonneg_left hkN hδ.le
    have hupp := hz.1.2
    nlinarith
  rcases equal_clamp_cases he with ⟨hu₀, hv₀⟩ | huv | ⟨hu₁, hv₁⟩
  · have hi := left_index i hui hu₀
    have hj := left_index j hvj hv₀
    refine ⟨⟨0, Nat.succ_pos N⟩, ?_, ?_⟩
    · simpa only [hi] using hui
    · simpa only [hj] using hvj
  · refine ⟨i, hui, ?_⟩
    exact ⟨huv ▸ hui.1, hvj.2⟩
  · have hi := right_index i hui hu₁
    have hj := right_index j hvj hv₁
    refine ⟨⟨N, Nat.lt_succ_self N⟩, ?_, ?_⟩
    · simpa only [hi] using hui
    · simpa only [hj] using hvj

/-- The interval coordinate read from a stage chart, clamped at the endpoints. -/
def ChartChain.intervalMap (S : ChartChain) : C(Space, unitInterval) where
  toFun x := projIcc 0 1 (by norm_num) (S.chart.symm x.val).1
  continuous_toFun := (LipschitzWith.projIcc (by norm_num : (0 : ℝ) ≤ 1)).continuous.comp
    (continuous_fst.comp (S.chart.symm.continuous.comp continuous_subtype_val))

/-- The clamped coordinate has value zero at the retained left endpoint. -/
theorem ChartChain.intervalMap_zero (S : ChartChain) :
    S.intervalMap ⟨(0, 0), zero_mem_carrier⟩ = 0 := by
  have h := S.chart_zero
  have hs : S.chart.symm (0, 0) = (0, 0) := by
    simpa only [h] using S.chart.symm_apply_apply (0, 0)
  simp [intervalMap, hs, projIcc]

/-- The clamped coordinate has value one at the retained right endpoint. -/
theorem ChartChain.intervalMap_one (S : ChartChain) :
    S.intervalMap ⟨(1, 0), one_mem_carrier⟩ = 1 := by
  have h := S.chart_one
  have hs : S.chart.symm (1, 0) = (1, 0) := by
    simpa only [h] using S.chart.symm_apply_apply (1, 0)
  simp [intervalMap, hs, projIcc]

/-- Connectedness and the two endpoint values make each interval coordinate onto. -/
theorem ChartChain.surjective_intervalMap (S : ChartChain) :
    Function.Surjective S.intervalMap := by
  let f : Space → ℝ := fun x ↦ (S.intervalMap x : ℝ)
  have hf : Continuous f := continuous_subtype_val.comp S.intervalMap.continuous
  have hconn := isPreconnected_range hf
  have h₀ : (0 : ℝ) ∈ range f :=
    ⟨⟨(0, 0), zero_mem_carrier⟩, by simp [f, S.intervalMap_zero]⟩
  have h₁ : (1 : ℝ) ∈ range f :=
    ⟨⟨(1, 0), one_mem_carrier⟩, by simp [f, S.intervalMap_one]⟩
  intro t
  obtain ⟨x, hx⟩ := hconn.Icc_subset h₀ h₁ t.property
  exact ⟨x, Subtype.ext hx⟩

/-- Fibers of a stage coordinate lie within single stage links. -/
theorem ChartChain.intervalMap_fiber_link (S : ChartChain)
    (hcover : carrier ⊆ S.chain.support) {x y : Space}
    (he : S.intervalMap x = S.intervalMap y) :
    ∃ i, x.val ∈ S.chain.link i ∧ y.val ∈ S.chain.link i := by
  have hx := hcover x.property
  have hy := hcover y.property
  rw [ChartChain.chain, OpenChain.support_map] at hx hy
  obtain ⟨u, hu, hux⟩ := hx
  obtain ⟨v, hv, hvy⟩ := hy
  have he' : projIcc 0 1 (by norm_num) u.1 = projIcc 0 1 (by norm_num) v.1 := by
    change projIcc 0 1 (by norm_num) (S.chart.symm x.val).1 =
      projIcc 0 1 (by norm_num) (S.chart.symm y.val).1 at he
    simpa only [← hux, ← hvy, Homeomorph.symm_apply_apply] using he
  obtain ⟨i, hui, hvi⟩ :=
    rectangleChain_common_link S.intervals S.intervals_pos S.height_pos hu hv he'
  exact ⟨i, ⟨u, hui, hux⟩, ⟨v, hvi, hvy⟩⟩

/-- The constructed continuum admits onto interval maps with arbitrarily small fibers. -/
theorem arc_like (ε : ℝ) (hε : 0 < ε) :
    ∃ f : C(Space, unitInterval), Function.Surjective f ∧
      ∀ x y, f x = f y → dist x y < ε := by
  obtain ⟨n, hn⟩ := exists_metricCrooked hε
  refine ⟨(stage n).intervalMap, (stage n).surjective_intervalMap, ?_⟩
  intro x y he
  obtain ⟨i, hxi, hyi⟩ := (stage n).intervalMap_fiber_link (iInter_subset _ n) he
  exact hn.hasMesh i x.val hxi y.val hyi

/-- The same maps satisfy the strict fiber-diameter definition of arc-likeness. -/
theorem arc_like_diameter (ε : ℝ) (hε : 0 < ε) :
    ∃ f : C(Space, unitInterval), Function.Surjective f ∧
      ∀ t, Metric.diam (f ⁻¹' {t}) < ε := by
  obtain ⟨f, hf, hfiber⟩ := arc_like (ε / 2) (half_pos hε)
  refine ⟨f, hf, fun t ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply Metric.diam_le_of_forall_dist_le (half_pos hε).le
  intro x hx y hy
  simp only [mem_preimage, mem_singleton_iff] at hx hy
  exact (hfiber x y (hx.trans hy.symm)).le

end TopologyByExample.PseudoArcConstruction
end

/-! ## Further properties of the pseudo-arc -/

section
open Set Topology

namespace TopologyByExample
namespace PseudoArcConstruction

/-- Intersecting subcontinua of the constructed plane subspace are nested. -/
theorem hasNestedSubcontinua : HasNestedSubcontinua Space := by
  intro A B hAc hA hBc hB hAB
  let f : Space → ℝ × ℝ := Subtype.val
  obtain ⟨x, hxA, hxB⟩ := hAB
  have h := PseudoArcChains.nested_subcontinua_of_metricCrooked
    (fun n ↦ (stage n).chain) (fun n ↦ iInter_subset _ n) (fun _ ↦ exists_metricCrooked)
    (hAc.image continuous_subtype_val) (hA.image f continuous_subtype_val.continuousOn)
    (hBc.image continuous_subtype_val) (hB.image f continuous_subtype_val.continuousOn)
    (by rintro _ ⟨y, _, rfl⟩; exact y.property)
    (by rintro _ ⟨y, _, rfl⟩; exact y.property)
    ⟨f x, mem_image_of_mem f hxA, mem_image_of_mem f hxB⟩
  exact h.imp ((Set.image_subset_image_iff Subtype.val_injective).mp)
    ((Set.image_subset_image_iff Subtype.val_injective).mp)

/-- The pseudo-arc has only constant paths. -/
theorem totallyPathDisconnectedSpace : TotallyPathDisconnectedSpace Space :=
  hasNestedSubcontinua.totallyPathDisconnectedSpace

/-- The nondegenerate pseudo-arc is not locally connected. -/
theorem not_locallyConnectedSpace : ¬LocallyConnectedSpace Space := by
  intro h
  have hs := hasNestedSubcontinua.subsingleton_of_locallyConnected
  exact not_subsingleton Space hs

/-- The compact nondegenerate pseudo-arc is not biconnected. -/
theorem not_biconnected : ¬BiconnectedSpace Space := not_biconnected_of_compact_metric

end PseudoArcConstruction

end TopologyByExample
end

/-! ## Prescribing the two endpoints of the plane construction -/

noncomputable section
open Set NNReal
open TopologyByExample.PseudoArcChains

namespace TopologyByExample.PseudoArcConstruction

/-- The complex affine map taking zero to `a` and one to `b`. -/
def complexEndpointChart (a b : ℂ) (hab : a ≠ b) : ℂ ≃ₜ ℂ where
  toFun z := (b - a) * z + a
  invFun z := (z - a) / (b - a)
  left_inv z := by field_simp [sub_ne_zero.mpr hab.symm]; ring
  right_inv z := by field_simp [sub_ne_zero.mpr hab.symm]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The affine endpoint chart has a global Lipschitz bound. -/
theorem lipschitz_complexEndpointChart (a b : ℂ) (hab : a ≠ b) :
    LipschitzWith ‖b - a‖₊ (complexEndpointChart a b hab) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change dist ((b - a) * z + a) ((b - a) * w + a) ≤ _
  rw [dist_add_right, dist_eq_norm, ← mul_sub, norm_mul, dist_eq_norm]
  rfl

/-- A Lipschitz plane homeomorphism can prescribe the two normalized endpoints. -/
theorem exists_endpoint_chart (p q : ℝ × ℝ) (hpq : p ≠ q) :
    ∃ (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (K : ℝ≥0),
      0 < K ∧ LipschitzWith K h ∧ h (0, 0) = p ∧ h (1, 0) = q := by
  let D := Complex.equivRealProdCLM
  let a := D.symm p
  let b := D.symm q
  have hab : a ≠ b := fun he ↦ hpq (D.symm.injective he)
  let g := complexEndpointChart a b hab
  let h := D.symm.toHomeomorph.trans (g.trans D.toHomeomorph)
  have hg := lipschitz_complexEndpointChart a b hab
  have hh := D.lipschitzWith.comp (hg.comp D.symm.lipschitzWith)
  refine ⟨h, ‖(D : ℂ →L[ℝ] ℝ × ℝ)‖₊ *
    (‖b - a‖₊ * ‖(D.symm : (ℝ × ℝ) →L[ℝ] ℂ)‖₊) + 1,
    by positivity, hh.weaken (by simp), ?_, ?_⟩
  · change D (g (D.symm (0, 0))) = p
    simp [D, g, complexEndpointChart, a]
  · change D (g (D.symm (1, 0))) = q
    simp [D, g, complexEndpointChart, a, b, Complex.equivRealProdCLM_symm_apply]

/-- The constructed sequence can retain any two distinct prescribed plane points. -/
theorem exists_sequence_with_endpoints (p q : ℝ × ℝ) (hpq : p ≠ q) :
    ∃ C : ℕ → OpenChain (ℝ × ℝ),
      (∀ n, (C (n + 1)).ClosureRefines (C n)) ∧
      (∀ ε > 0, ∃ n, (C n).MetricCrooked ε) ∧
      p ∈ limitSet C ∧ q ∈ limitSet C := by
  obtain ⟨h, K, hK, hlip, hp, hq⟩ := exists_endpoint_chart p q hpq
  refine ⟨fun n ↦ (stage n).chain.map h, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (stage_closureRefines n).map h
  · intro ε hε
    have hK' : (0 : ℝ) < K := hK
    obtain ⟨n, hn⟩ := exists_metricCrooked (div_pos hε hK')
    refine ⟨n, ?_⟩
    simpa only [mul_div_cancel₀ _ hK'.ne'] using hn.map h hK hlip
  · apply mem_limitSet
    intro n
    rw [OpenChain.support_map]
    exact ⟨(0, 0), (stage n).zero_mem, hp⟩
  · apply mem_limitSet
    intro n
    rw [OpenChain.support_map]
    exact ⟨(1, 0), (stage n).one_mem, hq⟩

/-- A nondegenerate chainable continuum with nested subcontinua contains any prescribed pair. -/
theorem exists_continuum_with_endpoints (p q : ℝ × ℝ) (hpq : p ≠ q) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ IsConnected K ∧ p ∈ K ∧ q ∈ K ∧
      HasNestedSubcontinua K ∧
      ∀ ε > 0, ∃ C : OpenChain (ℝ × ℝ), K ⊆ C.support ∧ C.HasMesh ε := by
  obtain ⟨h, L, hL, hlip, hp, hq⟩ := exists_endpoint_chart p q hpq
  refine ⟨h '' carrier, isCompact_carrier.image h.continuous,
    isConnected_carrier.image h h.continuous.continuousOn,
    ⟨(0, 0), zero_mem_carrier, hp⟩, ⟨(1, 0), one_mem_carrier, hq⟩, ?_, ?_⟩
  · exact hasNestedSubcontinua.of_injective (h.image carrier).symm.continuous
      (h.image carrier).symm.injective
  · intro ε hε
    have hL' : (0 : ℝ) < L := hL
    obtain ⟨C, hcover, hmesh⟩ := chainable (ε / L) (div_pos hε hL')
    refine ⟨C.map h, ?_, ?_⟩
    · rw [OpenChain.support_map]
      exact image_mono hcover
    · simpa only [mul_div_cancel₀ _ hL'.ne'] using hmesh.map h hL hlip

end TopologyByExample.PseudoArcConstruction
end
