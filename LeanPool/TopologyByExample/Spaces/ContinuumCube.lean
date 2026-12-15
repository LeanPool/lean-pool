/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ConvexLocalArcs
public import LeanPool.TopologyByExample.Theorems.ChartCardinality
public import Mathlib.Analysis.Real.Cardinality
public import LeanPool.TopologyByExample.Theorems.ContinuousMapSecondCountable
public import Mathlib.Topology.TietzeExtension
public import LeanPool.TopologyByExample.Spaces.SorgenfreyPlane

/-!
# The continuum power of the unit interval

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Filter Topology Cardinal
namespace TopologyByExample

/-- The product of continuum many copies of the closed unit interval. -/
abbrev ContinuumCube := unitInterval → unitInterval

namespace ContinuumCube

/-- The continuum cube is compact. -/
theorem compactSpace : CompactSpace ContinuumCube := inferInstance

/-- The continuum cube is Hausdorff. -/
theorem t2Space : T2Space ContinuumCube := inferInstance

/-- The continuum cube is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace ContinuumCube := by
  let := arcConnectedSpace_unitInterval
  infer_instance

/-- The continuum cube is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace ContinuumCube := by
  let := arcConnectedSpace_unitInterval
  let := locallyArcConnectedSpace_unitInterval
  exact locallyArcConnectedSpace_pi

/-- The continuum cube has cardinality two to the continuum. -/
theorem cardinality : #ContinuumCube = 2 ^ 𝔠 := by
  change #(unitInterval → unitInterval) = _
  simp only [mk_arrow, lift_uzero, mk_unitInterval]
  calc
    𝔠 ^ 𝔠 = (2 ^ ℵ₀) ^ 𝔠 := by rw [two_power_aleph0]
    _ = 2 ^ 𝔠 := by rw [← power_mul, aleph0_mul_continuum]

/-- The continuum cube does not have cardinality continuum. -/
theorem not_cardinalityContinuum : ¬CardinalityContinuum ContinuumCube := by
  change ¬#ContinuumCube = 𝔠
  rw [cardinality]
  exact (cantor 𝔠).ne'

/-- The continuum cube has cardinality at most two to the continuum. -/
theorem cardinalityAtMostTwoToContinuum : CardinalityAtMostTwoToContinuum ContinuumCube := by
  change #ContinuumCube ≤ 2 ^ 𝔠
  exact cardinality.le

/-- Continuous interval-valued functions are dense among all interval-valued functions
with the topology of pointwise convergence. -/
theorem denseRange_continuousMap :
    DenseRange (fun f : C(unitInterval, unitInterval) ↦ (f : ContinuumCube)) := by
  apply dense_iff_inter_open.2
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨I, A, hA, hAU⟩ := isOpen_pi_iff.mp hU x hx
  let : Finite (I : Set unitInterval) := I.finite_toSet.to_subtype
  let f : C((I : Set unitInterval), ℝ) :=
    ⟨fun i ↦ (x i : ℝ), continuous_of_discreteTopology⟩
  obtain ⟨g, hg, hgf⟩ := f.exists_restrict_eq_forall_mem_of_closed
    (t := unitInterval) (fun i ↦ (x i).property) ⟨0, by simp⟩ I.finite_toSet.isClosed
  let G : C(unitInterval, unitInterval) := ⟨fun i ↦ ⟨g i, hg i⟩, g.continuous.subtype_mk _⟩
  refine ⟨G, hAU ?_, ⟨G, rfl⟩⟩
  intro i hi
  have he : G i = x i := by
    apply Subtype.ext
    exact congrArg (fun h : C((I : Set unitInterval), ℝ) ↦ h ⟨i, hi⟩) hgf
  simpa only [he] using (hA i hi).2

/-- The continuum cube is separable. -/
theorem separableSpace : TopologicalSpace.SeparableSpace ContinuumCube :=
  denseRange_continuousMap.separableSpace (continuous_pi fun i ↦ continuous_eval_const i)

/-- The continuum cube is not sequentially compact. -/
theorem not_seqCompactSpace : ¬SeqCompactSpace ContinuumCube := by
  classical
  have he : Nonempty (unitInterval ≃ Set ℕ) := by
    apply Cardinal.eq.mp
    rw [mk_unitInterval, mk_set, mk_nat, two_power_aleph0]
  let e := Classical.choice he
  let f : ℕ → ContinuumCube := fun n i ↦ if n ∈ e i then 1 else 0
  intro h
  obtain ⟨x, -, φ, hφ, hx⟩ := h.isSeqCompact_univ (x := f) fun _ ↦ mem_univ _
  let A : Set ℕ := range fun k ↦ φ (2 * k)
  obtain ⟨i, hi⟩ := e.surjective A
  have hc := ((continuous_apply i).tendsto x).comp hx
  have hEven : StrictMono (fun n : ℕ ↦ 2 * n) := by intro a b h; dsimp; omega
  have hOdd : StrictMono (fun n : ℕ ↦ 2 * n + 1) := by intro a b h; dsimp; omega
  have heq (n : ℕ) : f (φ (2 * n)) i = 1 := by
    simp only [f, hi, A, mem_range]
    simp
  have hoq (n : ℕ) : f (φ (2 * n + 1)) i = 0 := by
    have hn : φ (2 * n + 1) ∉ A := by
      rintro ⟨k, hk⟩
      have := hφ.injective hk
      omega
    simp only [f, hi, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : unitInterval)) atTop (𝓝 (x i)) := by
    simpa only [Function.comp_def, heq] using hc.comp hEven.tendsto_atTop
  have h0 : Tendsto (fun _ : ℕ ↦ (0 : unitInterval)) atTop (𝓝 (x i)) := by
    simpa only [Function.comp_def, hoq] using hc.comp hOdd.tendsto_atTop
  have h10 : (1 : unitInterval) = 0 :=
    (tendsto_nhds_unique tendsto_const_nhds h1).trans
      (tendsto_nhds_unique tendsto_const_nhds h0).symm
  exact one_ne_zero h10

/-- Half-line indicators give coordinates for the Sorgenfrey line. -/
noncomputable def sorgenfreyCoordinates (x : SorgenfreyLine) : SorgenfreyLine → unitInterval :=
  fun a ↦ if a ≤ x then 1 else 0

/-- The half-line coordinate map is continuous. -/
theorem continuous_sorgenfreyCoordinates : Continuous sorgenfreyCoordinates := by
  classical
  apply continuous_pi
  intro a
  exact (SorgenfreyLine.isClopen_Ici a).continuous_indicator continuous_const

/-- The half-line coordinate map embeds the Sorgenfrey line in an interval power. -/
theorem isEmbedding_sorgenfreyCoordinates : IsEmbedding sorgenfreyCoordinates := by
  classical
  apply IsEmbedding.mk'
  · intro x y h
    have hx := congrFun h x
    have hy := congrFun h y
    simp only [sorgenfreyCoordinates, le_refl, ite_true] at hx hy
    have hxy : x ≤ y := by by_contra hn; simp [hn] at hx
    have hyx : y ≤ x := by by_contra hn; simp [hn] at hy
    exact le_antisymm hxy hyx
  · intro x
    apply le_antisymm
    · apply (SorgenfreyLine.nhds_basis_Ico x).ge_iff.2
      intro b hb
      let U : Set (SorgenfreyLine → unitInterval) :=
        {f | (1 / 2 : ℝ) < f x} ∩ {f | (f b : ℝ) < 1 / 2}
      have hU : IsOpen U :=
        (isOpen_lt continuous_const ((continuous_apply x).subtype_val)).inter
          (isOpen_lt ((continuous_apply b).subtype_val) continuous_const)
      have hxU : sorgenfreyCoordinates x ∈ U := by
        norm_num [U, sorgenfreyCoordinates, not_le.mpr hb]
      have hm := preimage_mem_comap (m := sorgenfreyCoordinates) (hU.mem_nhds hxU)
      apply mem_of_superset hm
      intro y hy
      change (1 / 2 : ℝ) < (sorgenfreyCoordinates y x : ℝ) ∧
        (sorgenfreyCoordinates y b : ℝ) < 1 / 2 at hy
      constructor
      · by_contra hn
        norm_num [sorgenfreyCoordinates, hn] at hy
      · by_contra hn
        norm_num [sorgenfreyCoordinates, le_of_not_gt hn] at hy
    · exact map_le_iff_le_comap.mp continuous_sorgenfreyCoordinates.continuousAt

/-- The Sorgenfrey plane embeds in the continuum cube. -/
theorem exists_isEmbedding_sorgenfreyPlane :
    ∃ f : SorgenfreyLine × SorgenfreyLine → ContinuumCube, IsEmbedding f := by
  have hcard : #(SorgenfreyLine ⊕ SorgenfreyLine) = #unitInterval := by
    change #(ℝ ⊕ ℝ) = #unitInterval
    simp only [mk_sum, lift_uzero, mk_real, mk_unitInterval, continuum_add_self]
  let e := Classical.choice (Cardinal.eq.mp hcard)
  let H : ((SorgenfreyLine → unitInterval) × (SorgenfreyLine → unitInterval)) ≃ₜ
      ContinuumCube := Homeomorph.sumArrowHomeomorphProdArrow.symm.trans
        (Homeomorph.piCongrLeft (Y := fun _ : unitInterval ↦ unitInterval) e)
  exact ⟨H ∘ Prod.map sorgenfreyCoordinates sorgenfreyCoordinates,
    H.isEmbedding.comp (isEmbedding_sorgenfreyCoordinates.prodMap
      isEmbedding_sorgenfreyCoordinates)⟩

/-- The continuum cube is not completely normal. -/
theorem not_completelyNormalSpace : ¬CompletelyNormalSpace ContinuumCube := by
  intro h
  obtain ⟨f, hf⟩ := exists_isEmbedding_sorgenfreyPlane
  exact SorgenfreyLine.not_normalSpace_prod hf.completelyNormalSpace.toNormalSpace

end ContinuumCube
end TopologyByExample
