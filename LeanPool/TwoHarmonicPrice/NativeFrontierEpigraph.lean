/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.C201PhysicalModel
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-! # The closed convex energy epigraph of C201 Appendix B -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C201.AppendixB

private theorem frontierVector_energy_nonneg (g : FrontierGenerator) :
    0 ≤ (frontierVector g).2.2 := by
  cases g with
  | null => exact le_rfl
  | brownian => exact le_rfl
  | excursion l u _ _ _ =>
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg u)) (sq_nonneg l)

/-- The epigraph contains each of the original generator vectors. -/
theorem frontierVector_mem_epigraph (g : FrontierGenerator) :
    frontierVector g ∈ frontierEpigraph :=
  subset_closedConvexHull (𝕜 := ℝ) ⟨g, rfl, rfl, le_rfl⟩

/-- Every cost coordinate in the closed epigraph is nonnegative. -/
theorem frontierEpigraph_energy_nonneg {x : FrontierTriple} (hx : x ∈ frontierEpigraph) :
    0 ≤ x.2.2 := by
  refine closedConvexHull_min (𝕜 := ℝ) (t := {q : FrontierTriple | 0 ≤ q.2.2}) ?_ ?_ ?_ hx
  · rintro q ⟨g, _, _, hq⟩
    exact (frontierVector_energy_nonneg g).trans hq
  · intro x hx y hy a b ha hb _
    change 0 ≤ a * x.2.2 + b * y.2.2
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  · exact isClosed_le continuous_const continuous_snd.snd

/-- Increasing only the cost keeps a point in the literal upper epigraph. -/
theorem frontierEpigraph_add_cost {x : FrontierTriple} (hx : x ∈ frontierEpigraph) {s : ℝ}
    (hs : 0 ≤ s) : x + ((0, 0, s) : FrontierTriple) ∈ frontierEpigraph := by
  let z : FrontierTriple := (0, 0, s)
  change x + z ∈ frontierEpigraph
  refine
    closedConvexHull_min (𝕜 := ℝ) (t := {q : FrontierTriple | q + z ∈ frontierEpigraph}) ?_ ?_
      ?_ hx
  · rintro q ⟨g, h₁, h₂, h₃⟩
    apply subset_closedConvexHull (𝕜 := ℝ)
    exact
      ⟨g, by simpa [z] using h₁, by simpa [z] using h₂, h₃.trans (le_add_of_nonneg_right hs)⟩
  · intro p hp q hq a b ha hb hab
    change p + z ∈ frontierEpigraph at hp
    change q + z ∈ frontierEpigraph at hq
    change a • p + b • q + z ∈ frontierEpigraph
    have hconv : Convex ℝ frontierEpigraph := convex_closedConvexHull
    have hcomb := hconv hp hq ha hb hab
    have hshift : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
    simpa only [smul_add, add_add_add_comm, hshift] using hcomb
  · exact (isClosed_closedConvexHull (𝕜 := ℝ)).preimage (continuous_id.add continuous_const)

/-- A feasible slice cost bounds the frontier from above. -/
theorem lowerFrontier_le_of_mem {r e : ℝ} (he : (1, r, e) ∈ frontierEpigraph) :
    lowerFrontier r ≤ ENNReal.ofReal e :=
  iInf_le (fun x : { e : ℝ // (1, r, e) ∈ frontierEpigraph } => ENNReal.ofReal x) ⟨e, he⟩

/-- A slice has infinite frontier value exactly when there is no feasible energy. -/
theorem lowerFrontier_eq_top_iff {r : ℝ} :
    lowerFrontier r = ∞ ↔ ¬∃ e : ℝ, (1, r, e) ∈ frontierEpigraph := by
  constructor
  · rintro h ⟨e, he⟩
    have hle := lowerFrontier_le_of_mem he
    rw [h] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  · intro h
    exact top_unique (le_iInf fun e => (h ⟨e, e.property⟩).elim)

/-- On a nonempty slice the infimum is achieved by its least real cost. -/
theorem lowerFrontier_attained {r : ℝ} (h : ∃ e : ℝ, (1, r, e) ∈ frontierEpigraph) :
    ∃ e : ℝ, (1, r, e) ∈ frontierEpigraph ∧ lowerFrontier r = ENNReal.ofReal e := by
  let slice : Set ℝ := {e | (1, r, e) ∈ frontierEpigraph}
  have hclosed : IsClosed slice :=
    (isClosed_closedConvexHull (𝕜 := ℝ)).preimage
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hbelow : BddBelow slice := ⟨0, fun _ hmem => frontierEpigraph_energy_nonneg hmem⟩
  have hmin : sInf slice ∈ slice := hclosed.csInf_mem h hbelow
  refine ⟨sInf slice, hmin, le_antisymm (lowerFrontier_le_of_mem hmin) ?_⟩
  exact le_iInf fun e => ENNReal.ofReal_le_ofReal (csInf_le hbelow e.property)

/-- A finite-time generator-valued probability barycenter is feasible at any
budget at least its mean energy. The three integrals use the same measure. -/
theorem frontierEpigraph_mem_of_generator_integrals {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a₁ a₂ energy : Ω → ℝ} {budget : ℝ}
    (ha₁ : Integrable a₁ μ) (ha₂ : Integrable a₂ μ) (he : Integrable energy μ)
    (hgen : ∀ᵐ ω ∂μ, (a₁ ω, a₂ ω, energy ω) ∈ range frontierVector)
    (hbudget : (∫ ω, energy ω ∂μ) ≤ budget) :
    ((∫ ω, a₁ ω ∂μ), (∫ ω, a₂ ω ∂μ), budget) ∈ frontierEpigraph := by
  have hconv : Convex ℝ frontierEpigraph := convex_closedConvexHull
  have hclosed : IsClosed frontierEpigraph := isClosed_closedConvexHull
  have hae : ∀ᵐ ω ∂μ, (a₁ ω, a₂ ω, energy ω) ∈ frontierEpigraph := by
    filter_upwards [hgen] with ω hω
    obtain ⟨g, hg⟩ := hω
    rw [← hg]
    exact frontierVector_mem_epigraph g
  have hm := hconv.integral_mem hclosed hae (ha₁.prodMk (ha₂.prodMk he))
  rw [integral_pair ha₁ (ha₂.prodMk he), integral_pair ha₂ he] at hm
  have hadd := frontierEpigraph_add_cost hm (sub_nonneg.mpr hbudget)
  simpa using hadd

/-- Closing the actual epigraph gives the lower bound at a finite limit of the
moments and cost. -/
theorem lowerFrontier_le_of_tendsto {ι : Type*} {f : Filter ι} [NeBot f] {a₁ a₂ cost : ι → ℝ}
    {r e : ℝ} (hmem : ∀ᶠ i in f, (a₁ i, a₂ i, cost i) ∈ frontierEpigraph)
    (h₁ : Tendsto a₁ f (𝓝 1)) (h₂ : Tendsto a₂ f (𝓝 r)) (he : Tendsto cost f (𝓝 e)) :
    lowerFrontier r ≤ ENNReal.ofReal e := by
  have hclosed : IsClosed frontierEpigraph := isClosed_closedConvexHull
  exact
    lowerFrontier_le_of_mem (hclosed.mem_of_tendsto (h₁.prodMk_nhds (h₂.prodMk_nhds he)) hmem)

/-- The lower bound also holds for the extended nonnegative liminf of the costs. -/
theorem lowerFrontier_le_liminf {ι : Type*} {f : Filter ι} [NeBot f] [f.IsCountablyGenerated]
    {a₁ a₂ cost : ι → ℝ} {r : ℝ} (hmem : ∀ᶠ i in f, (a₁ i, a₂ i, cost i) ∈ frontierEpigraph)
    (h₁ : Tendsto a₁ f (𝓝 1)) (h₂ : Tendsto a₂ f (𝓝 r)) :
    lowerFrontier r ≤ liminf (fun i => ENNReal.ofReal (cost i)) f := by
  let e : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (cost i)
  change lowerFrontier r ≤ liminf e f
  by_cases ht : liminf e f = ∞
  · simp [ht]
  obtain ⟨seq, hseqcost, hseq⟩ := exists_seq_tendsto_liminf (f := f) (u := e)
  have hnonneg : ∀ᶠ i in f, 0 ≤ cost i :=
    hmem.mono fun _ hi => frontierEpigraph_energy_nonneg hi
  have hEq : ENNReal.toReal ∘ e ∘ seq =ᶠ[atTop] cost ∘ seq := by
    filter_upwards [hseq.eventually hnonneg] with j hj
    exact ENNReal.toReal_ofReal hj
  have he := ((ENNReal.tendsto_toReal ht).comp hseqcost).congr' hEq
  simpa only [ENNReal.ofReal_toReal ht] using
    lowerFrontier_le_of_tendsto (hseq.eventually hmem) (h₁.comp hseq) (h₂.comp hseq) he

/-- At the manuscript's first-mode normalization, eventual finite-time feasibility
and second-mode convergence give the lower bound for the entropy-to-mobility ratio. -/
theorem lowerFrontier_le_liminf_normalized_cost {ι : Type*} {f : Filter ι} [NeBot f]
    [f.IsCountablyGenerated] {m C₁ C₂ σ : ι → ℝ} {r : ℝ} (hm : Tendsto m f (𝓝 0))
    (hmpos : ∀ᶠ i in f, 0 < m i) (hC₁ : ∀ᶠ i in f, C₁ i = (1 + m i)⁻¹)
    (hC₂ : Tendsto (fun i => (1 - C₂ i) / m i) f (𝓝 r))
    (hmem : ∀ᶠ i in f, ((1 - C₁ i) / m i, (1 - C₂ i) / m i, σ i / m i) ∈ frontierEpigraph) :
    lowerFrontier r ≤ liminf (fun i => ENNReal.ofReal (σ i / m i)) f := by
  refine lowerFrontier_le_liminf hmem ?_ hC₂
  have h₁ : Tendsto (fun i => 1 / (1 + m i)) f (𝓝 1) := by
    simpa only [Pi.div_def, add_zero, div_one] using
      (tendsto_const_nhds.div (tendsto_const_nhds.add hm) (by norm_num) :
        Tendsto (fun i => (1 : ℝ) / ((1 : ℝ) + m i)) f (𝓝 (1 / (1 + 0))))
  apply h₁.congr'
  filter_upwards [hmpos, hC₁] with i hi hCi
  rw [hCi]
  have hsum : 1 + m i ≠ 0 := ne_of_gt (by linarith)
  field_simp [hi.ne', hsum]
  ring

end C201.AppendixB
