/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLawCalculus
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLimitUtilities
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Entropy continuity on finite probability simplices

On a fixed finite alphabet, Shannon entropy is uniformly continuous on the
probability simplex.  This supplies the boundary-safe entropy comparison used
in Kamae (1973), Lemma 5.1, pp. 147–148.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Set Topology
open scoped BigOperators

noncomputable section

/-- A nonnegative finite array with total mass one.  This is the finite
probability simplex used in the proof of Kamae (1973), Lemma 5.1. -/
def IsFiniteProbabilityLaw
    {D : Type*} [Fintype D] (p : D → ℝ) : Prop :=
  (∀ d, 0 ≤ p d) ∧ (∑ d, p d = 1)

/-- Every coordinate of a finite probability law is at most one. -/
private theorem probabilityCoordinate_le_one
    {D : Type*} [Fintype D] {p : D → ℝ}
    (hp : IsFiniteProbabilityLaw p) (d : D) :
    p d ≤ 1 := by
  classical
  rw [← hp.2]
  exact Finset.single_le_sum
    (fun e _ => hp.1 e) (Finset.mem_univ d)

/-- The ambient compact cube containing every finite probability law. -/
private def probabilityCube (D : Type*) : Set (D → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1

/-- Every finite probability law belongs to the ambient unit cube. -/
private theorem probabilityLaw_mem_cube
    {D : Type*} [Fintype D] {p : D → ℝ}
    (hp : IsFiniteProbabilityLaw p) :
    p ∈ probabilityCube D := by
  rw [probabilityCube, Set.mem_pi]
  intro d _
  exact ⟨hp.1 d, probabilityCoordinate_le_one hp d⟩

/-- The finite unit cube is compact. -/
private theorem probabilityCube_isCompact (D : Type*) :
    IsCompact (probabilityCube D) := by
  unfold probabilityCube
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- Shannon entropy is continuous on the full finite array space.  This is a
direct reuse of the compiled coordinatewise finite-limit theorem. -/
private theorem finiteLawEntropy_continuous
    {D : Type*} [Fintype D] :
    Continuous (finiteLawEntropy : (D → ℝ) → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro r
  refine finiteLawEntropy_tendsto (p := fun s : D → ℝ => s) (q := r) ?_
  intro d
  exact (continuous_apply d).continuousAt

/-- Shannon entropy is uniformly continuous on the finite unit cube. -/
private theorem finiteLawEntropy_uniformContinuousOn_cube
    {D : Type*} [Fintype D] :
    UniformContinuousOn (finiteLawEntropy : (D → ℝ) → ℝ)
      (probabilityCube D) :=
  (probabilityCube_isCompact D).uniformContinuousOn_of_continuous
    (finiteLawEntropy_continuous (D := D)).continuousOn

/-- Finite `L¹` control bounds the sup metric on a finite product. -/
private theorem dist_lt_of_finiteLOne_lt
    {D : Type*} [Fintype D] {p q : D → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hclose : finiteLOne p q < δ) :
    dist p q < δ := by
  rw [dist_pi_lt_iff hδ]
  intro d
  calc
    dist (p d) (q d) = |p d - q d| := Real.dist_eq _ _
    _ ≤ finiteLOne p q := abs_sub_le_finiteLOne p q d
    _ < δ := hclose

/-- If two sequences of finite probability laws become close in `L¹`, then
their Shannon entropies differ by a quantity tending to zero.  This is the
uniform-continuity passage in Kamae (1973), Lemma 5.1, pp. 147–148. -/
theorem tendsto_finiteLawEntropy_sub_zero_of_lOne
    {D : Type*} [Fintype D]
    {p q : ℕ → D → ℝ}
    (hp : ∀ᶠ N : ℕ in Filter.atTop,
      IsFiniteProbabilityLaw (p N))
    (hq : ∀ᶠ N : ℕ in Filter.atTop,
      IsFiniteProbabilityLaw (q N))
    (hclose : Filter.Tendsto
      (fun N => finiteLOne (p N) (q N))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun N => finiteLawEntropy (p N) - finiteLawEntropy (q N))
      Filter.atTop (𝓝 0) := by
  classical
  have huniform :=
    finiteLawEntropy_uniformContinuousOn_cube (D := D)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, hentropy⟩ :=
    (Metric.uniformContinuousOn_iff.mp huniform) ε hε
  obtain ⟨Nclose, hNclose⟩ :=
    (Metric.tendsto_atTop.mp hclose) δ hδ
  obtain ⟨Np, hNp⟩ := Filter.eventually_atTop.1 hp
  obtain ⟨Nq, hNq⟩ := Filter.eventually_atTop.1 hq
  refine ⟨max Nclose (max Np Nq), ?_⟩
  intro N hN
  have hNc : Nclose ≤ N := (le_max_left _ _).trans hN
  have hNpq : max Np Nq ≤ N := (le_max_right _ _).trans hN
  have hNpN : Np ≤ N := (le_max_left _ _).trans hNpq
  have hNqN : Nq ≤ N := (le_max_right _ _).trans hNpq
  have hpN := hNp N hNpN
  have hqN := hNq N hNqN
  have hcloseN : finiteLOne (p N) (q N) < δ := by
    have hnonneg := finiteLOne_nonneg (p N) (q N)
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hNclose N hNc
  have hdist : dist (p N) (q N) < δ :=
    dist_lt_of_finiteLOne_lt hδ hcloseN
  have hentropyDist := hentropy
    (p N) (probabilityLaw_mem_cube hpN)
    (q N) (probabilityLaw_mem_cube hqN) hdist
  simpa [Real.dist_eq] using hentropyDist

end

end Agafonov.Kamae1973
