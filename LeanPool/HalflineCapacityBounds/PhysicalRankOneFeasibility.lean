/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.PhysicalMomentTrace
public import LeanPool.HalflineCapacityBounds.HalflineMomentumResourceTrace

/-! Source DRE9 §3 N=1 rank-one density sufficiency, with actual positive
particle and physical E/Q traces. This does not assert arbitrary-density
necessity, the weighted H1_0 converse, all-N realization or optimization. -/

@[expose] public section

noncomputable section
open MeasureTheory InnerProductSpace
open scoped ENNReal ComplexOrder
namespace CXS6105f.DirichletCore
open HalflineGround C112.Hilbert

/-- Literal graph orbital E/Q are exactly the rank-one density form traces.
No physical cutoff representation or domain-converse premise is used. -/
theorem graphPureDensity_physical_traces {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    {g : GraphPoint} (hg : g ∈ dirichletGraph)
    (hn : (∫ u, ‖g.1 u‖ ^ 2 ∂halfline) = 1) :
    physicalEnergyTrace b (graphPureDensity g) = ENNReal.ofReal (graphPhysicalE g) ∧
    physicalPositionTrace b (graphPureDensity g) = ENNReal.ofReal (graphPhysicalQ g) := by
  have hnorm := graph_normalized_norm hn
  constructor
  · rw [graphPureDensity,physicalEnergyTrace_rankOne b hnorm]
    exact extendedMoment_eq_integral (graph_resource_integrable hg).2.1
  · rw [graphPureDensity,physicalPositionTrace_rankOne b hnorm]
    exact extendedMoment_eq_integral (graph_inverseFourier_position hg).1

/-- The physical momentum trace also agrees with the constructed actual
endomorphism cutoff trace used by the existing Hilbert resource modules. -/
theorem graphPureDensity_energy_cutoff_agrees {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    {g : GraphPoint} (hg : g ∈ dirichletGraph)
    (hn : (∫ u, ‖g.1 u‖ ^ 2 ∂halfline) = 1) :
    physicalEnergyTrace b (graphPureDensity g) =
      positiveResourceTrace b momentumResourceCutoffs (graphPureDensity g) := by
  rw [(graphPureDensity_physical_traces b hg hn).1]
  exact (momentumResourceTrace_rankOne_graph b hg).symm

/-- Every a>0 literal source Gaussian is an actual Pauli rank-one density
with both physical form traces identified, not only an orbital certificate. -/
theorem scaledGaussian_density_certificate {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    {a : ℝ} (ha : 0 < a) :
    let G := graphPureDensity (gaussianGraphPointA a ha)
    G.IsPositive ∧ (1-G).IsPositive ∧ IsStarProjection G ∧
    positiveParticleTrace b G = 1 ∧ Module.finrank ℂ G.range = 1 ∧
    physicalEnergyTrace b G = ENNReal.ofReal (3/(2*a)) ∧
    physicalPositionTrace b G = ENNReal.ofReal (3*a/2) := by
  dsimp only
  obtain ⟨hp,hc,hs,-,ht,hr,-⟩ := normalized_graph_pauli_certificate b
    (gaussianA_mem_dirichletGraph ha) (gaussianGraphPointA_normalized ha)
  have htr := graphPureDensity_physical_traces b (gaussianA_mem_dirichletGraph ha)
    (gaussianGraphPointA_normalized ha)
  rw [gaussianGraphPointA_physicalE ha,gaussianGraphPointA_physicalQ ha] at htr
  exact ⟨hp,hc,hs,ht,hr,htr.1,htr.2⟩

/-- Source Eq.(3.1), N=1 sufficiency, in the actual density feasible set.
The produced density is an orthogonal rank-one projector. -/
theorem oneparticle_density_budget_sufficient {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    (E₀ Q₀ : ℝ) (hE₀ : 0 < E₀) (hbudget : (9 : ℝ) / 4 ≤ E₀ * Q₀) :
    ∃ G : HL2 →L[ℂ] HL2, G.IsPositive ∧ (1-G).IsPositive ∧
      IsStarProjection G ∧ positiveParticleTrace b G = 1 ∧
      Module.finrank ℂ G.range = 1 ∧
      physicalEnergyTrace b G ≤ ENNReal.ofReal E₀ ∧
      physicalPositionTrace b G ≤ ENNReal.ofReal Q₀ := by
  obtain ⟨g,hg,hn,-,-,-,-,hE,hQ⟩ := (oneparticle_physical_budget_iff E₀ Q₀ hE₀).mpr hbudget
  obtain ⟨hp,hc,hs,-,ht,hr,-⟩ := normalized_graph_pauli_certificate b hg hn
  have htr := graphPureDensity_physical_traces b hg hn
  refine ⟨graphPureDensity g,hp,hc,hs,ht,hr,?_,?_⟩
  · rw [htr.1]; exact ENNReal.ofReal_le_ofReal hE
  · rw [htr.2]; exact ENNReal.ofReal_le_ofReal hQ

/-- Exact feasibility iff restricted to the normalized unchanged graph pure
projectors. General positive-density necessity is a separate open bridge. -/
theorem oneparticle_graph_density_budget_iff {ι : Type*} (b : HilbertBasis ι ℂ HL2)
    (E₀ Q₀ : ℝ) (hE₀ : 0 < E₀) (hQ₀ : 0 ≤ Q₀) :
    (∃ g : GraphPoint, g ∈ dirichletGraph ∧
      (∫ u, ‖g.1 u‖^2 ∂halfline) = 1 ∧
      physicalEnergyTrace b (graphPureDensity g) ≤ ENNReal.ofReal E₀ ∧
      physicalPositionTrace b (graphPureDensity g) ≤ ENNReal.ofReal Q₀) ↔
      (9:ℝ)/4 ≤ E₀*Q₀ := by
  constructor
  · rintro ⟨g,hg,hn,hE,hQ⟩
    have htr := graphPureDensity_physical_traces b hg hn
    rw [htr.1,ENNReal.ofReal_le_ofReal_iff hE₀.le] at hE
    rw [htr.2,ENNReal.ofReal_le_ofReal_iff hQ₀] at hQ
    have hprod := (normalized_graph_physical_certificate hg hn).2.2.2.2
    have hQpos : 0 ≤ graphPhysicalQ g := integral_nonneg (fun q => by positivity)
    exact hprod.trans (mul_le_mul hE hQ hQpos hE₀.le)
  · intro hbudget
    obtain ⟨g,hg,hn,-,-,-,-,hE,hQ⟩ := (oneparticle_physical_budget_iff E₀ Q₀ hE₀).mpr hbudget
    have htr := graphPureDensity_physical_traces b hg hn
    refine ⟨g,hg,hn,?_,?_⟩
    · rw [htr.1]; exact ENNReal.ofReal_le_ofReal hE
    · rw [htr.2]; exact ENNReal.ofReal_le_ofReal hQ

end CXS6105f.DirichletCore
