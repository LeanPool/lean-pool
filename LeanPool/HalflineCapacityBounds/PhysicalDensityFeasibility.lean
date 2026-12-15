/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.PhysicalOrbitalOscillator
public import LeanPool.HalflineCapacityBounds.PhysicalResourceDomainConverse

/-! Physical Density Feasibility for the accepted finite-energy statements. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal ComplexOrder
namespace CXS6105f.DirichletCore
open HalflineGround C112.Hilbert
/-- Every finite physical E/Q state obeys the source oscillator bound, with
actual membership in the unchanged Dirichlet graph derived rather than assumed. -/
theorem finite_physical_moments_oscillator (F : HL2)
    (hE : extendedMoment halfline F ≠ ∞)
    (hQ : extendedMoment volume (physicalWavefunction F) ≠ ∞) (k : ℝ) :
    ENNReal.ofReal (3*k*‖F‖^2) ≤
      extendedMoment volume (physicalWavefunction F)+
        ENNReal.ofReal (k^2)*extendedMoment halfline F := by
  obtain ⟨g,hg,hF⟩ := finite_physical_moments_mem_graph F hE hQ
  simpa only [hF] using graph_extendedPhysical_oscillator hg k

/-- The genuine physical oscillator trace lower bound for every positive
bounded density with finite literal form traces, in every Hilbert basis. -/
theorem physicalDensity_oscillator {ι : Type*}
    (b : HilbertBasis ι ℂ HL2) {G : HL2 →L[ℂ] HL2} (hG : G.IsPositive)
    (hE : physicalEnergyTrace b G ≠ ∞) (hQ : physicalPositionTrace b G ≠ ∞)
    (k : ℝ) (hk : 0 ≤ k) :
    ENNReal.ofReal (3*k)*positiveParticleTrace b G ≤
      physicalPositionTrace b G+ENNReal.ofReal (k^2)*physicalEnergyTrace b G := by
  apply physicalDensity_oscillator_of_orbital_bound b hG k hk
  intro i
  have hi := physicalDensity_images_finite b G hE hQ i
  exact finite_physical_moments_oscillator _ hi.1 hi.2 k

/-- Source N=1 necessity for arbitrary positive densities and actual physical
resource traces. No graph, eigenbasis, rank-one or Pauli premise is assumed. -/
theorem oneparticle_physical_density_budget_necessary {ι : Type*}
    (b : HilbertBasis ι ℂ HL2) {G : HL2 →L[ℂ] HL2} (hG : G.IsPositive)
    (ht : positiveParticleTrace b G = 1) (E₀ Q₀ : ℝ)
    (hE₀ : 0 ≤ E₀) (hQ₀ : 0 ≤ Q₀)
    (hE : physicalEnergyTrace b G ≤ ENNReal.ofReal E₀)
    (hQ : physicalPositionTrace b G ≤ ENNReal.ofReal Q₀) :
    0 < E₀ ∧ (9:ℝ)/4 ≤ E₀*Q₀ := by
  have hEfinite : physicalEnergyTrace b G ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hQfinite : physicalPositionTrace b G ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ
  apply physical_oneparticle_density_budget_of_orbital_bound b hG ht E₀ Q₀ hE₀ hQ₀ hE hQ
  intro k hk i
  have hi := physicalDensity_images_finite b G hEfinite hQfinite i
  exact finite_physical_moments_oscillator _ hi.1 hi.2 k

/-- Exact source N=1 feasibility with the literal physical form traces for
arbitrary Pauli-admissible densities. Necessity uses every positive density;
sufficiency constructs the previously established actual Gaussian projector. -/
theorem oneparticle_physical_density_budget_iff {ι : Type*}
    (b : HilbertBasis ι ℂ HL2) (E₀ Q₀ : ℝ)
    (hE₀ : 0 < E₀) (hQ₀ : 0 ≤ Q₀) :
    (∃ G : HL2 →L[ℂ] HL2, G.IsPositive ∧ (1-G).IsPositive ∧
      positiveParticleTrace b G=1 ∧
      physicalEnergyTrace b G ≤ ENNReal.ofReal E₀ ∧
      physicalPositionTrace b G ≤ ENNReal.ofReal Q₀) ↔
      (9:ℝ)/4 ≤ E₀*Q₀ := by
  constructor
  · rintro ⟨G,hG,hC,ht,hE,hQ⟩
    exact (oneparticle_physical_density_budget_necessary b hG ht E₀ Q₀ hE₀.le hQ₀ hE hQ).2
  · intro hbudget
    obtain ⟨G,hG,hC,hP,ht,hr,hE,hQ⟩ :=
      oneparticle_density_budget_sufficient b E₀ Q₀ hE₀ hbudget
    exact ⟨G,hG,hC,ht,hE,hQ⟩
end CXS6105f.DirichletCore
