/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.HalflineCapacityBounds.WeakDerivativeGraphConverse
public import LeanPool.HalflineCapacityBounds.PhysicalFiniteWeakDerivative

/-! Physical Resource Domain Converse for the accepted finite-energy statements. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace CXS6105f.DirichletCore

/-- Finite literal momentum E and normalized inverse-Fourier position Q supply
actual membership in the unchanged weighted Dirichlet graph. -/
theorem finite_physical_moments_mem_graph (F : HL2)
    (hE : extendedMoment HalflineGround.halfline F ≠ ⊤)
    (hQ : extendedMoment volume (physicalWavefunction F) ≠ ⊤) :
    ∃ g : GraphPoint, g ∈ dirichletGraph ∧ g.1 = F := by
  have hiE : Integrable (fun x => x^2 * ‖F x‖^2) HalflineGround.halfline :=
    (extendedMoment_lt_top_iff_integrable (Lp.aestronglyMeasurable F)).mp
      (lt_top_iff_ne_top.mpr hE)
  have hwM : MemLp (fun x => x • F x) 2 HalflineGround.halfline := by
    apply (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_id.smul (Lp.aestronglyMeasurable F))).mpr
    change Integrable (fun x => ‖x • F x‖^2) HalflineGround.halfline
    simpa only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using hiE
  let W : HL2 := hwM.toLp (fun x => x • F x)
  obtain ⟨V,hV⟩ := physicalWavefunction_finite_extendedMoment_has_fullLineWeakDerivative F
    (lt_top_iff_ne_top.mpr hQ)
  refine ⟨(F,W,fullLineRestrictLp V), ?_, rfl⟩
  exact zeroExtend_weak_derivative_mem_dirichletGraph F W V (MemLp.coeFn_toLp hwM) hV

/-- Exact physical-form domain: actual finite E/Q moments are equivalent to
an actual point of the unchanged weighted positive compact-core closure. -/
theorem physical_resource_domain_iff (F : HL2) :
    (∃ g : GraphPoint, g ∈ dirichletGraph ∧ g.1 = F) ↔
      extendedMoment HalflineGround.halfline F ≠ ⊤ ∧
      extendedMoment volume (physicalWavefunction F) ≠ ⊤ := by
  constructor
  · rintro ⟨g,hg,hF⟩
    have he := (graph_resource_integrable hg).2.1
    obtain ⟨hq,-⟩ := graph_inverseFourier_position hg
    change Integrable (fun q => q^2 * ‖physicalWavefunction g.1 q‖^2) volume at hq
    rw [hF] at he hq
    exact ⟨lt_top_iff_ne_top.mp ((extendedMoment_lt_top_iff_integrable
      (Lp.aestronglyMeasurable F)).mpr he),
      lt_top_iff_ne_top.mp ((extendedMoment_lt_top_iff_integrable
        (physicalWavefunction_memLp F).aestronglyMeasurable).mpr hq)⟩
  · rintro ⟨hE,hQ⟩
    exact finite_physical_moments_mem_graph F hE hQ

/-- The sharp source N=1 scalar inequality now applies to every normalized
finite-physical-resource state, without an extra graph-membership premise. -/
theorem normalized_physical_resource_uncertainty (F : HL2) (hn : ‖F‖ = 1)
    (hE : extendedMoment HalflineGround.halfline F ≠ ⊤)
    (hQ : extendedMoment volume (physicalWavefunction F) ≠ ⊤) :
    Integrable (fun u => u^2 * ‖F u‖^2) HalflineGround.halfline ∧
    Integrable (fun q => q^2 * ‖physicalWavefunction F q‖^2) volume ∧
    (9:ℝ)/4 ≤ (∫ u, u^2 * ‖F u‖^2 ∂HalflineGround.halfline) *
      (∫ q, q^2 * ‖physicalWavefunction F q‖^2) := by
  obtain ⟨g,hg,hF⟩ := finite_physical_moments_mem_graph F hE hQ
  have hnorm : ∫ u, ‖g.1 u‖^2 ∂HalflineGround.halfline = 1 := by
    rw [L2_integral_squared_norm,hF,hn]
    norm_num
  obtain ⟨-, -, hEi, hQi, hi⟩ := normalized_graph_physical_certificate hg hnorm
  simpa only [hF] using And.intro hEi (And.intro hQi hi)

end CXS6105f.DirichletCore
