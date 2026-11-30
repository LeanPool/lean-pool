/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.DividedConnectionField
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionLocalData

/-!
# Local connection data in the original time variable

Source: §2.3, lines 232–249. This specializes the existing local connection construction
without changing physical time windows or identifying the total physical hit selectors.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- Apply the local connection construction to the divided family.
Source: §2.3, lines 232–249, and PROOF_ROUTE Section 2, items 3–4.

Proof: the positive divisor makes the family jointly smooth; vanishing perturbation
jets fix both equilibria and linearizations. The tangent eigenvector and the supplied
opposite eigenvalue give the two saddle spectra. The reference orbit solves the divided
field at q=0. Injectivity of the closed arc separates the endpoints. The section
transversality convention differs by a minus sign; reversing that determinant preserves
nonvanishing. Apply connectionLocalData with the entire finite parameter space and the
product state domain. Retain its smooth coordinates, actual divided ODE witnesses,
reference tail/corridor data, and uniqueness conclusions. -/
theorem dividedConnectionLocalData {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T) :
    ∃ (W : Set (I → ℝ)) (L : SeparatrixGap.LocalData W (D.dividedField T)),
      L.domain ⊆ (univ ×ˢ D.domain) ∧
      L.crossSection.radius ≤ D.crossSection.radius ∧
      L.crossSection.parametrization = D.crossSection.parametrization ∧
      L.crossSection.coordinate = D.crossSection.coordinate ∧
      (∀ q ∈ W, L.outgoing.equilibrium q = D.pointMinus ∧
        L.incoming.equilibrium q = D.pointPlus) ∧
      (∀ q ∈ W,
        L.outgoing.ray q = L.outgoing.ray 0 ∧ L.incoming.ray q = L.incoming.ray 0) ∧
      Tendsto (fun t ↦ ‖D.gamma t - D.pointMinus‖⁻¹ • (D.gamma t - D.pointMinus))
        atBot (𝓝 (L.outgoing.ray 0)) ∧
      Tendsto (fun t ↦ ‖D.gamma t - D.pointPlus‖⁻¹ • (D.gamma t - D.pointPlus))
        atTop (𝓝 (L.incoming.ray 0)) ∧
      (∃ Tminus Tplus : ℝ,
        Tminus ∈ Ioo L.outgoing.timeMin L.outgoing.timeMax ∧
        Tplus ∈ Ioo L.incoming.timeMin L.incoming.timeMax ∧
        (∀ t ≤ -Tminus, D.gamma t ∈ Metric.ball D.pointMinus L.outgoing.radius) ∧
        (∀ t, Tplus ≤ t → D.gamma t ∈ Metric.ball D.pointPlus L.incoming.radius) ∧
        (∀ t ∈ Icc (-Tminus) 0, D.gamma t ∈ L.outgoing.corridor) ∧
        (∀ t ∈ Icc 0 Tplus, D.gamma t ∈ L.incoming.corridor)) ∧
      (∀ t : ℝ, D.gamma t ∈ L.crossSection.image → t = 0) ∧
      ContDiffOn ℝ ∞ L.unstableCoordinate W ∧
      ContDiffOn ℝ ∞ L.stableCoordinate W ∧
      (∀ q ∈ W, ∀ s : ℝ, SeparatrixGap.IsUnstableHit L.outgoing q s →
        s = L.unstableCoordinate q) ∧
      (∀ q ∈ W, ∀ s : ℝ, SeparatrixGap.IsStableHit L.incoming q s →
        s = L.stableCoordinate q) := by
  have hends : D.pointMinus ∈ D.domain ∧ D.pointPlus ∈ D.domain :=
    ⟨D.curve_mem_domain 0 (D.interval_subset_arcDomain (by norm_num)),
      D.curve_mem_domain 1 (D.interval_subset_arcDomain (by norm_num))⟩
  have htrans : (deriv D.crossSection.parametrization 0) 0 *
      D.dividedField T 0 (D.gamma 0) 1 -
      (deriv D.crossSection.parametrization 0) 1 * D.dividedField T 0 (D.gamma 0) 0 ≠ 0 := by
    rw [D.dividedField_zero T hT (D.gamma_mem_domain 0)]
    intro h
    apply D.section_transverse
    nlinarith
  obtain ⟨W, L, _, hrest⟩ := SeparatrixGap.connectionLocalData
    (univ : Set (I → ℝ)) isOpen_univ (mem_univ _)
    (univ ×ˢ D.domain) (isOpen_univ.prod D.domain_open)
    (D.dividedField T) (D.dividedField_joint_smooth T hT univ)
    D.pointMinus D.pointPlus D.pointMinus_ne_pointPlus
    (fun q _ ↦ ⟨⟨mem_univ _, hends.1⟩, ⟨mem_univ _, hends.2⟩⟩)
    (fun q _ ↦ ⟨(D.dividedField_endpoint_jets T hT q).1.1,
      (D.dividedField_endpoint_jets T hT q).2.1⟩)
    (fun q _ ↦ ⟨(D.dividedField_endpoint_jets T hT q).1.2.trans
      (D.dividedField_endpoint_jets T hT 0).1.2.symm,
      (D.dividedField_endpoint_jets T hT q).2.2.trans
      (D.dividedField_endpoint_jets T hT 0).2.2.symm⟩)
    (D.dividedField_saddles T hT) D.gamma (D.gamma_divided_integralCurve T hT)
    (fun t ↦ ⟨mem_univ _, D.gamma_mem_domain t⟩)
    (fun t ↦ by rw [D.dividedField_zero T hT (D.gamma_mem_domain t)]; exact D.gamma_regular t)
    D.gamma_atBot D.gamma_atTop D.crossSection D.section_zero htrans
  exact ⟨W, L, hrest⟩

end Hilbert16.Melnikov
