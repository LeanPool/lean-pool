/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.InvariantSaddles

/-!
# Recovering reference transversality from actual source gap data

Source: §2.3, lines 233–249. At zero perturbation the physical field is a scalar
multiple of the reference field. Nonzero physical transversality therefore implies
reference transversality, without needing to divide by that scalar.
-/

@[expose] public section

noncomputable section

namespace Hilbert16

open Set HostSourceFamily HostSectionGaps
open Hilbert16Target (fieldValue)

/-- Any actual source gap witness certifies that its matching section centers are
on the open source edges and transverse to the unperturbed field.

Source: §2.3, lines 233–249; DAG `G08_SourceSectionAdmissibility`.
Proof: the supplied section position is in `(0,1)`, so its parametrized point is in
the open edge image. At zero perturbation the finite perturbation sum vanishes.
Thus the physical determinant is minus the time factor times the reference
determinant (the two interfaces use opposite determinant conventions). A zero
reference determinant would contradict the supplied physical transversality.
Neither positivity of the time parameter nor equality of section radii is needed.
-/
theorem source_section_admissibility {s : ℕ} (d : HostSourceFamily.Data s)
    {T : ℝ} (D : HostSectionGaps.Data d T)
    (sections : Edge s → SeparatrixGap.SignedSection)
    (hmatch : ∀ e,
      (D.localData e).crossSection.parametrization = (sections e).parametrization) :
    (∀ e, (sections e).parametrization 0 ∈
      InvariantSaddles.coordinates '' edgeSet d.labeling.geometry e) ∧
    (∀ e,
      fieldValue (unperturbedField d 0) ((sections e).parametrization 0) 0 *
          (deriv (sections e).parametrization 0) 1 -
        fieldValue (unperturbedField d 0) ((sections e).parametrization 0) 1 *
          (deriv (sections e).parametrization 0) 0 ≠ 0) := by
  constructor
  · intro e
    rw [← hmatch e, D.section_origin e]
    exact ⟨d.labeling.geometry.edge e (D.sectionPosition e),
      ⟨D.sectionPosition e, D.sectionPosition_mem e, rfl⟩, rfl⟩
  · intro e hzero
    have ht := (D.localData e).transverse 0 (D.localData e).zero_mem 0
      ⟨neg_neg_of_pos (D.localData e).crossSection.radius_pos,
        (D.localData e).crossSection.radius_pos⟩
    rw [hmatch e] at ht
    have hfield (z : Hilbert16Target.Plane) (i : Fin 2) :
        parameterField d T 0 z i =
          MvPolynomial.eval z (PerturbationFamily.timeFactor (perturbationData d) T) *
            fieldValue (unperturbedField d 0) z i := by
      simp [parameterField, field, polynomialField, PerturbationFamily.field, fieldValue]
    simp only [hfield] at ht
    apply ht
    calc
      _ = -MvPolynomial.eval ((sections e).parametrization 0)
          (PerturbationFamily.timeFactor (perturbationData d) T) *
        (fieldValue (unperturbedField d 0) ((sections e).parametrization 0) 0 *
            (deriv (sections e).parametrization 0) 1 -
          fieldValue (unperturbedField d 0) ((sections e).parametrization 0) 1 *
            (deriv (sections e).parametrization 0) 0) := by ring
      _ = 0 := by rw [hzero, mul_zero]

end Hilbert16
