/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Invertible derivative of the actual host gap map

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 239–250,
and §2.4, lines 269–280. DAG node: `G11_GapDerivativeEquiv`.
This connects the matrix certified by `fullRank` to the continuous linear equivalence
required by `parameter_gap_inverse`, without changing the section coordinates.
-/

@[expose] public section

namespace Hilbert16.HostSectionGaps

open HostSourceFamily

/-- A nonsingular source gap Jacobian is the same invertible derivative needed by the
parameter inverse theorem.

Source: source §2.3, Lemma `lem:melnikov`, followed by the parameter inverse step of §2.4.
The matrix entries are the images of the coordinate unit vectors under `qDerivative D`.
Thus `LinearMap.toMatrix'` is exactly `jacobian D`. The matrix and linear-map determinants
agree, so Mathlib upgrades the continuous linear map to a continuous linear equivalence.
Its underlying map is unchanged; rewrite the supplied derivative certificate by this
equality. Differentiability is an explicit premise because `qDerivative` uses total `fderiv`.
-/
theorem gapDerivativeEquiv {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D : Data d T)
    (hderiv : HasFDerivAt (fun q : Edge s → ℝ ↦ gap D (q, 0)) (qDerivative D) 0)
    (hdet : (jacobian D).det ≠ 0) :
    ∃ A : (Edge s → ℝ) ≃L[ℝ] (Edge s → ℝ),
      (A : (Edge s → ℝ) →L[ℝ] (Edge s → ℝ)) = qDerivative D ∧
      HasFDerivAt (fun q : Edge s → ℝ ↦ gap D (q, 0))
        (A : (Edge s → ℝ) →L[ℝ] (Edge s → ℝ)) 0 := by
  have hmatrix : LinearMap.toMatrix' (qDerivative D).toLinearMap = jacobian D := by
    ext i j
    exact LinearMap.toMatrix'_apply _ i j
  have hlinear : (qDerivative D).det ≠ 0 := by
    change LinearMap.det (qDerivative D).toLinearMap ≠ 0
    rw [← LinearMap.det_toMatrix', hmatrix]
    exact hdet
  refine ⟨(qDerivative D).toContinuousLinearEquivOfDetNeZero hlinear, ?_, ?_⟩
  · exact ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  · simpa only [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using hderiv

end Hilbert16.HostSectionGaps
