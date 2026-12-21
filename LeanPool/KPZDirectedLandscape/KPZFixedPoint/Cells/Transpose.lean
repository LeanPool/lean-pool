/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Cells.CellProduct

/-!
# Reflected discrete minors

Equations (3.21)–(3.22) of the Acta edition of MQR reflect the height coordinates
and transpose the kernel.
Here the reflected height coordinate is the cell map. Transposing the
sampled matrix preserves its determinant, and row rescaling gives one inverse
mesh factor per row.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem packed_embedded_minor_eq_scaled {k m j : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ)
    (labels : Fin m ↪ Fin (TASEP.packedSites h ε).card) (z : Fin j → Fin m × ℝ) :
    let K := fun (u v : Fin m × ℤ) =>
      TASEP.hittingKernel (packedMicroTime ε r) (TASEP.configOfSites (TASEP.packedSites h ε))
        (labels u.1, u.2) (labels v.1, v.2)
    Fredholm.minor (packedEmbeddedKernel h ε r ξ b labels) z =
      (Real.sqrt ε.val)⁻¹ ^ j * Fredholm.minor K (packedCellTuple h ε ξ b z) := by
  intro K
  let A : Matrix (Fin j) (Fin j) ℝ :=
    Matrix.of fun i l => K (packedCellTuple h ε ξ b z i) (packedCellTuple h ε ξ b z l)
  change ((Real.sqrt ε.val)⁻¹ • A.transpose).det = (Real.sqrt ε.val)⁻¹ ^ j * A.det
  rw [Matrix.det_smul, Matrix.det_transpose, Fintype.card_fin]

end KPZDirectedLandscape.KPZFixedPoint
