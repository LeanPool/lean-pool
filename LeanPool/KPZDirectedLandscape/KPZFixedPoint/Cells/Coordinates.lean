/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Height.Defs2
public import LeanPool.KPZDirectedLandscape.TASEP.Discrete.Kernel
import LeanPool.KPZDirectedLandscape.TASEP.Height.Counts2

/-!
# Microscopic coordinates for packed observations

MQR (3.1) fixes the clock and height units. The weak height event uses the
strict particle cutoff one lattice step below the rounded observation.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The microscopic TASEP time corresponding to macroscopic time `r` at scale `ε`. -/
noncomputable def packedMicroTime (ε r : TASEP.Positive) : ℝ≥0 :=
  ⟨2 * r.val / (ε.val * Real.sqrt ε.val),
    div_nonneg (mul_nonneg (by norm_num) r.property.le)
      (mul_nonneg ε.property.le (Real.sqrt_nonneg _))⟩

/-- The lattice coordinate obtained by rounding the rescaled height displacement. -/
noncomputable def packedCell {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (x b v : ℝ) : ℤ :=
  TASEP.latticeObservation h ε x - 1 - ⌊(v - b) / Real.sqrt ε.val⌋

/-- The particle label read at the packed-wedge observation point. -/
noncomputable def packedLabel {k : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (x b : ℝ) : ℕ :=
  (TASEP.observationLabel h ε r x b).toNat

/-- The initial lattice height of the packed wedge at spatial coordinate zero. -/
noncomputable def packedAnchor {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) : ℤ := TASEP.packedInitialHeight h ε 0

/-- The starting lattice height with the rounded rescaled offset `z`. -/
noncomputable def packedStart {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) (z : ℝ) : ℤ :=
  packedAnchor h ε - ⌊z / Real.sqrt ε.val⌋

/-- The packed TASEP kernel embedded in continuous height cells and divided by cell width. -/
noncomputable def packedEmbeddedKernel {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ)
    (labels : Fin m ↪ Fin (TASEP.packedSites h ε).card) (u v : Fin m × ℝ) : ℝ :=
  (Real.sqrt ε.val)⁻¹ *
    TASEP.hittingKernel (packedMicroTime ε r) (TASEP.configOfSites (TASEP.packedSites h ε))
      (labels v.1, packedCell h ε (ξ v.1) (b v.1) v.2)
      (labels u.1, packedCell h ε (ξ u.1) (b u.1) u.2)

/-- The cutoff in real form for the discrete gap measure. -/
theorem packedCdf_eq_gap_probability {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ)
    (labels : Fin m ↪ Fin (TASEP.packedSites h ε).card)
    (hl : ∀ i, ((labels i).val : ℤ) + 1 = TASEP.observationLabel h ε r (ξ i) (b i)) :
    TASEP.packedCdf h ε r ξ b =
      (TASEP.law (packedMicroTime ε r) (TASEP.configOfSites (TASEP.packedSites h ε))).real
        {y | ∀ i, ((TASEP.latticeObservation h ε (ξ i) - 1 : ℤ) : ℝ) <
          (y.val (labels i) : ℝ)} := by
  apply congrArg (TASEP.law (packedMicroTime ε r)
    (TASEP.configOfSites (TASEP.packedSites h ε))).real
  ext y
  simp only [mem_ofPred_eq, Int.cast_lt]
  exact forall_congr' fun i =>
    TASEP.packed_height_le_iff_lt_particle h ε r (ξ i) (b i) y (labels i) (hl i)

end KPZDirectedLandscape.KPZFixedPoint
