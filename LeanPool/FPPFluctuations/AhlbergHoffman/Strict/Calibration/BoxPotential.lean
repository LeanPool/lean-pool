/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Calibration.FinitePotential
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.BoundaryMean.Mean

/-!
# Potentials on closed boxes and their mean error

The finite target set includes the starting vertex, giving the lower bound
`p_N(x) ≥ h(x)` directly. The upper error is controlled by the boundary-mean quantity.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Calibration

/-- The integer vertices in the square of radius `N` centered at the origin. -/
def vertexBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ))

theorem zero_mem_vertexBox (N : ℕ) : (0 : ℤ × ℤ) ∈ vertexBox N := by
  simp only [vertexBox, Finset.mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero]
  omega

theorem vertexBox_nonempty (N : ℕ) : (vertexBox N).Nonempty := ⟨0, zero_mem_vertexBox N⟩

/-- The finite potential with boundary vertices taken from the centered square. -/
def boxPotential (h : Plane →L[ℝ] ℝ) (N : ℕ) (ω : Config) (x : ℤ × ℤ) : ℝ :=
  finitePotential h (vertexBox N) (vertexBox_nonempty N) ω x

theorem measurable_boxPotential (h : Plane →L[ℝ] ℝ) (N : ℕ) (x : ℤ × ℤ) :
    Measurable (fun ω => boxPotential h N ω x) :=
  measurable_finitePotential h _ _ x

theorem le_boxPotential (h : Plane →L[ℝ] ℝ) (N : ℕ) (ω : Config)
    {x : ℤ × ℤ} (hx : x ∈ vertexBox N) : h (toPlane x) ≤ boxPotential h N ω x := by
  have hh := term_le_finitePotential h (vertexBox N) (vertexBox_nonempty N) ω x hx
  simpa only [boxPotential, Shape.passageTime_self, NNReal.coe_zero, sub_zero] using hh

theorem vertexBox_sub_bound {N : ℕ} {x y : ℤ × ℤ}
    (hx : x ∈ vertexBox N) (hy : y ∈ vertexBox N) :
    ∀ i : Fin 2, |toPlane (y - x) i| ≤ (2 * N : ℝ≥0) := by
  simp only [vertexBox, Finset.mem_Icc, Prod.le_def] at hx hy
  intro i
  fin_cases i <;> simp only [toPlane, Prod.fst_sub, Prod.snd_sub,
    Int.cast_sub, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
  · rw [abs_le]
    constructor <;> push_cast <;> linarith only [show -(N : ℝ) ≤ x.1 by exact_mod_cast hx.1.1,
      show (x.1 : ℝ) ≤ N by exact_mod_cast hx.2.1,
      show -(N : ℝ) ≤ y.1 by exact_mod_cast hy.1.1,
      show (y.1 : ℝ) ≤ N by exact_mod_cast hy.2.1]
  · rw [abs_le]
    constructor <;> push_cast <;> linarith only [show -(N : ℝ) ≤ x.2 by exact_mod_cast hx.1.2,
      show (x.2 : ℝ) ≤ N by exact_mod_cast hx.2.2,
      show -(N : ℝ) ≤ y.2 by exact_mod_cast hy.1.2,
      show (y.2 : ℝ) ≤ N by exact_mod_cast hy.2.2]

theorem boxPotential_sub_le {μ : PlaneNorm} (h : Plane →L[ℝ] ℝ)
    (hdom : ∀ u, h u ≤ μ.val u) (N : ℕ) (ω : Config)
    {x : ℤ × ℤ} (hx : x ∈ vertexBox N) :
    boxPotential h N ω x - h (toPlane x) ≤
      boundaryDeviation μ (Shape.shift x ω) (2 * N) := by
  apply sub_le_iff_le_add.mpr
  unfold boxPotential finitePotential
  apply Finset.sup'_le (vertexBox_nonempty N)
  intro y hy
  have hdev := le_ciSup (BoundaryMean.bddAbove_boundaryDeviation μ (Shape.shift x ω) (2 * N))
    (⟨y - x, vertexBox_sub_bound hx hy⟩ :
      {z : ℤ × ℤ // ∀ i : Fin 2, |toPlane z i| ≤ (2 * N : ℝ≥0)})
  change |(passageTime (Shape.shift x ω) 0 (y - x) : ℝ) - μ.val (toPlane (y - x))| ≤
    boundaryDeviation μ (Shape.shift x ω) (2 * N) at hdev
  rw [Shape.passageTime_shift, zero_add, sub_add_cancel] at hdev
  have hh : h (toPlane y) - h (toPlane x) ≤ μ.val (toPlane (y - x)) := by
    rw [← map_sub, ← R413.toPlane_sub]
    exact hdom _
  have hd := (abs_le.mp hdev).1
  linarith only [hh, hd]

end AhlbergHoffman.Strict.Calibration
