/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19FieldSectors.Stage2.PointSource

/-! # Gradient -/

@[expose] public section

/-! Two-radius clock contrast. The mesh limit precedes the short-baseline limit. -/

noncomputable section
namespace LeanNewton
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open scoped LeanEinstein.Stage2

/-- Source energy derivative measured at the origin. -/
def sourceMass : ℝ := 12*D/χref

theorem source_calibration (n : ℕ) :
    HasDerivAt (fun s => nativeEnergy (history s n) (history s (n+1)) 0)
      sourceMass 0 ∧ 0 < sourceMass := by
  refine ⟨?_, div_pos (mul_pos (by norm_num) background_interior.2.1) (by norm_num)⟩
  simpa [sourceMass] using (measured_point_response n).1 0

/-- The clock-gradient coefficient in the point-source normalization. -/
def coupling : ℝ := 1 / (4 * Real.pi * (12 * D))

theorem coupling_pos : 0 < coupling := by
  have h := background_interior.2.1
  unfold coupling
  positivity

/-- Dimensionless clock deficit per unit source parameter at mesh size a. -/
def reading (n : ℕ) (a : ℝ) (i : Site) : ℝ :=
  deriv (fun s => relativeDent (s/a) n i) 0

/-- Outward signed slope. The separation is a fixed continuum baseline.
No differentiation through an uncontrolled far-field error. -/
theorem contrast (n : ℕ) (a : ℕ → ℝ) (inner outer : ℕ → Site)
    (positive : ∀ j, 0 < a j) (mesh : Tendsto a atTop (𝓝 0))
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hin : Tendsto (fun j => a j * latticeRadius (inner j)) atTop (𝓝 r))
    (hout : Tendsto (fun j => a j * latticeRadius (outer j)) atTop (𝓝 (r + b))) :
    Tendsto (fun j => (reading n (a j) (outer j) - reading n (a j) (inner j)) / b)
      atTop (𝓝 (-(coupling * sourceMass) / (r * (r + b)))) := by
  have x := continuum_point n a inner positive mesh hr hin
  have y := continuum_point n a outer positive mesh (add_pos hr hb) hout
  convert (y.sub x).div_const b using 2
  · rfl
  unfold coupling sourceMass
  have hD := background_interior.2.1
  field_simp
  ring

/-- Only the gradient of the clock signal is inferred here. -/
theorem radial_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun b : ℝ => -(coupling * sourceMass) / (r * (r + b)))
      (𝓝[>] 0) (𝓝 (-(coupling * sourceMass) / r^2)) ∧
      -(coupling * sourceMass) / r^2 < 0 := by
  constructor
  · have f : ContinuousAt (fun b : ℝ => -(coupling * sourceMass) / (r * (r + b))) 0 := by
      fun_prop (disch := positivity)
    simpa [sq] using f.continuousWithinAt (s := Set.Ioi 0)
      |>.tendsto
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos
      (mul_pos coupling_pos (source_calibration 0).2)) (sq_pos_of_pos hr)

end LeanNewton
end
