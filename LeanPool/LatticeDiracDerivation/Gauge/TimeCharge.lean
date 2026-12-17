/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanGaugeDerivation at commit
2ce82fd4a2d33f4f4d908b6f029d44d41c8ab724.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Gauge.MatterParity

/-! # Time-link Noether charge from the kinetic action -/

@[expose] public section
namespace LeanGauge.Matter
open LeanDirac
noncomputable section
variable {S E : Type}

/-- Rotate the two endpoints independently to first order. The unchanged chi
kinetic term makes no contribution to the derivative. -/
theorem kinetic_phase (p s : State S) (x : S) (a b : S → ℝ) (h : ℝ) :
    AnalyticHasDerivAt (fun t =>
      density (difference ((stateLine p ⟨rotation p a,0⟩ t).psi x)
        ((stateLine s ⟨rotation s b,0⟩ t).psi x)) / (2 * h))
      ((b x - a x) * charge h p s x) 0 := by
  let d := difference (p.psi x) (s.psi x)
  let v := difference (rotation p a x) (rotation s b x)
  have eq (t : ℝ) : difference ((stateLine p ⟨rotation p a,0⟩ t).psi x)
      ((stateLine s ⟨rotation s b,0⟩ t).psi x) = c3QuadraticLine d v c3Zero t := by
    funext i
    simp [stateLine, c3Line, c3QuadraticLine, c3Add, c3ScaleReal, d, v, difference, c3Zero]
    ring
  have proj : c3RealPair d v = (b x - a x) * ∑ i, cross (p.psi x i) (s.psi x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [d, v, difference, rotation, cross, Complex.mul_re, Complex.mul_im]
    ring
  simp only [eq]
  have der := (density_quadratic_line_hasDerivAt d v c3Zero).div_const (2 * h)
  rw [proj] at der
  convert der using 1
  unfold charge
  ring

/-- The effective density is unchanged under the same conjugation that flips matter charge. -/
theorem face_charge_even [AddCommGroup S] (e : Face.Steps S) (p s : State S) (h : ℝ) (x : S) :
    Face.charge e h (mirror p) (mirror s) x = Face.charge e h p s x := by
  simp [Face.charge, Face.divergence, Face.minus, Face.electric, Face.A, mirror]

end
end LeanGauge.Matter
