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
public import LeanPool.LatticeDiracDerivation.Gauge.AxialAction

/-! # Axial differences for one scalar component -/

@[expose] public section
namespace LeanGauge
open LeanDirac
noncomputable section

namespace Axial

open Filter Topology

/-- One-component kinetic energy minus the directed C19 spring energy, divided by
the squared mesh. The time and axial profiles are independent scalar inputs.
The limit in `native_density_limit` assumes both are differentiable at zero and
uses a fixed nonzero time scale. No common vacuum solution is assumed. -/
def densityAt (T Z : ℝ → ℝ) (δ : ℝ) :=
  ((T δ - T 0)^2 / 2 - ∑ n : C19Neighbor,
    c19Weight n / 2 * (Z (δ * (c19Coord 2 n : ℝ)) - Z 0)^2) / δ^2

theorem density_exact (T Z : ℝ → ℝ) (δ : ℝ) :
    densityAt T Z δ = ((T δ - T 0) / δ)^2 / 2 -
      3 * (((Z δ - Z 0) / δ)^2 + ((Z (-δ) - Z 0) / δ)^2) := by
  unfold densityAt
  have w := weights (fun i => (Z (δ * (i : ℝ)) - Z 0)^2 / 2) (by simp)
  simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg] at w
  simp only [div_mul_eq_mul_div, ← mul_div_assoc] at w ⊢
  rw [w]
  ring

/-- Difference-quotient limit for two scalar profiles differentiable at zero. -/
theorem density_limit (T Z : ℝ → ℝ) (dt dz : ℝ)
    (ht : HasDerivAt T dt 0) (hz : HasDerivAt Z dz 0) :
    Tendsto (densityAt T Z) (𝓝[≠] 0) (𝓝 ((dt^2 - 12 * dz^2) / 2)) := by
  have slope (f : ℝ → ℝ) (d : ℝ) (hf : HasDerivAt f d 0) :
      Tendsto (fun t => (f t - f 0) / t) (𝓝[≠] 0) (𝓝 d) := by
    simpa [div_eq_mul_inv, mul_comm] using hf.tendsto_slope_zero
  have hm : HasDerivAt (fun t => Z (-t)) (-dz) 0 := by
    have hz' : HasDerivAt Z dz (- (0 : ℝ)) := by simpa
    have g : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
    simpa [Function.comp_def] using hz'.comp (0 : ℝ) g
  have l := ((slope T dt ht).pow 2).div_const 2
  have g := ((slope Z dz hz).pow 2).add ((slope _ _ hm).pow 2)
  rw [show densityAt T Z = _ from funext (density_exact T Z),
      show (dt^2 - 12 * dz^2) / 2 = dt^2 / 2 - 3 * (dz^2 + (-dz)^2) by ring]
  simpa only [neg_zero] using l.sub (g.const_mul 3)

/-- At time step h the forward velocity is sampled at hδ and divided by hδ. -/
theorem native_density_limit (T Z : ℝ → ℝ) (dt dz h : ℝ) (hh : h ≠ 0)
    (ht : HasDerivAt T dt 0) (hz : HasDerivAt Z dz 0) :
    Tendsto (densityAt (fun t => T (h * t) / h) Z) (𝓝[≠] 0) (𝓝 ((dt^2 - 12 * dz^2) / 2)) := by
  apply density_limit _ _ _ _ _ hz
  have e : HasDerivAt (fun t => T (h * t)) (dt * h) 0 := by
    have ht' : HasDerivAt T dt (h * 0) := by simpa
    simpa [Function.comp_def] using ht'.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul h)
  simpa [hh] using e.div_const h

/-- Scalar Faraday relation with the positive axial difference.
For the second transverse component the magnetic readout has opposite sign. -/
theorem faraday (x xp next nextp h : ℝ) (hh : h ≠ 0) :
    (nextp - next) - (xp - x) = -h * (-(nextp - xp) / h - (-(next - x) / h)) := by
  field_simp
  ring

/-- In an axial transverse preparation both longitudinal components vanish. -/
theorem gauss (f g : ℤ → ℝ) (z : ℤ) :
    let v := fun x : Fin 3 → ℤ => ![f (x 2), g (x 2), (0 : ℝ)]
    ∀ d : ℤ, ∑ j : Fin 3, (v (fun i => z + if i = j then d else 0) j -
      v (fun _ => z) j) = 0 := by
  intro v d
  simp [v, Fin.sum_univ_succ]

/-- Directed - edge energy as a function of the readouts in lattice units.
For either component the two adjacent magnetic squares are averaged. -/
theorem field_density (prev x xm xp h : ℝ) :
    ((x - prev) / h)^2 / 2 - (6 * ((xp - x)^2 + (x - xm)^2)) / 2 =
      ((-(x - prev) / h)^2 - 12 * (((xp - x)^2 + (x - xm)^2) / 2)) / 2 := by
  ring

end Axial
end
end LeanGauge
