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
public import LeanPool.LatticeDiracDerivation.Gauge.FaceMaxwell
public import LeanPool.LatticeDiracDerivation.Gauge.AxialLimit

/-! # Second moments and axial specialization of the C19 stencil -/

@[expose] public section
namespace LeanGauge.Face
open LeanDirac
noncomputable section
variable {S : Type}

open Filter Topology

private theorem expand19 (f : ℝ → ℤ → ℤ → ℤ → ℝ) :
    (∑ n : C19Neighbor, f (c19Weight n) (c19Coord 0 n) (c19Coord 1 n) (c19Coord 2 n)) =
      f 2 1 0 0 + (
      f 2 (-1) 0 0 + (
      f 2 0 1 0 + (
      f 2 0 (-1) 0 + (
      f 2 0 0 1 + (
      f 2 0 0 (-1) + (
      f 1 (-1) (-1) 0 + (
      f 1 (-1) 1 0 + (
      f 1 1 (-1) 0 + (
      f 1 1 1 0 + (
      f 1 (-1) 0 (-1) + (
      f 1 (-1) 0 1 + (
      f 1 1 0 (-1) + (
      f 1 1 0 1 + (
      f 1 0 (-1) (-1) + (
      f 1 0 (-1) 1 + (
      f 1 0 1 (-1) + (
      f 1 0 1 1))))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- The C19 gradient energy of a linear scalar profile has no mixed terms. -/
theorem gradient_weight (a b c : ℝ) :
    (∑ n : C19Neighbor, c19Weight n / 2 *
      (a * c19Coord 0 n + b * c19Coord 1 n + c * c19Coord 2 n)^2) =
        6 * (a^2 + b^2 + c^2) := by
  rw [expand19 (fun w i j k => w / 2 * (a * i + b * j + c * k)^2)]
  norm_num
  ring

/-- For smooth scalar samples, the full spatial spring converges to 6 times the
squared spatial gradient per real component, including longitudinal components. -/
theorem spatial_limit (f : C19Neighbor → ℝ → ℝ) (a b c : ℝ)
    (hf : ∀ n, HasDerivAt (f n)
      (a * c19Coord 0 n + b * c19Coord 1 n + c * c19Coord 2 n) 0) :
    Tendsto (fun t => ∑ n : C19Neighbor, c19Weight n / 2 *
      ((f n t - f n 0) / t)^2) (𝓝[≠] 0) (𝓝 (6 * (a^2 + b^2 + c^2))) := by
  rw [← gradient_weight]
  apply tendsto_finsetSum
  intro n _
  apply Tendsto.const_mul
  apply Tendsto.pow
  simpa [div_eq_mul_inv, mul_comm] using (hf n).tendsto_slope_zero

/-- For each fixed Fourier mode its centered second differences have factors dᵢ.
C19 differs from 12 times the face Laplacian only by pair products. -/
theorem mode_symbol (a b c : ℝ) :
    let factor (x : ℝ) (m : ℤ) := if m = 0 then (1:ℝ) else x
    let D := fun x : ℝ => 2 * (x - 1)
    2 * (∑ n : C19Neighbor, c19Weight n *
      (factor a (c19Coord 0 n) * factor b (c19Coord 1 n) * factor c (c19Coord 2 n) - 1)) -
      12 * (D a + D b + D c) = 2 * (D a * D b + D a * D c + D b * D c) := by
  intro factor D
  rw [expand19 (fun w i j k => w * (factor a i * factor b j * factor c k - 1))]
  norm_num [factor,D]
  ring

/-- Vanishing rescaled stencil correction when each second difference is O(t²)
with a convergent coefficient. -/
theorem correction_limit (a b c : ℝ → ℝ) (x y z : ℝ)
    (ha : Tendsto a (𝓝[≠] 0) (𝓝 x)) (hb : Tendsto b (𝓝[≠] 0) (𝓝 y))
    (hc : Tendsto c (𝓝[≠] 0) (𝓝 z)) :
    Tendsto (fun t => 2 * t^2 * (a t * b t + a t * c t + b t * c t)) (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (((ht.pow 2).const_mul 2).mul (((ha.mul hb).add (ha.mul hc)).add (hb.mul hc)))

variable [AddCommGroup S]

/-- Pointwise axial data make the stencil correction vanish at every spacing. -/
theorem axial_match (e : Steps S) (G : C19Lattice S) (f : S → ℝ) (x : S) (Z : ℤ → ℝ)
    (hc : f x = Z 0)
    (hg : ∀ n, f (G.neighbor x n) = Z (c19Coord 2 n))
    (hp : ∀ i, f (x + e i) = Z (if i = 2 then 1 else 0))
    (hm : ∀ i, f (x - e i) = Z (if i = 2 then -1 else 0)) :
    lap19 G f x = 12 * lap e f x := by
  have w := Axial.weights (fun i => Z i - Z 0) (by simp)
  simp only [lap19, hg, hc, w]
  simp [lap, minus, plus, Fin.sum_univ_succ, hp, hm, hc]
  ring

end
end LeanGauge.Face
