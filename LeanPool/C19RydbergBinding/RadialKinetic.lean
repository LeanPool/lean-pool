/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.RadialCoreConsistency
public import LeanPool.C19FieldSectors.Stage2.Stencil

/-! # Radial C19 kinetic and bond product estimates -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein LeanEinstein.V37WeakSourceBalance
open scoped BigOperators
noncomputable section

private def bondOffset (d : C19Neighbor) : CubicSite := fun j => c19Coord j d

/-- Squared Euclidean length of a native C19 bond. -/
def bondSq (d : C19Neighbor) : ℝ := ∑ j : Fin 3, (c19Coord j d : ℝ) ^ 2

/-- Euclidean pairing of the site vector with one native bond offset. -/
def radialDot (i : CubicSite) (d : C19Neighbor) : ℝ :=
  ∑ j : Fin 3, (i j : ℝ) * (c19Coord j d : ℝ)

/-- Change in lattice radius along one native bond. -/
def radialIncrement (i : CubicSite) (d : C19Neighbor) : ℝ :=
  latticeRadius (infiniteGeometry.neighbor i d) - latticeRadius i

/-- Linear projection of the bond offset onto the local radial direction. -/
def projectedIncrement (i : CubicSite) (d : C19Neighbor) : ℝ :=
  radialDot i d / latticeRadius i

private theorem radius_squared (i : CubicSite) : latticeRadius i ^ 2 = ∑ j : Fin 3,
  (i j : ℝ) ^ 2 := by
  rw [latticeRadius, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem offset_radius_squared (d : C19Neighbor) : latticeRadius (bondOffset d) ^ 2 =
  bondSq d := by
  rw [radius_squared]
  rfl

private theorem bond_sq_le (d : C19Neighbor) : bondSq d ≤ 4 := by
  have each (j : Fin 3) : (c19Coord j d : ℝ) ^ 2 ≤ 1 := by
    fin_cases j <;> fin_cases d <;> norm_num [c19Coord, LeanDirac.c19Coord]
  calc
    _ ≤ ∑ _ : Fin 3, (1 : ℝ) := Finset.sum_le_sum (fun j _ => each j)
    _ ≤ _ := by norm_num

theorem radial_increment_abs_le_two (i : CubicSite) (d : C19Neighbor) :
    |radialIncrement i d| ≤ 2 := by
  have add : infiniteGeometry.neighbor i d = i + bondOffset d := rfl
  rw [radialIncrement, add]
  have h := offset_radius_squared d
  have radius : latticeRadius (bondOffset d) ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    nlinarith only [h, bond_sq_le d]
  exact (probe_bond_radius_variation i (bondOffset d)).trans radius

private theorem neighbor_radius_squared (i : CubicSite) (d : C19Neighbor) :
    latticeRadius (infiniteGeometry.neighbor i d) ^ 2 =
      latticeRadius i ^ 2 + 2 * radialDot i d + bondSq d := by
  rw [radius_squared, radius_squared i]
  unfold radialDot bondSq
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change ((i j + c19Coord j d : ℤ) : ℝ) ^ 2 = _
  push_cast
  ring

private theorem radial_increment_identity (i : CubicSite) (d : C19Neighbor)
    (h : 0 < latticeRadius i) :
    2 * latticeRadius i * (radialIncrement i d - projectedIncrement i d) =
      bondSq d - (radialIncrement i d) ^ 2 := by
  have dot : latticeRadius i * projectedIncrement i d = radialDot i d := by
    unfold projectedIncrement
    field_simp [h.ne']
  unfold radialIncrement
  linear_combination neighbor_radius_squared i d - 2 * dot

/-- A bond's radial increment has a geometric second-order expansion.
The bound is uniform in lattice direction and stays outside the cusp. -/
theorem radial_increment_errors (i : CubicSite) (d : C19Neighbor) (far : 4 ≤ latticeRadius i) :
    |radialIncrement i d - projectedIncrement i d-
        (bondSq d - (projectedIncrement i d) ^ 2) / (2 * latticeRadius i)| ≤ 10 / (latticeRadius
          i) ^ 2 ∧
      |(radialIncrement i d) ^ 2 - (projectedIncrement i d) ^ 2| ≤ 20 / latticeRadius i := by
  let R := latticeRadius i
  let t := radialIncrement i d
  let q := projectedIncrement i d
  let B := bondSq d
  have hR : 0 < R := by dsimp [R]; linarith
  have R4 : 4 ≤ R := far
  have tBound : |t| ≤ 2 := radial_increment_abs_le_two i d
  have B0 : 0 ≤ B := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have B4 : B ≤ 4 := bond_sq_le d
  have tSq : t ^ 2 ≤ 4 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) tBound 2
    rw [sq_abs] at hs
    norm_num at hs
    exact hs
  have law : 2 * R * (t - q) = B - t ^ 2 := radial_increment_identity i d hR
  have diff : t - q = (B - t ^ 2) / (2 * R) := by
    apply (eq_div_iff (by positivity)).2
    linarith only [law]
  have diffBound : |t - q| ≤ 4 / R := by
    rw [diff, abs_div, abs_of_pos (show 0 < 2 * R by positivity)]
    refine (div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
    rw [abs_of_nonneg B0, abs_of_nonneg (sq_nonneg t)]
    rw [div_le_div_iff₀ (by positivity) hR]
    nlinarith only [B4, tSq, mul_nonneg hR.le (sub_nonneg.mpr B4),
      mul_nonneg hR.le (sub_nonneg.mpr tSq)]
  have qBound : |q| ≤ 3 := by
    have h := (abs_sub t (t - q)).trans (add_le_add tBound diffBound)
    rw [sub_sub_cancel] at h
    have one : 4 / R ≤ 1 := (div_le_one hR).2 R4
    linarith only [h, one]
  have sumBound : |t + q| ≤ 5 := (abs_add_le _ _).trans (by linarith only [tBound, qBound])
  have square : |t ^ 2 - q ^ 2| ≤ 20 / R := by
    rw [show t ^ 2 - q ^ 2 = (t - q) * (t + q) by ring, abs_mul]
    have h := mul_le_mul diffBound sumBound (abs_nonneg _) (by positivity)
    exact h.trans_eq (by ring)
  refine ⟨?_, square⟩
  change |t - q - (B - q ^ 2) / (2 * R)| ≤ 10 / R ^ 2
  rw [diff, ← sub_div, show B - t ^ 2 - (B - q ^ 2) = -(t ^ 2 - q ^ 2) by ring,
    abs_div, abs_neg, abs_of_pos (show 0 < 2 * R by positivity)]
  refine (div_le_div_of_nonneg_right square (by positivity)).trans_eq ?_
  field_simp [hR.ne']
  ring

private theorem bond_first_moment (j : Fin 3) : ∑ d : C19Neighbor,
    c19Weight d * (c19Coord j d : ℝ) = 0 := by
  let h := congrArg (fun z : ℤ => (z : ℝ)) (LeanEinstein.Stage2.Stencil.c19_first_moment_zero j)
  simpa only [LeanEinstein.Stage2.Stencil.c19FirstMoment, Int.cast_sum, Int.cast_mul, Int.cast_zero,
    ← LeanEinstein.Stage2.Stencil.c19_weight_is_integer_weight] using h

private theorem bond_cross_moment (j l : Fin 3) : ∑ d : C19Neighbor,
    c19Weight d * ((c19Coord j d : ℝ) * (c19Coord l d : ℝ)) = if j = l then 12 else 0 := by
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (LeanEinstein.Stage2.Stencil.c19_second_moment_isotropic j l)
  simp only [LeanEinstein.Stage2.Stencil.c19SecondMoment, Int.cast_sum, Int.cast_mul, mul_assoc,
    ← LeanEinstein.Stage2.Stencil.c19_weight_is_integer_weight] at h
  by_cases hl : j = l <;> simpa [hl] using h

private theorem radial_dot_first_moment (i : CubicSite) :
    ∑ d : C19Neighbor, c19Weight d * radialDot i d = 0 := by
  calc
    _ = ∑ d : C19Neighbor, ∑ j : Fin 3,
          (i j : ℝ) * (c19Weight d * (c19Coord j d : ℝ)) := by
      unfold radialDot
      simp only [Finset.mul_sum, mul_left_comm]
    _ = ∑ j : Fin 3, (i j : ℝ)*∑ d : C19Neighbor, c19Weight d * (c19Coord j d : ℝ) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [bond_first_moment]

private theorem radial_dot_second_moment (i : CubicSite) :
    ∑ d : C19Neighbor, c19Weight d * (radialDot i d) ^ 2 = 12 * latticeRadius i ^ 2 := by
  calc
    _ = ∑ d : C19Neighbor, ∑ j : Fin 3, ∑ l : Fin 3,
          ((i j : ℝ) * (i l : ℝ)) * (c19Weight d * ((c19Coord j d : ℝ) * (c19Coord l d : ℝ))) := by
      unfold radialDot
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = ∑ j : Fin 3, ∑ l : Fin 3, ((i j : ℝ) * (i l : ℝ))*
        ∑ d : C19Neighbor, c19Weight d * ((c19Coord j d : ℝ) * (c19Coord l d : ℝ)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [radius_squared, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [bond_cross_moment, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring

theorem projected_radial_moments (i : CubicSite) (hi : 0 < latticeRadius i) :
    (∑ d : C19Neighbor, c19Weight d * projectedIncrement i d) = 0 ∧
      (∑ d : C19Neighbor, c19Weight d * (projectedIncrement i d) ^ 2) = 12 := by
  unfold projectedIncrement
  constructor
  · simp only [← mul_div_assoc, ← Finset.sum_div, radial_dot_first_moment, zero_div]
  · simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, radial_dot_second_moment]
    field_simp [hi.ne']

private theorem total_weight : ∑ d : C19Neighbor, c19Weight d = 24 := by
  norm_num [Fin.sum_univ_succ, c19Weight, LeanDirac.c19Weight]

private theorem total_bond_sq : ∑ d : C19Neighbor, c19Weight d * bondSq d = 36 := by
  unfold bondSq
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  norm_num [matter_axis_second_moment]

theorem weighted_error_sum (f : C19Neighbor → ℝ) (B : ℝ)
    (hB : ∀ d, |f d| ≤ B) : |∑ d, c19Weight d * f d| ≤ 24 * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  have nonnegative (d : C19Neighbor) : 0 ≤ c19Weight d :=
    (LeanDirac.c19_weight_positive d).le
  simp only [abs_of_nonneg (nonnegative _)]
  exact (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hB d) (nonnegative d)).trans_eq
    (by rw [← Finset.sum_mul, total_weight])

/-- Summing the bond geometry gives the first and second radial
moments that control the bare C19 kinetic term. -/
theorem radial_stencil_moment_errors (i : CubicSite) (far : 4 ≤ latticeRadius i) :
    |(∑ d : C19Neighbor, c19Weight d * radialIncrement i d) - 12 / latticeRadius i| ≤
        240 / (latticeRadius i) ^ 2 ∧
      |(∑ d : C19Neighbor, c19Weight d * (radialIncrement i d) ^ 2) - 12| ≤ 480 / latticeRadius i
        := by
  let R := latticeRadius i
  have hR : 0 < R := by dsimp [R]; linarith
  obtain ⟨h₁, h₂⟩ := projected_radial_moments i hR
  have first := weighted_error_sum (fun d => radialIncrement i d - projectedIncrement i d-
    (bondSq d - (projectedIncrement i d) ^ 2) / (2 * R)) (10 / R ^ 2)
      (fun d => (radial_increment_errors i d far).1)
  have second := weighted_error_sum
    (fun d => (radialIncrement i d) ^ 2 - (projectedIncrement i d) ^ 2) (20 / R)
      (fun d => (radial_increment_errors i d far).2)
  simp only [mul_sub, Finset.sum_sub_distrib, h₁, h₂, sub_zero, ←mul_div_assoc,
    ← Finset.sum_div, total_bond_sq] at first second
  have radiusEq : (36 - 12) / (2 * R) = 12 / R := by ring
  rw [radiusEq] at first
  constructor
  · exact first.trans_eq (by ring)
  · exact second.trans_eq (by ring)

/-- Difference between the variable-χ and bare radial kinetic rows. -/
def radialKineticDifference (f : CubicSite → ℝ) (i : CubicSite) : ℝ :=
  ∑ d : C19Neighbor, c19Weight d * (f i - f (infiniteGeometry.neighbor i d))

/-- A bondwise Taylor bound transfers to the entire kinetic row.
The curvature terms are forced by the two exact C19 moments. -/
theorem radial_kinetic_taylor_bound (f : CubicSite → ℝ) (i : CubicSite)
    (far : 4 ≤ latticeRadius i) (slope curvature remainder : ℝ)
    (h : ∀ d : C19Neighbor, |f (infiniteGeometry.neighbor i d) - f i-
      slope * radialIncrement i d - (curvature / 2) * (radialIncrement i d) ^ 2| ≤ remainder) :
    |2 * radialKineticDifference f i + 24 * slope / latticeRadius i + 12 * curvature| ≤
      480*|slope| / (latticeRadius i) ^ 2 + 480*|curvature| / latticeRadius i + 48 * remainder := by
  let R := latticeRadius i
  let first := (∑ d, c19Weight d * radialIncrement i d) - 12 / R
  let second := (∑ d, c19Weight d * (radialIncrement i d) ^ 2) - 12
  let error (d : C19Neighbor) := f (infiniteGeometry.neighbor i d) - f i-
    slope * radialIncrement i d - (curvature / 2) * (radialIncrement i d) ^ 2
  let tail := ∑ d, c19Weight d * error d
  have hR : 0 < R := by dsimp [R]; linarith
  have bounds : |first| ≤ 240 / R ^ 2 ∧ |second| ≤ 480 / R := radial_stencil_moment_errors i far
  have tailBound : |tail| ≤ 24 * remainder := weighted_error_sum error remainder h
  have tailEq : tail = -radialKineticDifference f i -
      slope * (∑ d, c19Weight d * radialIncrement i d)-
      (curvature / 2) * (∑ d, c19Weight d * (radialIncrement i d) ^ 2) := by
    dsimp [tail, error, radialKineticDifference]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have equality : 2 * radialKineticDifference f i + 24 * slope / R + 12 * curvature =
      (-2 * slope * first) + (-curvature * second) + (-2 * tail) := by
    rw [tailEq]
    dsimp [first, second]
    ring
  rw [equality]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have l := add_le_add (mul_le_mul_of_nonneg_left bounds.1 (by positivity : 0 ≤ 2*|slope|))
    (mul_le_mul_of_nonneg_left bounds.2 (abs_nonneg curvature))
  have m := add_le_add l (mul_le_mul_of_nonneg_left tailBound (by norm_num : (0 : ℝ) ≤ 2))
  exact m.trans_eq (by ring)

theorem native_dent_stencil_is_core (s : ℝ) (i : CubicSite) :
    radialKineticDifference (dentRadius s) i = -6 * s * (if i = 0 then 1 else 0) := by
  have raw : radialKineticDifference c19SliceKernel i = 6 * radialLaplacian infiniteGeometry
    c19SliceKernel i := by
    unfold radialKineticDifference radialLaplacian normalizedWeight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have linear : radialKineticDifference (dentRadius s) i =
      -s * radialKineticDifference c19SliceKernel i := by
    unfold radialKineticDifference dentRadius
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [linear, raw, c19_slice_kernel_fundamental]
  ring

/-- The variable χ kinetic row differs from the bare C19 stencil
by a coefficient correction, a core term, and a bond commutator. -/
theorem native_radial_kinetic_split (s : ℝ) (f : CubicSite → ℝ) (i : CubicSite) :
    (2 / 361) * dentRadius s i * radialKineticDifference (fun j => dentRadius s j * f j) i-
      2 * radialKineticDifference f i =
      (2 / 361) * (dentRadius s i ^ 2 - 361) * radialKineticDifference f i +
      (2 / 361) * dentRadius s i * f i * (-6 * s * (if i = 0 then 1 else 0)) -
      (2 / 361) * dentRadius s i * (∑ d : C19Neighbor, c19Weight d*
        (dentRadius s i - dentRadius s (infiniteGeometry.neighbor i d))*
        (f i - f (infiniteGeometry.neighbor i d))) := by
  have product :
      radialKineticDifference (fun j => dentRadius s j * f j) i =
        dentRadius s i * radialKineticDifference f i +
          f i * radialKineticDifference (dentRadius s) i -
          ∑ d : C19Neighbor, c19Weight d*
            (dentRadius s i - dentRadius s (infiniteGeometry.neighbor i d))*
            (f i - f (infiniteGeometry.neighbor i d)) := by
    unfold radialKineticDifference
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [product, native_dent_stencil_is_core]
  ring

end
end Rydberg.Quiet
