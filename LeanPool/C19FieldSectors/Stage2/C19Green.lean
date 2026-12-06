/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.C19FieldSectors.Stage1
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # C19Green -/

@[expose] public section

/- From LeanDirac.V2.C19Fourier -/
namespace Stage1Native.V2
noncomputable section
open BigOperators Complex
abbrev LatticeMomentum := Fin 3 → ℝ
def c19PhaseAngle (momentum : LatticeMomentum)
    (direction : C19Neighbor) : ℝ :=
  ∑ axis, momentum axis * (c19Coord axis direction : ℝ)
def c19Character (momentum : LatticeMomentum)
    (direction : C19Neighbor) : ℂ :=
  Complex.exp (I * (c19PhaseAngle momentum direction : ℂ))
def c19TransportSymbol (momentum : LatticeMomentum) : ℝ :=
  ∑ direction,
    c19Weight direction *
      Complex.normSq (1 - c19Character momentum direction)
theorem normSq_one_sub_exp_I (angle : ℝ) :
    Complex.normSq
        (1 - Complex.exp (Complex.I * (angle : ℂ))) =
      2 * (1 - Real.cos angle) := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  rw [Complex.normSq_apply]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq angle]
private def c19ClosedPhase
    (momentum : LatticeMomentum) (direction : C19Neighbor) : ℝ :=
  match direction.val with
  | 0 => momentum 0
  | 1 => -momentum 0
  | 2 => momentum 1
  | 3 => -momentum 1
  | 4 => momentum 2
  | 5 => -momentum 2
  | 6 => -momentum 0 + -momentum 1
  | 7 => -momentum 0 + momentum 1
  | 8 => momentum 0 + -momentum 1
  | 9 => momentum 0 + momentum 1
  | 10 => -momentum 0 + -momentum 2
  | 11 => -momentum 0 + momentum 2
  | 12 => momentum 0 + -momentum 2
  | 13 => momentum 0 + momentum 2
  | 14 => -momentum 1 + -momentum 2
  | 15 => -momentum 1 + momentum 2
  | 16 => momentum 1 + -momentum 2
  | _ => momentum 1 + momentum 2
private theorem c19_phase_angle_closed
    (momentum : LatticeMomentum) (direction : C19Neighbor) :
    c19PhaseAngle momentum direction = c19ClosedPhase momentum direction := by
  fin_cases direction <;>
    simp [c19PhaseAngle, c19ClosedPhase, c19Coord, Fin.sum_univ_succ]
def c19QuadraticSymbol (momentum : LatticeMomentum) : ℝ :=
  12 * (momentum 0 ^ 2 + momentum 1 ^ 2 + momentum 2 ^ 2)
theorem c19_quadratic_symbol_is_phase_square_sum
    (momentum : LatticeMomentum) :
    c19QuadraticSymbol momentum =
      ∑ direction,
        c19Weight direction * c19PhaseAngle momentum direction ^ 2 := by
  unfold c19QuadraticSymbol c19PhaseAngle
  simp only [Fin.sum_univ_succ]
  simp [c19Weight, c19Coord]
  ring
def c19SpatialRemainder (momentum : LatticeMomentum) : ℝ :=
  c19TransportSymbol momentum - c19QuadraticSymbol momentum
theorem c19_spatial_remainder_is_bond_error_sum
    (momentum : LatticeMomentum) :
    c19SpatialRemainder momentum =
      ∑ direction, c19Weight direction *
        (2 * (1 - Real.cos (c19PhaseAngle momentum direction)) -
          c19PhaseAngle momentum direction ^ 2) := by
  rw [c19SpatialRemainder, c19_quadratic_symbol_is_phase_square_sum]
  unfold c19TransportSymbol
  simp_rw [c19Character, normSq_one_sub_exp_I]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro direction _
  ring
private theorem abs_le_two_mul_of_abs_le
    (value radius : ℝ) (hradius : 0 ≤ radius)
    (hvalue : |value| ≤ radius) :
    |value| ≤ 2 * radius := by
  linarith
private theorem abs_add_le_two_mul
    (first second radius : ℝ)
    (hfirst : |first| ≤ radius) (hsecond : |second| ≤ radius) :
    |first + second| ≤ 2 * radius := by
  calc
    |first + second| ≤ |first| + |second| := abs_add_le first second
    _ ≤ radius + radius := add_le_add hfirst hsecond
    _ = 2 * radius := by ring
theorem c19_phase_angle_abs_le_two_mul
    (momentum : LatticeMomentum) (radius : ℝ) (hradius : 0 ≤ radius)
    (hmomentum : ∀ axis, |momentum axis| ≤ radius)
    (direction : C19Neighbor) :
    |c19PhaseAngle momentum direction| ≤ 2 * radius := by
  have h0 := hmomentum (0 : Fin 3)
  have h1 := hmomentum (1 : Fin 3)
  have h2 := hmomentum (2 : Fin 3)
  have hn0 : |-momentum 0| ≤ radius := by simpa using h0
  have hn1 : |-momentum 1| ≤ radius := by simpa using h1
  have hn2 : |-momentum 2| ≤ radius := by simpa using h2
  rw [c19_phase_angle_closed]
  fin_cases direction
  · exact abs_le_two_mul_of_abs_le _ _ hradius h0
  · exact abs_le_two_mul_of_abs_le _ _ hradius hn0
  · exact abs_le_two_mul_of_abs_le _ _ hradius h1
  · exact abs_le_two_mul_of_abs_le _ _ hradius hn1
  · exact abs_le_two_mul_of_abs_le _ _ hradius h2
  · exact abs_le_two_mul_of_abs_le _ _ hradius hn2
  · exact abs_add_le_two_mul _ _ _ hn0 hn1
  · exact abs_add_le_two_mul _ _ _ hn0 h1
  · exact abs_add_le_two_mul _ _ _ h0 hn1
  · exact abs_add_le_two_mul _ _ _ h0 h1
  · exact abs_add_le_two_mul _ _ _ hn0 hn2
  · exact abs_add_le_two_mul _ _ _ hn0 h2
  · exact abs_add_le_two_mul _ _ _ h0 hn2
  · exact abs_add_le_two_mul _ _ _ h0 h2
  · exact abs_add_le_two_mul _ _ _ hn1 hn2
  · exact abs_add_le_two_mul _ _ _ hn1 h2
  · exact abs_add_le_two_mul _ _ _ h1 hn2
  · exact abs_add_le_two_mul _ _ _ h1 h2
theorem cosine_phase_error_bound
    (angle radius : ℝ) (_hradius : 0 ≤ radius)
    (hangle : |angle| ≤ 2 * radius) (hsmall : 2 * radius ≤ 1) :
    |2 * (1 - Real.cos angle) - angle^2| ≤ (5/3 : ℝ) * radius^4 := by
  have hunit : |angle| ≤ 1 := hangle.trans hsmall
  have hcos := Real.cos_bound hunit
  have hpow : |angle|^4 ≤ (2 * radius)^4 :=
    pow_le_pow_left₀ (abs_nonneg angle) hangle 4
  calc
    |2 * (1 - Real.cos angle) - angle^2| =
        2 * |Real.cos angle - (1 - angle^2 / 2)| := by
          rw [show 2 * (1 - Real.cos angle) - angle^2 =
            -2 * (Real.cos angle - (1 - angle^2 / 2)) by ring]
          simp
    _ ≤ 2 * (|angle|^4 * (5/96 : ℝ)) := by nlinarith
    _ ≤ 2 * ((2 * radius)^4 * (5/96 : ℝ)) := by nlinarith
    _ = (5/3 : ℝ) * radius^4 := by ring
theorem c19_spatial_remainder_bound
    (momentum : LatticeMomentum) (radius : ℝ) (hradius : 0 ≤ radius)
    (hmomentum : ∀ axis, |momentum axis| ≤ radius)
    (hsmall : 2 * radius ≤ 1) :
    |c19SpatialRemainder momentum| ≤ 40 * radius^4 := by
  rw [c19_spatial_remainder_is_bond_error_sum]
  calc
    |∑ direction, c19Weight direction *
        (2 * (1 - Real.cos (c19PhaseAngle momentum direction)) -
          c19PhaseAngle momentum direction ^ 2)| ≤
      ∑ direction, |c19Weight direction *
        (2 * (1 - Real.cos (c19PhaseAngle momentum direction)) -
          c19PhaseAngle momentum direction ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ direction, c19Weight direction * ((5/3 : ℝ) * radius^4) := by
      apply Finset.sum_le_sum
      intro direction _
      rw [abs_mul, abs_of_pos (c19_weight_positive direction)]
      exact mul_le_mul_of_nonneg_left
        (cosine_phase_error_bound
          (c19PhaseAngle momentum direction) radius hradius
          (c19_phase_angle_abs_le_two_mul momentum radius hradius
            hmomentum direction) hsmall)
        (le_of_lt (c19_weight_positive direction))
    _ = 40 * radius^4 := by
      have hweights : ∑ direction, c19Weight direction = 24 := by
        norm_num [c19Weight, Fin.sum_univ_succ]
      rw [← Finset.sum_mul, hweights]
      ring
end
end Stage1Native.V2

/- From LeanDirac.SharedAction.Radial -/
namespace Stage1Native.SharedAction
noncomputable section
open BigOperators
/-- The mixed-density trial uses the native C19 weights normalized to unit sum. -/
def c19Average (g : C19Lattice Site) (q : Site → ℝ) (i : Site) : ℝ :=
  ∑ d, (normalizedWeight d / 4) * q (g.neighbor i d)
end
end Stage1Native.SharedAction

/- From LeanDirac.SharedAction.CompactRadial -/
namespace Stage1Native.SharedAction
noncomputable section
open BigOperators
def compactPositiveFace (axis : Fin 3) : C19Neighbor := ⟨2*axis.val, by omega⟩
end
end Stage1Native.SharedAction

/- From LeanEinstein.ChiSourceExpansion -/
namespace LeanEinstein
noncomputable section
open Stage1Native Stage1Native.SharedAction BigOperators Filter Topology
/-- The normalized C19 Laplacian is four times identity minus the averaging
    operator of the symmetric walk with face and edge probabilities 2/24 and 1/24. -/
theorem c19_radial_laplacian_of_average (g : C19Lattice Site) (q : Site → ℝ) (i : Site) :
    radialLaplacian g q i = 4*(q i-c19Average g q i) := by
  have hWeight : ∑ n : C19Neighbor, normalizedWeight n = 4 := by
    norm_num [Fin.sum_univ_succ, normalizedWeight, c19Weight]
  unfold c19Average radialLaplacian
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hWeight, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring
end
end LeanEinstein

/- From LeanEinstein.C19Green -/
namespace LeanEinstein
noncomputable section
open Stage1Native Stage1Native.SharedAction BigOperators Filter Topology
/-- The multiplier of the normalized radial operator. -/
def c19RadialSymbol (k : V2.LatticeMomentum) : ℝ :=
  ∑ n : C19Neighbor, normalizedWeight n * (1 - Real.cos (V2.c19PhaseAngle k n))
theorem c19_radial_symbol_from_native (k : V2.LatticeMomentum) :
    c19RadialSymbol k = V2.c19TransportSymbol k / 12 := by
  unfold c19RadialSymbol V2.c19TransportSymbol
  simp_rw [V2.c19Character, V2.normSq_one_sub_exp_I, Finset.sum_div]
  exact Finset.sum_congr rfl fun n _ => by unfold normalizedWeight; ring
/-- On the fundamental frequency cube there is only one zero.
    A single coordinate-face contribution certifies strict positivity. -/
theorem c19_radial_symbol_pos (k : V2.LatticeMomentum)
    (hk : k ≠ 0) (hDomain : ∀ a, |k a| ≤ Real.pi) :
    0 < c19RadialSymbol k := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hk
  let d := compactPositiveFace a
  have hCoord (b : Fin 3) : c19Coord b d = if b = a then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> decide
  have hFace : V2.c19PhaseAngle k d = k a := by
    unfold V2.c19PhaseAngle
    simp only [hCoord, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hCos := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0)
    (hDomain a) (abs_pos.mpr ha)
  rw [Real.cos_abs, Real.cos_zero] at hCos
  unfold c19RadialSymbol
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun n =>
    normalizedWeight n * (1-Real.cos (V2.c19PhaseAngle k n))) (fun n _ =>
      mul_nonneg (div_nonneg (c19_weight_positive n).le (by norm_num))
        (sub_nonneg.mpr (Real.cos_le_one _))) (Finset.mem_univ d))
  rw [hFace]
  exact mul_pos (div_pos (c19_weight_positive d) (by norm_num)) (sub_pos.mpr hCos)
theorem c19_radial_symbol_expansion (k : V2.LatticeMomentum) (η : ℝ)
    (hη : 0 ≤ η) (hk : ∀ a, |k a| ≤ η) (hsmall : 2*η ≤ 1) :
    |c19RadialSymbol k - ∑ a, (k a)^2| ≤ (10/3 : ℝ)*η^4 := by
  rw [c19_radial_symbol_from_native]
  have h := V2.c19_spatial_remainder_bound k η hη hk hsmall
  have he : c19RadialSymbol k - ∑ a, (k a)^2 = V2.c19SpatialRemainder k / 12 := by
    rw [c19_radial_symbol_from_native, V2.c19SpatialRemainder]
    simp only [V2.c19QuadraticSymbol, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change V2.c19TransportSymbol k / 12 - (k 0 ^ 2 + (k 1 ^ 2 + k 2 ^ 2)) =
      (V2.c19TransportSymbol k - 12 * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)) / 12
    ring
  rw [c19_radial_symbol_from_native] at he
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  linarith
theorem c19_radial_sub (u v : CubicSite → ℝ) (i : CubicSite) :
    radialLaplacian infiniteGeometry (fun j => u j-v j) i =
      radialLaplacian infiniteGeometry u i-radialLaplacian infiniteGeometry v i := by
  unfold radialLaplacian
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
end
end LeanEinstein
