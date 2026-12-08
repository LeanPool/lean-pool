/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.PortCoordinates
public import LeanPool.C179Clock.C179Fold.Model
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Native Lorentz Scalar. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The real three-coordinate vectors used for the Lorentz hyperboloid. -/
abbrev CoverVector := Fin 3 → ℝ
/-- The real three-by-three matrices acting on the Lorentz vectors. -/
abbrev CoverMatrix := Matrix (Fin 3) (Fin 3) ℝ

/-- The future unit vector of the actual half-plane coordinate. -/
def futurePort (z : ℍ) : CoverVector :=
  ![(z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im),
    z.re / z.im, (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)]

/-- The Lorentz pairing with positive time coordinate and negative spatial coordinates. -/
def lorentzPair (x y : CoverVector) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2

/-- Appendix E's scalar with J = diag(−1,1,1). -/
def coverScalar (u v : ℍ) (X : CoverMatrix) : ℝ :=
  lorentzPair (futurePort u) (X.mulVec (futurePort v))

theorem lorentzPair_literal (x y : CoverVector) :
    lorentzPair x y =
      -dotProduct x ((Matrix.diagonal ![-1, 1, 1]).mulVec y) := by
  simp only [Matrix.vec3_dotProduct, Matrix.mulVec_diagonal]
  change x 0 * y 0 - x 1 * y 1 - x 2 * y 2 =
    -(x 0 * ((-1) * y 0) + x 1 * (1 * y 1) + x 2 * (1 * y 2))
  ring

theorem actual_port_pair_cosh (u v : ℍ) :
    lorentzPair (futurePort u) (futurePort v) = Real.cosh (dist u v) := by
  rw [UpperHalfPlane.cosh_dist']
  simp [lorentzPair, futurePort]
  field_simp [u.im_ne_zero, v.im_ne_zero]
  ring

theorem futurePort_future_unit (u : ℍ) :
    0 < futurePort u 0 ∧ lorentzPair (futurePort u) (futurePort u) = 1 := by
  constructor
  · change 0 < (u.re ^ 2 + u.im ^ 2 + 1) / (2 * u.im)
    exact div_pos (by linarith [sq_nonneg u.re, sq_nonneg u.im])
      (mul_pos (by norm_num) u.im_pos)
  · simpa only [dist_self, Real.cosh_zero] using actual_port_pair_cosh u u

/-- Symmetric-matrix congruence in (time, first space, second space)
coordinates. The physical evaluation theorem uses |det g| = 1. -/
def normalizedLorentz (g : A62U5.Deck.RGL) : CoverMatrix :=
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  !![(a ^ 2 + c ^ 2 + b ^ 2 + d ^ 2) / 2, a * b + c * d,
       (a ^ 2 + c ^ 2 - b ^ 2 - d ^ 2) / 2;
     a * c + b * d, a * d + b * c, a * c - b * d;
     (a ^ 2 - c ^ 2 + b ^ 2 - d ^ 2) / 2, a * b - c * d,
       (a ^ 2 - c ^ 2 - b ^ 2 + d ^ 2) / 2]

theorem normalized_actual_scalar (g : A62U5.Deck.RGL) (hg : |g.det.val| = 1)
    (u v : ℍ) :
    coverScalar u v (normalizedLorentz g) = Real.cosh (dist u (g • v)) := by
  rw [A62U5.Verify.actual_port_ratio g hg]
  simp [coverScalar, lorentzPair, futurePort, normalizedLorentz,
    A62U5.Verify.topQ, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  field_simp [u.im_ne_zero, v.im_ne_zero]
  ring

/-- The matrix of the original PGL label, using a genuinely normalized
representative of that label, not a replacement arrival. -/
def actualDeckMatrix (p : PGL(2, ℝ)) : CoverMatrix :=
  normalizedLorentz (Classical.choose (A62U5.Deck.exists_normalized p))

theorem actual_deck_calibrated_scalar (p : PGL(2, ℝ)) (u v : ℍ) :
    coverScalar u v (actualDeckMatrix p) = Real.cosh (dist u (p • v)) := by
  let g := Classical.choose (A62U5.Deck.exists_normalized p)
  have hg : |g.det.val| = 1 ∧ ProjGenLinGroup.mk g = p :=
    Classical.choose_spec (A62U5.Deck.exists_normalized p)
  change coverScalar u v (normalizedLorentz g) = Real.cosh (dist u (p • v))
  rw [← hg.2, pglMk_smul]
  exact normalized_actual_scalar g hg.1 u v

/-- Scalar matching neither adds nor loses native calibrated arrivals. -/
theorem actual_scalar_eq_iff_dist (p q : PGL(2, ℝ)) (u v u' v' : ℍ) :
    coverScalar u v (actualDeckMatrix p) = coverScalar u' v' (actualDeckMatrix q) ↔
      dist u (p • v) = dist u' (q • v') := by
  rw [actual_deck_calibrated_scalar, actual_deck_calibrated_scalar]
  exact ⟨Real.cosh_strictMonoOn.injOn (Set.mem_Ici.mpr dist_nonneg)
    (Set.mem_Ici.mpr dist_nonneg), congrArg Real.cosh⟩

private def sampleZero : ℍ := ⟨⟨0, 1⟩, by norm_num⟩
private def samplePlus : ℍ := ⟨⟨1, 1⟩, by norm_num⟩
private def sampleMinus : ℍ := ⟨⟨-1, 1⟩, by norm_num⟩

private theorem three_samples {a b c : ℝ}
    (h : ∀ u : ℍ, futurePort u 0 * a + futurePort u 1 * b + futurePort u 2 * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₀ := h sampleZero
  have hp := h samplePlus
  have hm := h sampleMinus
  norm_num [futurePort, sampleZero, samplePlus, sampleMinus,
    UpperHalfPlane.re, UpperHalfPlane.im, Matrix.vecHead, Matrix.vecTail] at h₀ hp hm
  exact ⟨by linarith, by linarith, by linarith⟩

theorem original_scalar_zero_forces_matrix_zero (X : CoverMatrix)
    (h : ∀ u v : ℍ, coverScalar u v X = 0) : X = 0 := by
  have hR (v : ℍ) : X.mulVec (futurePort v) = 0 := by
    have hh := three_samples (a := X.mulVec (futurePort v) 0)
      (b := -(X.mulVec (futurePort v) 1)) (c := -(X.mulVec (futurePort v) 2))
      (fun u => by simpa only [coverScalar, lorentzPair, sub_eq_add_neg, mul_neg] using h u v)
    funext i
    fin_cases i
    · exact hh.1
    · exact neg_eq_zero.mp hh.2.1
    · exact neg_eq_zero.mp hh.2.2
  apply Matrix.ext
  intro i j
  have hrow := three_samples (a := X i 0) (b := X i 1) (c := X i 2)
    (fun v => by
      simpa only [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, Pi.zero_apply, mul_comm]
        using congrFun (hR v) i)
  fin_cases j
  · exact hrow.1
  · exact hrow.2.1
  · exact hrow.2.2

theorem original_scalar_not_identically_zero (X : CoverMatrix) (hX : X ≠ 0) :
    ∃ u v : ℍ, coverScalar u v X ≠ 0 := by
  classical
  by_contra h
  apply hX
  apply original_scalar_zero_forces_matrix_zero
  intro u v
  by_contra huv
  exact h ⟨u, v, huv⟩

end
end C179Cover
