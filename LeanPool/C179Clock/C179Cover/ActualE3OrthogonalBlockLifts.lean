/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.ActualE2NativeSpatialRotation
public import LeanPool.C179Clock.C179Cover.ActualE2FourPortCalibration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Appendix E: Actual E3 Orthogonal Block Lifts. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- The actual orientation-reversing native GL₂ representative, not a formal
negative spatial matrix assumed to have a lift. -/
def c179E3ReflectionGL : A62U5.Deck.RGL :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,0;0,-1] (by
    rw [Matrix.det_fin_two]
    change (1 : ℝ)*(-1)-0*0 ≠ 0
    norm_num)

theorem c179_E3_native_reflection_GL_det : c179E3ReflectionGL.det.val = -1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ).det = -1
  rw [Matrix.det_fin_two]
  change (1 : ℝ)*(-1)-0*0 = -1
  norm_num

/-- The projective transformation representing the reference spatial reflection. -/
def c179E3NativeReflection : PGL(2, ℝ) := ProjGenLinGroup.mk c179E3ReflectionGL

theorem c179_E3_native_reflection_matrix :
    actualDeckMatrix c179E3NativeReflection =
      !![1,0,0;0,-1,0;0,0,1] := by
  rw [c179E3NativeReflection, actual_deck_eq_of_normalized _
    (by rw [c179_E3_native_reflection_GL_det, abs_neg, abs_one])]
  have h₀₀ : c179E3ReflectionGL 0 0 = 1 := rfl
  have h₀₁ : c179E3ReflectionGL 0 1 = 0 := rfl
  have h₁₀ : c179E3ReflectionGL 1 0 = 0 := rfl
  have h₁₁ : c179E3ReflectionGL 1 1 = -1 := rfl
  norm_num [normalizedLorentz,h₀₀,h₀₁,h₁₀,h₁₁]

theorem c179_E3_time_block_fixes_i (p : PGL(2, ℝ)) (a b c d : ℝ)
    (hp : actualDeckMatrix p = !![1,0,0;0,a,b;0,c,d]) :
    p • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply futurePort_injective
  rw [← actual_deck_intertwines p UpperHalfPlane.I, hp, c179_futurePort_i]
  funext i
  fin_cases i <;>
    norm_num [Matrix.mulVec_apply_eq_sum,Fin.sum_univ_three,Matrix.vecHead,Matrix.vecTail,
      Function.comp_apply]

theorem c179_E3_native_reflection_fixes_i :
    c179E3NativeReflection • UpperHalfPlane.I = UpperHalfPlane.I :=
  c179_E3_time_block_fixes_i c179E3NativeReflection (-1) 0 0 1 c179_E3_native_reflection_matrix

private theorem c179_E3_orthogonal_coordinate_read
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : Aᵀ * A = 1) :
    A 0 0 ^ 2 + A 1 0 ^ 2 = 1 ∧ A 0 1 ^ 2 + A 1 1 ^ 2 = 1 ∧
      A 0 0 * A 0 1 + A 1 0 * A 1 1 = 0 := by
  have h₀ := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 0) hA
  have h₁ := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 1) hA
  have hc := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) hA
  exact ⟨by simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_two,
      pow_two] using h₀,
    by simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_two,
      pow_two] using h₁,
    by simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_two] using hc⟩

private theorem c179_E3_orthogonal_coordinate_branch (a b c d : ℝ)
    (hx : a ^ 2 + b ^ 2 = 1) (hy : c ^ 2 + d ^ 2 = 1) (hxy : a * c + b * d = 0) :
    (a=d ∧ b=-c) ∨ (a=-d ∧ b=c) := by
  let δ := a*d-b*c
  have hd : δ^2 = 1 := by
    calc
      δ^2 = (a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 := by dsimp only [δ]; ring
      _ = 1 := by rw [hx,hy,hxy]; norm_num
  have ha : δ*d = a := by
    dsimp only [δ]
    linear_combination a*hy-c*hxy
  have hb : -(δ*c) = b := by
    dsimp only [δ]
    linear_combination b*hy-d*hxy
  have hδ : δ = 1 ∨ δ = -1 := by
    have hz : (δ-1)*(δ+1) = 0 := by nlinarith only [hd]
    rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inl (sub_eq_zero.mp hz)
    · exact Or.inr (by linarith only [hz])
  rcases hδ with h | h
  · exact Or.inl ⟨by simpa only [h,one_mul] using ha.symm,
      by simpa only [h,one_mul] using hb.symm⟩
  · have ha' : -d = a := by simpa [h] using ha
    have hb' : c = b := by simpa [h] using hb
    exact Or.inr ⟨ha'.symm,hb'.symm⟩

/-- Every spatial orthogonal block, including the other orientation, is exactly
an actual original PGL label fixing the physical axis point. -/
theorem c179_E3_native_orthogonal_block_lift
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : Aᵀ*A = 1) :
    ∃ p : PGL(2, ℝ), p • UpperHalfPlane.I = UpperHalfPlane.I ∧
      actualDeckMatrix p = !![1,0,0;0,A 0 0,A 0 1;0,A 1 0,A 1 1] := by
  obtain ⟨hx,hy,hxy⟩ := c179_E3_orthogonal_coordinate_read A hA
  obtain ⟨Q,_,hQ⟩ := c179_E2_native_rotation_at_unit (A 0 1) (A 1 1) hy
  let p : PGL(2, ℝ) := ProjGenLinGroup.mk Q
  have hP : actualDeckMatrix p =
      !![1,0,0;0,A 1 1,A 0 1;0,-(A 0 1),A 1 1] := hQ
  have hI : p • UpperHalfPlane.I = UpperHalfPlane.I :=
    c179_E3_time_block_fixes_i p (A 1 1) (A 0 1) (-(A 0 1)) (A 1 1) hP
  rcases c179_E3_orthogonal_coordinate_branch (A 0 0) (A 1 0) (A 0 1) (A 1 1) hx hy hxy with
    ⟨ha,hb⟩ | ⟨ha,hb⟩
  · refine ⟨p,hI,?_⟩
    rw [hP,ha,hb]
  · refine ⟨p*c179E3NativeReflection, ?_, ?_⟩
    · rw [mul_smul,c179_E3_native_reflection_fixes_i,hI]
    · rw [actual_deck_mul,hP,c179_E3_native_reflection_matrix,ha,hb]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecHead,Matrix.vecTail,
          Function.comp_apply]

theorem c179_E3_native_J_lift :
    ∃ p : PGL(2, ℝ), p • UpperHalfPlane.I = UpperHalfPlane.I ∧
      actualDeckMatrix p = Matrix.diagonal ![1,-1,-1] := by
  obtain ⟨Q,_,hQ⟩ := c179_E2_native_rotation_at_unit 0 (-1) (by norm_num)
  let p : PGL(2, ℝ) := ProjGenLinGroup.mk Q
  have hP : actualDeckMatrix p = !![1,0,0;0,-1,0;0,0,-1] := by simpa using hQ
  refine ⟨p,c179_E3_time_block_fixes_i p (-1) 0 0 (-1) hP,?_⟩
  rw [hP]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.diagonal_apply,Matrix.vecHead,Matrix.vecTail,Function.comp_apply]

end
end C179Cover
