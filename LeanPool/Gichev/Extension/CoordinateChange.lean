/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Frame
public import LeanPool.Gichev.Extension.Sections

/-!
# Orthogonal changes of coordinates for homogeneous harmonic forms
-/

@[expose] public section

noncomputable section
namespace Conic
open Finset MvPolynomial
open ForgetDB.Harmonics.Signed (Space)
open ForgetDB.Harmonics.Angular.Cartesian (axes axes_degree lap_chain orthogonal_rows eval_subst)
/-- An ordered triple of vectors in Euclidean three-space. -/
abbrev Frame := Fin 3 → Space
/-- Form a linear combination of the frame vectors with coordinates `z`. -/
def turn (e : Frame) (z : Vec) : Vec := fun i => ∑ j, e j i * z j
/-- Pair a vector with each frame vector by the Euclidean inner product. -/
def back (e : Frame) (z : Vec) : Vec := fun j => ∑ i, e j i * z i
/-- Substitute the linear forms of the frame into a ternary polynomial. -/
def rotate (e : Frame) : Form →ₐ[ℝ] Form := aeval (axes e)
variable {e : Frame} {p q : Form} {n : ℕ}

theorem orth_cols (he : Orthonormal ℝ e) (j k : Fin 3) :
    (∑ i, e j i * e k i) = if j = k then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp he) k j
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, eq_comm] using h

theorem turn_back (he : Orthonormal ℝ e) (z : Vec) : turn e (back e z) = z := by
  funext i
  simp only [turn, back, mul_sum, ←mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, orthogonal_rows he, ite_mul, one_mul, zero_mul]
  simp

theorem back_turn (he : Orthonormal ℝ e) (z : Vec) : back e (turn e z) = z := by
  funext i
  simp only [turn, back, mul_sum, ←mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, orth_cols he, ite_mul, one_mul, zero_mul]
  simp

theorem adjoint (e : Frame) (x y : Vec) :
    eval y (lin (turn e x)) = eval (back e y) (lin x) := by
  have h (u z : Vec) : eval z (lin u) = ∑ i, u i * z i := by rw [lin_eval, Fin.sum_univ_three]
  rw [h, h]
  simp only [turn, back, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem back_unit (he : Orthonormal ℝ e) {z : Vec} (hz : unit z) : unit (back e z) := by
  have h := adjoint e (back e z) z
  rw [turn_back he, lin_eval, lin_eval] at h
  simp only [unit, pow_two] at hz ⊢
  exact h.symm.trans hz

theorem rotate_eval (e : Frame) (z : Vec) (p : Form) :
    eval z (rotate e p) = eval (turn e z) p := by
  rw [rotate, eval_subst]
  congr 2
  funext i
  simp [axes, turn]

theorem rotate_inj (he : Orthonormal ℝ e) : Function.Injective (rotate e) := by
  intro p q h
  apply MvPolynomial.funext
  intro z
  have hh := congrArg (eval (back e z)) h
  rwa [rotate_eval, rotate_eval, turn_back he] at hh

theorem rotate_indep (he : Orthonormal ℝ e) (h : LinearIndependent ℝ ![p, q]) :
    LinearIndependent ℝ ![rotate e p, rotate e q] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  exact h a b (rotate_inj he (by rw [map_add, map_smul, map_smul, map_zero]; exact hab))

theorem rotate_hom (e : Frame) (h : p.IsHomogeneous n) : (rotate e p).IsHomogeneous n := by
  simpa only [one_mul, rotate] using h.aeval _ (axes_degree e)

theorem rotate_lap (he : Orthonormal ℝ e) (h : lap (p * q) = 0) :
    lap (rotate e p * rotate e q) = 0 := by
  rw [← map_mul]
  have eq := lap_chain he (p * q)
  simp only [ForgetDB.Harmonics.Angular.Cartesian.lap, Fin.sum_univ_three] at eq
  exact eq.trans ((congrArg (rotate e) h).trans (map_zero _))

theorem rotate_sections (he : Orthonormal ℝ e) (h : Sections (surface (rotate e p))) :
    Sections (surface p) := by
  obtain ⟨A, ha, hn, hs⟩ := h
  refine ⟨(fun a => (turn e a.1, a.2)) '' A, ha.image _, ?_, ?_⟩
  · rintro _ ⟨a, ha', rfl⟩ h0
    apply hn a ha'
    change turn e a.1 = 0 at h0
    rw [←back_turn he a.1, h0]
    funext j
    simp [back]
  · intro z
    constructor
    · rintro ⟨hz, hp⟩
      have hh := (hs (back e z)).mp ⟨back_unit he hz, by rw [rotate_eval, turn_back he, hp]⟩
      obtain ⟨a, ha', eq⟩ := hh.2
      exact ⟨hz, _, ⟨a, ha', rfl⟩, (adjoint _ _ _).trans eq⟩
    · rintro ⟨hz, _, ⟨a, ha', rfl⟩, eq⟩
      have hh := ((hs (back e z)).mpr ⟨back_unit he hz, a, ha', (adjoint _ _ _).symm.trans eq⟩).2
      rw [rotate_eval, turn_back he] at hh
      exact ⟨hz, hh⟩
end Conic
end
