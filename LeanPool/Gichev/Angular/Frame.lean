/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Rows
public import LeanPool.Gichev.Law.Model

/-! Transform any chosen orthonormal frame to the coordinate frame.
The chain rule below is for formal polynomial derivatives. -/

@[expose] public section
noncomputable section
open Real MvPolynomial Finset
namespace ForgetDB.Harmonics.Angular.Cartesian
open Signed (Space Sphere)

/-- The i-th Cartesian coordinate of a vector given by its components in the frame `e`. -/
def axes (e : Fin 3 → Space) (i : Fin 3) : R :=
  ∑ j, C (e j i) * X j

theorem axes_degree (e : Fin 3 → Space) (i : Fin 3) : (axes e i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X ℝ j).C_mul _)

theorem axes_partial (e : Fin 3 → Space) (i j : Fin 3) :
    pderiv j (axes e i) = C (e j i) := by
  rw [axes, map_sum, sum_eq_single j]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro k _ h
    rw [pderiv_C_mul, pderiv_X_of_ne h, mul_zero]
  · simp

theorem partial_chain (e : Fin 3 → Space) (p : R) (j : Fin 3) :
    pderiv j (aeval (axes e) p) =
      ∑ i, C (e j i) * aeval (axes e) (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, algebraMap_eq, pderiv_C, map_zero, mul_zero, sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, pderiv_mul, hp, aeval_X, axes_partial, sum_mul]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, mul_add, sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    · rw [sum_eq_single k]
      · rw [pderiv_X_self, map_one, mul_one, mul_comm]
      · intro i _ h
        rw [pderiv_X_of_ne (Ne.symm h), map_zero, mul_zero, mul_zero]
      · simp

theorem orthogonal_rows {e : Fin 3 → Space} (he : Orthonormal ℝ e) (i k : Fin 3) :
    (∑ j, e j i * e j k) = if i = k then 1 else 0 := by
  have hs := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Signed.Space])
  let B := OrthonormalBasis.mk he hs.ge
  have h := B.sum_inner_mul_inner (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
  simpa [B, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    PiLp.single_apply, eq_comm] using h

theorem lap_chain {e : Fin 3 → Space} (he : Orthonormal ℝ e) (p : R) :
    lap (aeval (axes e) p) = aeval (axes e) (lap p) := by
  let D (i k : Fin 3) := aeval (axes e) (pderiv k (pderiv i p))
  have second (j : Fin 3) : pderiv j (pderiv j (aeval (axes e) p)) =
      ∑ i, ∑ k, C (e j i * e j k) * D i k := by
    rw [partial_chain, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [pderiv_C_mul, partial_chain, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, mul_assoc]
  rw [lap, lap, map_sum]
  simp only [second]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← sum_mul, ← map_sum, orthogonal_rows he]
  rw [sum_eq_single i]
  · simp [D]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

variable {n : ℕ} {f g : R}

theorem frame_harmonic (T : Law.Frames) (u : Sphere) (hf : Signed.Harmonic n f) :
    Signed.Harmonic n (Law.inFrame T u f) := by
  have hh := hf.1.aeval _ (axes_degree (T.axis u))
  rw [one_mul] at hh
  refine ⟨hh, ?_⟩
  change lap (aeval (axes (T.axis u)) f) = 0
  have hl : lap f = 0 := hf.2
  rw [lap_chain (T.ortho u), hl, map_zero]

theorem frame_value (T : Law.Frames) (u : Sphere) (f : R) :
    Signed.onChart (Law.inFrame T u f) 0 = Signed.value f u := by
  rw [Signed.onChart, Law.inFrame, eval_subst, Signed.value]
  congr 2
  funext i
  rw [map_sum, Fin.sum_univ_three]
  simp [Signed.affine, T.north]

end ForgetDB.Harmonics.Angular.Cartesian
