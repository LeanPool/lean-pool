/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular

/-! # Independence of the simple-zero weight from the tangent frame

The same two-dimensional determinant multiplies both the integral and
the local Jacobian. This calculation includes degenerate common zeros. -/

@[expose] public section
noncomputable section
open Real MvPolynomial Finset
namespace ForgetDB.Harmonics.Angular
open Signed (Space Sphere)
open Cartesian

namespace Cartesian

/-- The orthonormal basis determined by an orthonormal triple in three dimensions. -/
def frameBasis (e : Fin 3 → Space) (he : Orthonormal ℝ e) :
    OrthonormalBasis (Fin 3) ℝ Space :=
  OrthonormalBasis.mk he
    (he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [Signed.Space])).ge

theorem frameBasis_eq (e : Fin 3 → Space) (he : Orthonormal ℝ e) :
    ⇑(frameBasis e he) = e := OrthonormalBasis.coe_mk ..

theorem mean_axes (e : Fin 3 → Space) (he : Orthonormal ℝ e) (p : R) :
    Signed.average (aeval (axes e) p) = Signed.average p := by
  let B := frameBasis e he
  have hb (u : Space) (i : Fin 3) :
      ∑ j, e j i * u j = B.repr.symm u i := by
    have hu := B.sum_repr_symm u
    rw [show ⇑B = e from frameBasis_eq e he] at hu
    rw [← hu, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [PiLp.add_apply, PiLp.smul_apply, mul_comm]
  have hv : Signed.value (aeval (axes e) p) = fun u => Signed.value p (move B.repr.symm u) := by
    funext u
    rw [Signed.value, Signed.value, eval_subst]
    congr 2
    funext i
    rw [axes, map_sum]
    simp only [map_mul, eval_C, eval_X]
    exact hb u.val i
  rw [Signed.average, hv, integral_rotated]
  rfl

/-- The axes of the frame `S` at the pole `u`, expressed in the frame `T` there. -/
def changeAxes (T S : Law.Frames) (u : Sphere) : Fin 3 → Space :=
  (frameBasis _ (T.ortho u)).repr ∘ S.axis u

theorem change_ortho (T S : Law.Frames) (u : Sphere) :
    Orthonormal ℝ (changeAxes T S u) :=
  (S.ortho u).comp_linearIsometryEquiv _

theorem change_north (T S : Law.Frames) (u : Sphere) :
    changeAxes T S u 2 = EuclideanSpace.single 2 1 := by
  have hb := (frameBasis _ (T.ortho u)).repr_self 2
  rw [frameBasis_eq, T.north] at hb
  rw [changeAxes, Function.comp_apply, S.north, hb]

theorem change_frame (T S : Law.Frames) (u : Sphere) (p : R) :
    aeval (axes (changeAxes T S u)) (Law.inFrame T u p) = Law.inFrame S u p := by
  let e := changeAxes T S u
  have hc (j i : Fin 3) : (∑ k, T.axis u k i * e j k) = S.axis u j i := by
    have he := (frameBasis _ (T.ortho u)).sum_repr (S.axis u j)
    rw [frameBasis_eq] at he
    change (∑ k, e j k • T.axis u k) = S.axis u j at he
    rw [← he, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [PiLp.add_apply, PiLp.smul_apply, mul_comm]
  have hx (i : Fin 3) : aeval (axes e) (axes (T.axis u) i) = axes (S.axis u) i := by
    unfold axes
    simp only [map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, ← map_mul, ← map_sum, hc]
  change aeval (axes e) (aeval (axes (T.axis u)) p) = aeval (axes (S.axis u)) p
  induction p using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X, hx]

/-- The signed area of the first two frame vectors after projection onto the XY-plane. -/
def tangentDet (e : Fin 3 → Space) : ℝ := e 0 0 * e 1 1 - e 1 0 * e 0 1

variable {n : ℕ} {f g : R}

theorem changed_rows (e : Fin 3 → Space) (hn : e 2 = EuclideanSpace.single 2 1)
    (D : Signed.Rows n f g 0) :
    ∃ E : Signed.Rows n (aeval (axes e) f) (aeval (axes e) g) 0,
      E.det = C (tangentDet e) * aeval (axes e) D.det := by
  let A : R →ₐ[ℝ] R := aeval (axes e)
  have he {p : R} (hp : p.IsHomogeneous (n - 1)) : (A p).IsHomogeneous (n - 1) := by
    simpa only [one_mul] using hp.aeval _ (axes_degree e)
  let r (a b : R) (i : Fin 3) := C (e i 0) * A a + C (e i 1) * A b
  have hr {a b : R} (ha : a.IsHomogeneous (n - 1)) (hb : b.IsHomogeneous (n - 1)) (i : Fin 3) :
      (r a b i).IsHomogeneous (n - 1) := ((he ha).C_mul _).add ((he hb).C_mul _)
  have hrow (a b : R) : A (a * x + b * y) = r a b 0 * x + r a b 1 * y := by
    simp [A, x, y, axes, Fin.sum_univ_three, hn, r]
    ring
  refine ⟨⟨r D.a D.b 0, r D.a D.b 1, r D.c D.d 0, r D.c D.d 1, hr D.ha D.hb _,
    hr D.ha D.hb _, hr D.hc D.hd _, hr D.hc D.hd _, ?_, ?_⟩, ?_⟩
  · refine (congrArg A (rows_first D)).trans ?_
    simpa [x, y] using hrow D.a D.b
  · refine (congrArg A (rows_second D)).trans ?_
    simpa [x, y] using hrow D.c D.d
  · simp only [Signed.Rows.det, tangentDet, map_sub, map_mul, r, A]
    ring

theorem pole_axes (e : Fin 3 → Space) (hn : e 2 = EuclideanSpace.single 2 1) (p : R) :
    Signed.onChart (aeval (axes e) p) 0 = Signed.onChart p 0 := by
  rw [Signed.onChart, eval_subst, Signed.onChart]
  congr 2
  funext i
  simp only [Signed.affine, Prod.fst_zero, Prod.snd_zero, axes, Fin.sum_univ_three,
    Fin.isValue, hn, PiLp.single_apply, MonoidWithZeroHom.map_ite_one_zero, ite_mul,
      one_mul, zero_mul, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        mul_zero, Matrix.cons_val_one, add_zero, zero_add]
  fin_cases i <;> simp

end Cartesian

variable {n : ℕ} [NeZero n] {f g : Signed.Form}

theorem AtPole.moment_eq {A B : Fin n → Coeff} (h : AtPole n f g A B)
    (D : Signed.Rows n f g 0) : Law.determinantMoment n f g = Signed.average D.det := by
  unfold Law.determinantMoment
  split
  · rw [h.integral, h.integral]
  · next hn => exact (hn h.matrix_exists).elim

/-- Reorienting the tangent plane changes both signed quantities by
the determinant of the same orthogonal change of axes. -/
theorem weight_change (T S : Law.Frames) (u : Signed.Sphere)
    (hf : Signed.Harmonic n f) (hg : Signed.Harmonic n g)
    (hf₀ : Signed.value f u = 0) (hg₀ : Signed.value g u = 0) :
    let c := tangentDet (changeAxes T S u)
    Law.determinantMoment n (Law.inFrame S u f) (Law.inFrame S u g) =
      c * Law.determinantMoment n (Law.inFrame T u f) (Law.inFrame T u g) ∧
    Signed.jacobian (Law.inFrame S u f) (Law.inFrame S u g) 0 =
      c * Signed.jacobian (Law.inFrame T u f) (Law.inFrame T u g) 0 := by
  obtain ⟨_, _, hT, _⟩ := theorem7 T u hf hg hf₀ hg₀
  obtain ⟨_, _, hS, _⟩ := theorem7 S u hf hg hf₀ hg₀
  obtain ⟨D⟩ := hT.matrix_exists
  have he := changed_rows _ (change_north T S u) D
  rw [change_frame T S u f, change_frame T S u g] at he
  obtain ⟨E, hE⟩ := he
  constructor
  · rw [hS.moment_eq E, hT.moment_eq D, hE, mean_const, mean_axes _ (change_ortho T S u)]
  · rw [← E.at_root, ← D.at_root, hE]
    rw [Signed.onChart, map_mul, eval_C]
    exact congrArg (_ * ·) (pole_axes _ (change_north T S u) D.det)

theorem weight_independent (T S : Law.Frames) (u : Signed.Sphere)
    (hf : Signed.Harmonic n f) (hg : Signed.Harmonic n g)
    (hf₀ : Signed.value f u = 0) (hg₀ : Signed.value g u = 0) :
    Law.weight n T f g u = Law.weight n S f g u := by
  obtain ⟨hm, hj⟩ := weight_change T S u hf hg hf₀ hg₀
  have hd := (weight_change S T u hf hg hf₀ hg₀).2
  unfold Law.weight
  dsimp only
  rw [hm, hj]
  by_cases hz : Signed.jacobian (Law.inFrame T u f) (Law.inFrame T u g) 0 = 0
  · simp [hz]
  have hc : tangentDet (changeAxes T S u) ≠ 0 := by
    intro hc
    rw [hj, hc, zero_mul, mul_zero] at hd
    exact hz hd
  rw [mul_div_mul_left _ _ hc]

end ForgetDB.Harmonics.Angular
