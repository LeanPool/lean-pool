/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.CoprimeFinite
public import LeanPool.Gichev.Extension.ProductLap
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Directional derivatives and the axis normal to two planes
-/

@[expose] public section

noncomputable section
namespace Conic
open Finset MvPolynomial
/-- A real vector with three coordinates. -/
abbrev Vec := Fin 3 → ℝ
/-- The linear form with coefficient vector `u`. -/
def lin (u : Vec) : Form := C (u 0) * X 0 + C (u 1) * X 1 + C (u 2) * X 2
/-- The directional derivative of a ternary form along `u`. -/
def dir (u : Vec) (p : Form) :=
  C (u 0) * pderiv 0 p + C (u 1) * pderiv 1 p + C (u 2) * pderiv 2 p
/-- The cross product of two vectors in three dimensions. -/
def normal (u v : Vec) : Vec :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem degree_zero_is_constant {p : Form} (hp : p.IsHomogeneous 0) : ∃ a : ℝ, p = C a := by
  exact ⟨_, (homogeneousComponent_eq_self hp).symm.trans (homogeneousComponent_zero _)⟩

theorem linear {p : Form} (hp : p.IsHomogeneous 1) : ∃ u : Vec, p = lin u := by
  have eq := hp.sum_X_mul_pderiv
  rw [Fin.sum_univ_three, one_smul] at eq
  have h (i : Fin 3) : (pderiv i p).IsHomogeneous 0 := hp.pderiv
  choose c hc using fun i => degree_zero_is_constant (h i)
  refine ⟨c, ?_⟩
  rw [←eq, hc, hc, hc, lin]
  ring

theorem lin_eval (u z : Vec) :
    eval z (lin u) = u 0 * z 0 + u 1 * z 1 + u 2 * z 2 := by simp [lin]

theorem lin_ne {u : Vec} (hu : u ≠ 0) : lin u ≠ 0 := by
  intro h; apply hu; funext i; fin_cases i
  · have := congrArg (eval ![1, 0, 0]) h; simpa [lin] using this
  · have := congrArg (eval ![0, 1, 0]) h; simpa [lin] using this
  · have := congrArg (eval ![0, 0, 1]) h; simpa [lin] using this

theorem normal_ne {u v : Vec} (h : LinearIndependent ℝ ![lin u, lin v]) :
    ∃ i, normal u v i ≠ 0 := by
  by_contra! hz
  rw [LinearIndependent.pair_iff] at h
  have h₀ := hz 0
  have h₁ := hz 1
  have h₂ := hz 2
  simp only [normal, Fin.isValue, Matrix.cons_val_zero, sub_eq_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h₀ h₁ h₂
  have dep (i : Fin 3) : v i • lin u + (-u i) • lin v = 0 := by
    simp only [smul_eq_C_mul, lin, map_neg]
    have e₀ := congrArg (C : ℝ →+* Form) h₀
    have e₁ := congrArg (C : ℝ →+* Form) h₁
    have e₂ := congrArg (C : ℝ →+* Form) h₂
    simp only [map_mul] at e₀ e₁ e₂
    fin_cases i
    · change C (v 0) * _ + -C (u 0) * _ = _
      linear_combination -(X 1) * e₂ + (X 2) * e₁
    · change C (v 1) * _ + -C (u 1) * _ = _
      linear_combination (X 0) * e₂ - (X 2) * e₀
    · change C (v 2) * _ + -C (u 2) * _ = _
      linear_combination -(X 0) * e₁ + (X 1) * e₀
  have hu : u = 0 := funext fun i => neg_eq_zero.mp (h _ _ (dep i)).2
  have ht := (h 1 0 (by simp [hu, lin])).1
  exact one_ne_zero ht

theorem dir_comm (u : Vec) (p : Form) (i : Fin 3) :
    pderiv i (dir u p) = dir u (pderiv i p) := by
  simp only [dir, map_add, pderiv_C_mul]
  rw [pderiv_comm i 0, pderiv_comm i 1, pderiv_comm i 2]

theorem normal_deriv {u v : Vec} {p : Form} (hu : dir u p = 0) (hv : dir v p = 0)
    (i j : Fin 3) :
    C (normal u v i) * pderiv j p = C (normal u v j) * pderiv i p := by
  have e₀ : C (normal u v 1) * pderiv 2 p = C (normal u v 2) * pderiv 1 p := by
    simp [normal]; unfold dir at hu hv
    linear_combination C (v 0) * hu - C (u 0) * hv
  have e₁ : C (normal u v 2) * pderiv 0 p = C (normal u v 0) * pderiv 2 p := by
    simp [normal]; unfold dir at hu hv
    linear_combination C (v 1) * hu - C (u 1) * hv
  have e₂ : C (normal u v 0) * pderiv 1 p = C (normal u v 1) * pderiv 0 p := by
    simp [normal]; unfold dir at hu hv
    linear_combination C (v 2) * hu - C (u 2) * hv
  fin_cases i <;> fin_cases j
  · rfl
  · exact e₂
  · exact e₁.symm
  · exact e₂.symm
  · rfl
  · exact e₀
  · exact e₁
  · exact e₀.symm
  · rfl
end Conic
end
