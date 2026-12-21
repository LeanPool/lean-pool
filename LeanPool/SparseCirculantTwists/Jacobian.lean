/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Energy
public import LeanPool.SparseCirculantTwists.Model
public import LeanPool.SparseCirculantTwists.Stability
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The energy and the linearization of the Kuramoto field

For an arbitrary finite simple graph, differentiate the actual vector field
along a line. Swapping the two orientations of each edge identifies its
Jacobian with the negative Hessian in the quadratic - form convention.
-/

@[expose] public section

noncomputable section
namespace Twist

variable {V : Type} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (θ x y : V → ℝ)

/-- Action of the Jacobian on a perturbation x at the phase vector θ. -/
def jacobianAction (u : V) : ℝ :=
  ∑ v ∈ G.neighborFinset u, Real.cos (θ v - θ u) * (x v - x u)

/-- Vector-valued directional derivative of the Kuramoto field. -/
theorem hasDerivAt_field :
    HasDerivAt (fun t : ℝ => field G (fun u => θ u + t * x u))
      (jacobianAction G θ x) 0 := by
  have h (i : V) : HasDerivAt (fun t : ℝ => θ i + t * x i) (x i) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (x i)).const_add (θ i)
  apply hasDerivAt_pi.mpr
  intro u
  unfold field jacobianAction
  apply HasDerivAt.fun_sum
  intro v _
  simpa only [Pi.sub_apply, zero_mul, add_zero] using ((h v).sub (h u)).sin

theorem deriv_field :
    deriv (fun t : ℝ => field G (fun u => θ u + t * x u)) 0 = jacobianAction G θ x :=
  (hasDerivAt_field G θ x).deriv

/-- Differentiability on the full phase space. -/
theorem differentiable_field : Differentiable ℝ (field G) := by
  have coord (v : V) : Differentiable ℝ (fun z : V → ℝ => z v) := differentiable_apply v
  apply differentiable_pi.mpr
  intro u
  unfold field
  apply Differentiable.fun_sum
  intro v _
  exact ((coord v).sub (coord u)).sin

/-- The Fréchet derivative acts by the same formula. -/
theorem fderiv_field_apply : fderiv ℝ (field G) θ x = jacobianAction G θ x := by
  have line : HasDerivAt (fun t : ℝ => θ + t • x) x 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add θ
  have hd := ((differentiable_field G) θ).hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  exact hd.unique (hasDerivAt_field G θ x)

/-- The infinitesimal common phase shift is neutral. -/
theorem jacobian_constant (c : ℝ) : jacobianAction G θ (fun _ => c) = 0 := by
  funext u
  simp [jacobianAction]

private theorem swap_edges (f : V → V → ℝ) :
    (∑ u, ∑ v ∈ G.neighborFinset u, f u v) =
      ∑ u, ∑ v ∈ G.neighborFinset u, f v u := by
  simp_rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj u v
  · simp only [h, h.symm, ite_true]
  · have h' : ¬ G.Adj v u := fun e => h e.symm
    simp only [h, h', ite_false]

private theorem antisym_pairing (f : V → V → ℝ) (hf : ∀ u v, f v u = -f u v) :
    (∑ u, x u * ∑ v ∈ G.neighborFinset u, f u v) =
      -((∑ u, ∑ v ∈ G.neighborFinset u, f u v * (x v - x u)) / 2) := by
  simp_rw [Finset.mul_sum]
  have he := swap_edges G (fun u v => x u * f u v)
  calc
    _ = -((∑ u, ∑ v ∈ G.neighborFinset u, -(x u * f u v + x v * f v u)) / 2) := by
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]
      linarith only [he]
    _ = _ := by
      congr 2
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hf u v]
      ring

/-- The field is the negative gradient of the energy in the Euclidean pairing. -/
theorem field_pairing :
    (∑ u, x u * field G θ u) = -deriv (fun t : ℝ => energy G (fun u => θ u + t * x u)) 0 := by
  unfold field
  rw [antisym_pairing G x (fun u v => Real.sin (θ v - θ u))
      (by intro u v; rw [← Real.sin_neg, neg_sub]), (hasDerivAt_energy G θ x 0).deriv]
  simp only [zero_mul, add_zero]
  congr 2
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← neg_sub (θ u) (θ v), Real.sin_neg, ← neg_sub (x u) (x v), neg_mul_neg]

private theorem cos_flip (a b : ℝ) : Real.cos (a - b) = Real.cos (b - a) := by
  rw [← Real.cos_neg, neg_sub]

/-- Symmetry of the Jacobian in the Euclidean inner product. -/
theorem jacobian_symmetric :
    (∑ u, y u * jacobianAction G θ x u) = ∑ u, x u * jacobianAction G θ y u := by
  have h (z : V → ℝ) (u v : V) :
      Real.cos (θ u - θ v) * (z u - z v) =
        -(Real.cos (θ v - θ u) * (z v - z u)) := by
    rw [cos_flip, ← mul_neg, neg_sub]
  unfold jacobianAction
  rw [antisym_pairing G y _ (h x), antisym_pairing G x _ (h y)]
  congr 2
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- The quadratic form of the field Jacobian equals the negative energy Hessian. -/
theorem jacobian_form :
    (∑ u, x u * jacobianAction G θ x u) = -form G θ x := by
  unfold jacobianAction form
  rw [antisym_pairing G x (fun u v => Real.cos (θ v - θ u) * (x v - x u))
      (by intro u v; rw [cos_flip, ← mul_neg, neg_sub])]
  congr 2
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [cos_flip, ← neg_sub (x u) (x v)]
  ring

/-- The identity stated with actual derivatives on both sides. -/
theorem deriv_field_pairing :
    (∑ u, x u * deriv (fun t : ℝ => field G (fun v => θ v + t * x v)) 0 u) =
      -deriv (deriv (fun t : ℝ => energy G (fun v => θ v + t * x v))) 0 := by
  rw [deriv_field, deriv_deriv_energy, jacobian_form]

/-- Strict transverse negativity of the vector-field derivative is precisely
the stability predicate used for the circulant theorem. -/
theorem stable_iff_deriv_field_negative {n : ℕ} [NeZero n] (T : Finset (ZMod n)) (p : ZMod n) :
    Stable T p ↔ ∀ z : ZMod n → ℝ, z ≠ 0 → ∑ u, z u = 0 →
      (∑ u, z u * deriv (fun t : ℝ =>
        field (circulant T) (fun v => twist p v + t * z v)) 0 u) < 0 := by
  simp only [Stable, deriv_field, jacobian_form, neg_lt_zero]

/-- Equivalent strict test using the Fréchet derivative as a linear map. -/
theorem stable_iff_fderiv_field_negative {n : ℕ} [NeZero n] (T : Finset (ZMod n)) (p : ZMod n) :
    Stable T p ↔ ∀ z : ZMod n → ℝ, z ≠ 0 → ∑ u, z u = 0 →
      (∑ u, z u * fderiv ℝ (field (circulant T)) (twist p) z u) < 0 := by
  simp only [Stable, fderiv_field_apply, jacobian_form, neg_lt_zero]

end Twist
