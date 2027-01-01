/-
Copyright (c) 2026 JD Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JD Jones
-/
module

public import LeanPool.PlanarMidpoint.Coordinates
public import LeanPool.PlanarMidpoint.ExceptionalGeometry
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-! Fixed conformal changes of coordinates and the complete pointwise kernel classification.
No position-dependent frame is differentiated. -/

@[expose] public section
noncomputable section

namespace PlanarMidpoint


/-- Pullback of a cubic tensor by a fixed conformal change of coordinates. -/
def pullCoeff (s t : ℝ) (c : Coeff) : Coeff :=
  ![c 0 * s ^ 3 + 3 * c 1 * s ^ 2 * t + 3 * c 2 * s * t ^ 2 + c 3 * t ^ 3,
    -c 0 * s ^ 2 * t + c 1 * (s ^ 3 - 2 * s * t ^ 2) + c 2 * (2 * s ^ 2 * t - t ^ 3) + c 3 * s * t
        ^ 2,
    c 0 * s * t ^ 2 + c 1 * (t ^ 3 - 2 * s ^ 2 * t) + c 2 * (s ^ 3 - 2 * s * t ^ 2) + c 3 * s ^ 2
        * t,
    -c 0 * t ^ 3 + 3 * c 1 * s * t ^ 2 - 3 * c 2 * s ^ 2 * t + c 3 * s ^ 3]

/-- Pullback of all four tensor indices of a cubic derivative. -/
def pullDerivative (s t : ℝ) (z : DerivativeArray) : DerivativeArray :=
  let x := pullCoeff s t ![s * z 0 + t * z 4, s * z 1 + t * z 5, s * z 2 + t * z 6, s * z 3 + t *
      z 7]
  let y := pullCoeff s t ![-t * z 0 + s * z 4, -t * z 1 + s * z 5, -t * z 2 + s * z 6, -t * z 3 +
      s * z 7]
  ![x 0, x 1, x 2, x 3, y 0, y 1, y 2, y 3]

theorem pullCoeff_inverse (s t : ℝ) (c : Coeff) :
    pullCoeff s (-t) (pullCoeff s t c) = (s ^ 2 + t ^ 2) ^ 3 • c := by
  ext i
  fin_cases i <;> simp [pullCoeff] <;> ring

theorem pullDerivative_inverse (s t : ℝ) (z : DerivativeArray) :
    pullDerivative s (-t) (pullDerivative s t z) = (s ^ 2 + t ^ 2) ^ 4 • z := by
  ext i
  fin_cases i <;> simp [pullDerivative, pullCoeff] <;> ring

theorem pullDerivative_ne_zero (s t : ℝ) (z : DerivativeArray)
    (hr : s ^ 2 + t ^ 2 ≠ 0) (hz : z ≠ 0) : pullDerivative s t z ≠ 0 := by
  intro he
  have hi := pullDerivative_inverse s t z
  rw [he] at hi
  have hh : pullDerivative s (-t) 0 = 0 := by simp [pullDerivative, pullCoeff]
  rw [hh] at hi
  exact hz ((smul_eq_zero.mp hi.symm).resolve_left (pow_ne_zero 4 hr))

/-- The linear change of variables with columns `(s, t)` and `(-t, s)`. -/
private def conformal (s t : ℝ) : E →ₗ[ℝ] E where
  toFun u := vec (s * u 0 - t * u 1) (t * u 0 + s * u 1)
  map_add' u v := by
    apply vec_ext <;> simp <;> ring1
  map_smul' r u := by
    apply vec_ext <;> simp <;> ring1

private theorem conformal_apply (s t : ℝ) (u : E) :
    conformal s t u = vec (s * u 0 - t * u 1) (t * u 0 + s * u 1) := rfl

private theorem conformal_adjoint (s t : ℝ) (u : E) :
    conformal s t (conformal s (-t) u) = (s ^ 2 + t ^ 2) • u := by
  apply vec_ext <;> simp [conformal_apply] <;> ring1

private theorem K_pullCoeff (s t : ℝ) (c : Coeff) (u v : E) :
    K (pullCoeff s t c) u v = conformal s (-t) (K c (conformal s t u) (conformal s t v)) := by
  apply vec_ext <;> simp [K, conformal_apply, pullCoeff] <;> ring1

private theorem arrayApply_pullDerivative (s t : ℝ) (z : DerivativeArray) (u : E) :
    arrayApply (pullDerivative s t z) u = pullCoeff s t (arrayApply z (conformal s t u)) := by
  funext i
  fin_cases i <;> simp [arrayApply, pullDerivative, pullCoeff, conformal_apply] <;> ring1

private theorem arrayApply_smul_vector (z : DerivativeArray) (r : ℝ) (u : E) :
    arrayApply z (r • u) = r • arrayApply z u := by
  funext i
  fin_cases i <;> simp [arrayApply] <;> ring1

private theorem K_smul_right (c : Coeff) (r : ℝ) (u v : E) :
    K c u (r • v) = r • K c u v := by
  apply vec_ext <;> simp [K] <;> ring1

private theorem K_smul_coeff (c : Coeff) (r : ℝ) (u v : E) :
    K (r • c) u v = r • K c u v := by
  apply vec_ext <;> simp [K] <;> ring1

/-- Each nested contraction contributes the same squared scale from the change of variables
composed with its adjoint. -/
private theorem arrayObstruction_pull (s t : ℝ) (c : Coeff) (z : DerivativeArray) (u : E) :
    arrayObstruction (pullCoeff s t c) (pullDerivative s t z) u =
      (s ^ 2 + t ^ 2) • conformal s (-t) (arrayObstruction c z (conformal s t u)) := by
  simp only [arrayObstruction, K_pullCoeff, arrayApply_pullDerivative, conformal_adjoint,
    arrayApply_smul_vector, K_smul_right, K_smul_coeff, map_add, map_sub, map_smul, map_nsmul,
    smul_add, smul_sub]
  rw [smul_comm (2 : ℕ) (s ^ 2 + t ^ 2), smul_comm (5 : ℕ) (s ^ 2 + t ^ 2),
    smul_comm (4 : ℕ) (s ^ 2 + t ^ 2)]

theorem kernel_pull (s t : ℝ) (c : Coeff) (z : DerivativeArray)
    (h : Algebra.Kernel (c 0) (c 1) (c 2) (c 3) z) :
    Algebra.Kernel (pullCoeff s t c 0) (pullCoeff s t c 1)
      (pullCoeff s t c 2) (pullCoeff s t c 3) (pullDerivative s t z) := by
  apply (kernel_iff_arrayObstruction_zero _ _).2
  intro u
  rw [arrayObstruction_pull, (kernel_iff_arrayObstruction_zero c z).1 h, map_zero, smul_zero]

theorem kernel_smul_coeff (r : ℝ) (c : Coeff) (z : DerivativeArray)
    (h : Algebra.Kernel (c 0) (c 1) (c 2) (c 3) z) :
    Algebra.Kernel ((r • c) 0) ((r • c) 1) ((r • c) 2) ((r • c) 3) z := by
  apply (kernel_iff_arrayObstruction_zero _ _).2
  intro u
  have scale : arrayObstruction (r • c) z u = r • arrayObstruction c z u := by
    simp only [arrayObstruction, K_smul_coeff, K_smul_right, arrayApply_smul_vector,
      smul_add, smul_sub]
    rw [smul_comm (2 : ℕ) r, smul_comm (5 : ℕ) r, smul_comm (4 : ℕ) r]
  rw [scale, (kernel_iff_arrayObstruction_zero c z).1 h, smul_zero]

/-- Normalize a nonzero trace by a fixed conformal pullback. -/
def normalizedCoeff (c : Coeff) : Coeff :=
  (radiusSq (trace c) ^ 2)⁻¹ • pullCoeff (trace c 0) (trace c 1) c

theorem normalizedCoeff_trace (c : Coeff) (ht : trace c ≠ 0) :
    normalizedCoeff c 0 + normalizedCoeff c 2 = 1 ∧
    normalizedCoeff c 1 + normalizedCoeff c 3 = 0 := by
  have hr := radiusSq_ne_zero ht
  constructor <;> simp [normalizedCoeff, pullCoeff, trace, radiusSq] <;>
    field_simp [show (c 0 + c 2) ^ 2 + (c 1 + c 3) ^ 2 ≠ 0 from hr] <;> ring

theorem pullCoeff_smul (s t r : ℝ) (c : Coeff) :
    pullCoeff s t (r • c) = r • pullCoeff s t c := by
  ext i
  fin_cases i <;> simp [pullCoeff] <;> ring

theorem inverse_normalizedCoeff (c : Coeff) (ht : trace c ≠ 0) :
    pullCoeff (trace c 0) (-(trace c 1)) (normalizedCoeff c) =
      radiusSq (trace c) • c := by
  have hr := radiusSq_ne_zero ht
  rw [normalizedCoeff, pullCoeff_smul, pullCoeff_inverse, smul_smul]
  congr 1
  change (radiusSq (trace c) ^ 2)⁻¹ * radiusSq (trace c) ^ 3 = radiusSq (trace c)
  field_simp

theorem eq_Q_of_normalizedCoeff (c : Coeff) (ht : trace c ≠ 0)
    (hn : normalizedCoeff c = ![1, 0, 0, 0]) : c = Q (trace c) := by
  have hi := inverse_normalizedCoeff c ht
  rw [hn] at hi
  have hr := radiusSq_ne_zero ht
  ext i
  have he := congrFun hi i
  fin_cases i <;> simp only [pullCoeff, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    Matrix.cons_val_zero, one_mul, Matrix.cons_val_one, mul_zero, zero_mul, mul_neg,
    neg_zero, add_zero, Matrix.cons_val, even_two, Even.neg_pow, neg_mul, neg_neg,
    sub_neg_eq_add, sub_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
    smul_eq_mul, Q] at he ⊢ <;>
    apply (eq_div_iff hr).mpr <;> nlinarith only [he]

theorem eq_R_of_normalizedCoeff (c : Coeff) (ht : trace c ≠ 0)
    (hn : normalizedCoeff c = ![0, 0, 1, 0]) : c = R (trace c) := by
  have hi := inverse_normalizedCoeff c ht
  rw [hn] at hi
  have hr := radiusSq_ne_zero ht
  ext i
  have he := congrFun hi i
  fin_cases i <;> simp [pullCoeff, R, Q] at he ⊢ <;>
    field_simp [hr] <;> simp only [radiusSq] at he ⊢ <;> nlinarith only [he]

/-- Complete pointwise classification: a nonzero kernel at a nonzero cubic
forces one of the two exceptional graphs. -/
theorem exceptional_of_kernel (c : Coeff) (z : DerivativeArray)
    (hc : c ≠ 0) (hz : z ≠ 0)
    (h : Algebra.Kernel (c 0) (c 1) (c 2) (c 3) z) :
    trace c ≠ 0 ∧ (c = Q (trace c) ∨ c = R (trace c)) := by
  have ht : trace c ≠ 0 := by
    intro ht
    have hs := congrArg (fun v : E => v 0) ht
    have ht' := congrArg (fun v : E => v 1) ht
    simp only [Fin.isValue, trace, vec_zero, PiLp.zero_apply, vec_one] at hs ht'
    have h2 : c 2 = -c 0 := by linarith only [hs]
    have h3 : c 3 = -c 1 := by linarith only [ht']
    have hab : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra hh
      push Not at hh
      apply hc
      ext i
      fin_cases i <;> simp [hh.1, hh.2, h2, h3]
    rw [h2, h3] at h
    exact hz (Algebra.tracefree_injective (c 0) (c 1) z h hab)
  refine ⟨ht, ?_⟩
  let z' := pullDerivative (trace c 0) (trace c 1) z
  have hz' : z' ≠ 0 := pullDerivative_ne_zero _ _ z (radiusSq_ne_zero ht) hz
  have hn := kernel_smul_coeff ((radiusSq (trace c) ^ 2)⁻¹) _ _
    (kernel_pull (trace c 0) (trace c 1) c z h)
  change Algebra.Kernel (normalizedCoeff c 0) (normalizedCoeff c 1)
    (normalizedCoeff c 2) (normalizedCoeff c 3) z' at hn
  obtain ⟨ht0, ht1⟩ := normalizedCoeff_trace c ht
  have h2 : normalizedCoeff c 2 = 1 - normalizedCoeff c 0 := by linarith only [ht0]
  have h3 : normalizedCoeff c 3 = -normalizedCoeff c 1 := by linarith only [ht1]
  rw [h2, h3] at hn
  obtain ⟨hb, ha|ha⟩ := Algebra.normalized_classification _ _ z' hn hz'
  · right
    apply eq_R_of_normalizedCoeff c ht
    ext i
    fin_cases i <;> simp [ha, hb, h2, h3]
  · left
    apply eq_Q_of_normalizedCoeff c ht
    ext i
    fin_cases i <;> simp [ha, hb, h2, h3]

end PlanarMidpoint
