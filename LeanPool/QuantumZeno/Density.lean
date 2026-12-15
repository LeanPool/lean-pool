/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import LeanPool.QuantumZeno.Matrix
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Density matrices

The physical reading of `tendsto_survival_mixed` and `tendsto_zeno_state`. Those theorems hold
for any `ρ` with `PρP = ρ` and `tr ρ = 1`, and then `tr(Vₙ ρ Vₙᴴ)` is only a complex number. For
a density matrix (`ρ` positive semidefinite) it is a probability: a real number in `[0, 1]` for
every `n` (`tendsto_survival_density`). Each `Vₙ ρ Vₙᴴ` is positive semidefinite, and the limit
`U_Z(t) ρ U_Z(t)ᴴ` is a density matrix (`tendsto_zeno_state_density`). Where the trace is
positive, as for all large `n`, `Vₙ ρ Vₙᴴ / tr(Vₙ ρ Vₙᴴ)` is the state after the measurements.

The bound `tr(Vₙ ρ Vₙᴴ) ≤ 1` comes from `‖Vₙ x‖ ≤ ‖x‖`: an orthogonal projection does not
increase the norm, and `U(s)` preserves it. Then write `ρ = ∑ₖ vₖ vₖᴴ`.
-/

@[expose] public section

open Filter Topology Matrix
open scoped ComplexOrder

namespace Zeno

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- An orthogonal projection does not increase `∑ᵢ ‖xᵢ‖²`. -/
theorem sum_norm_sq_proj_mulVec_le (P : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (x : ι → ℂ) :
    ∑ i, ‖(P *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
  classical
  have hQ : (1 - P).IsHermitian := isHermitian_one.sub hP
  have hQQ : IsIdempotentElem (1 - P) := hPP.one_sub
  have key : ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ)
      = ((∑ i, ‖(P *ᵥ x) i‖ ^ 2 + ∑ i, ‖((1 - P) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, sum_norm_sq_eq, sum_norm_sq_eq, sum_norm_sq_eq, star_mulVec,
      star_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hP.eq,
      hQ.eq, hPP.eq, hQQ.eq, ← dotProduct_add, ← add_mulVec, add_sub_cancel, one_mulVec]
  rw [Complex.ofReal_injective key]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)

/-- `Vₙ = (P U(s) P)ⁿ` does not increase `∑ᵢ ‖xᵢ‖²`. -/
theorem sum_norm_sq_zeno_mulVec_le (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (s : ℝ) (n : ℕ) (x : ι → ℂ) :
    ∑ i, ‖((P * evol H s * P) ^ n *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mulVec_mulVec]
    refine (ih _).trans ?_
    have hsplit : (P * evol H s * P) *ᵥ x = P *ᵥ (evol H s *ᵥ (P *ᵥ x)) := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hsplit]
    refine (sum_norm_sq_proj_mulVec_le P hP hPP _).trans ?_
    rw [sum_norm_sq_evol_mulVec H hH]
    exact sum_norm_sq_proj_mulVec_le P hP hPP x

omit [DecidableEq ι] in
/-- `tr(V v vᴴ Vᴴ) = ∑ᵢ ‖(V v)ᵢ‖²`. -/
theorem trace_conj_vecMulVec (V : Matrix ι ι ℂ) (v : ι → ℂ) :
    (V * vecMulVec v (star v) * Vᴴ).trace = ((∑ i, ‖(V *ᵥ v) i‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_vecMulVec, dotProduct_comm,
    sum_norm_sq_eq]

omit [DecidableEq ι] in
/-- If `V` does not increase `∑ᵢ ‖xᵢ‖²`, then for `ρ` positive semidefinite
`0 ≤ tr(V ρ Vᴴ) ≤ tr ρ`. -/
theorem trace_conj_nonneg_le (V : Matrix ι ι ℂ)
    (hV : ∀ x : ι → ℂ, ∑ i, ‖(V *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2) (ρ : Matrix ι ι ℂ)
    (hρ0 : ρ.PosSemidef) :
    0 ≤ (V * ρ * Vᴴ).trace ∧ (V * ρ * Vᴴ).trace ≤ ρ.trace := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hρ0
  have h1 : (V * (∑ k, vecMulVec (v k) (star (v k))) * Vᴴ).trace
      = ((∑ k, ∑ i, ‖(V *ᵥ v k) i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, trace_sum, trace_conj_vecMulVec,
      Complex.ofReal_sum]
  have h2 : (∑ k, vecMulVec (v k) (star (v k))).trace = ((∑ k, ∑ i, ‖v k i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [trace_sum, trace_vecMulVec, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_comm, ← sum_norm_sq_eq, Complex.ofReal_sum]
  rw [h1, h2]
  exact ⟨Complex.zero_le_real.mpr (by positivity),
    Complex.real_le_real.mpr (Finset.sum_le_sum fun k _ => hV (v k))⟩

/-- **Survival for a density matrix** (Facchi–Pascazio eqs. (28) and (33)): for a density matrix
`ρ` supported in the range of an orthogonal projection `P`, the probability `tr(Vₙ ρ Vₙᴴ)` of
finding the system in the range of `P` at all `n` measurements is a real number in `[0, 1]`, and
it tends to `1`. -/
theorem tendsto_survival_density (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ0 : ρ.PosSemidef)
    (hρ : P * ρ * P = ρ) (htr : ρ.trace = 1) (t : ℝ) :
    (∀ n : ℕ, 0 ≤ ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace ∧
        ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace ≤ 1) ∧
      Tendsto (fun n : ℕ =>
          ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace)
        atTop (𝓝 1) := by
  refine ⟨fun n => ?_, tendsto_survival_mixed P H hP hPP hH ρ hρ htr t⟩
  have h := trace_conj_nonneg_le _ (sum_norm_sq_zeno_mulVec_le P H hP hPP hH (t / n) n) ρ hρ0
  rwa [htr] at h

/-- **The state after Zeno dynamics, for a density matrix** (Facchi–Pascazio eqs. (27) and (32)):
for a density matrix `ρ` supported in the range of an orthogonal projection `P`, each
unnormalized state `Vₙ ρ Vₙᴴ` is positive semidefinite, the limit `U_Z(t) ρ U_Z(t)ᴴ`,
`U_Z(t) = e^{−it PHP}`, is a density matrix, and `Vₙ ρ Vₙᴴ / tr(Vₙ ρ Vₙᴴ)` tends to it. That
quotient is the state after the `n` measurements when its trace is positive, as it is for all
large `n`. When the trace is `0` the outcome has probability `0` and there is no state after it;
Lean's convention `0⁻¹ = 0` then makes the quotient `0`. -/
theorem tendsto_zeno_state_density (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ0 : ρ.PosSemidef)
    (hρ : P * ρ * P = ρ) (htr : ρ.trace = 1) (t : ℝ) :
    (∀ n : ℕ, ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).PosSemidef) ∧
      (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ).PosSemidef ∧
      (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ).trace = 1 ∧
      Tendsto (fun n : ℕ =>
          ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace⁻¹ •
            ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ))
        atTop (𝓝 (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ)) := by
  have hPHP : (P * H * P).IsHermitian := by
    simp [IsHermitian, Matrix.conjTranspose_mul, hP.eq, hH.eq, Matrix.mul_assoc]
  refine ⟨fun n => hρ0.mul_mul_conjTranspose_same _, hρ0.mul_mul_conjTranspose_same _, ?_,
    tendsto_zeno_state P H hP hPP hH ρ hρ htr t⟩
  rw [trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_evol_mul_evol _ hPHP, Matrix.one_mul, htr]

end Zeno
