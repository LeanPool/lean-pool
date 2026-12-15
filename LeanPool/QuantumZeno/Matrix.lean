/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import LeanPool.QuantumZeno.Limit
public import LeanPool.QuantumZeno.Defs
public import Mathlib.Analysis.Matrix.Normed

/-!
# Quantum Zeno dynamics for matrices

Facchi and Pascazio, *J. Phys. A* 41 (2008) 493001, eqs. (27)–(33): for a projection `P` measured
`n` times during a time `t`, with the evolution `U(s) = e^{−isH}` in between,

  `(P U(t/n) P)ⁿ → e^{−it PHP} P`  (`zeno_dynamics`),

and a state `ψ` in the range of `P` is still found there after all `n` measurements with
probability tending to `1` (`tendsto_survival`). For any matrix `ρ` with `PρP = ρ` and
`tr ρ = 1`, positive or not, the trace `tr(Vₙ ρ Vₙᴴ)`, `Vₙ = (P U(t/n) P)ⁿ`, tends to `1`
(`tendsto_survival_mixed`, eqs. (28) and (33)), and `Vₙ ρ Vₙᴴ / tr(Vₙ ρ Vₙᴴ)` tends to
`e^{−it PHP} ρ e^{it PHP}` (`tendsto_zeno_state`, eqs. (27) and (32)). For a density matrix the
trace is the survival probability, and the quotient is the state after the measurements whenever
the trace is positive; that is `Zeno.Density`. In the rank-one case
`P = ψψ†` this is the quantum Zeno effect, eq. (8): `|⟨ψ, U(t/n) ψ⟩|^{2n} → 1` (`quantum_zeno`).

`zeno_dynamics` is `zeno_limit` with `A = −itH`, in `Matrix ι ι ℂ` normed by the `L∞` operator
norm. The norm is only a tool here: it induces the usual topology on matrices, and the statement
does not mention it.
-/

@[expose] public section

open NormedSpace Filter Topology Matrix

namespace Zeno

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem evol_div (H : Matrix ι ι ℂ) (t : ℝ) (n : ℕ) :
    evol H (t / n) = exp ((n : ℝ)⁻¹ • ((-(t : ℂ) * Complex.I) • H)) := by
  unfold evol
  congr 1
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

theorem evol_corner (P H : Matrix ι ι ℂ) (t : ℝ) :
    evol (P * H * P) t = exp (P * ((-(t : ℂ) * Complex.I) • H) * P) := by
  unfold evol
  rw [mul_smul_comm, smul_mul_assoc]

open scoped Matrix.Norms.Operator in
/-- **Quantum Zeno dynamics** (Facchi–Pascazio eqs. (27), (30), and (31)), as a product formula:
for any idempotent matrix `P` and any matrix `H`, `(P U(t/n) P)ⁿ → e^{−it PHP} P`.
The physical case is a Hermitian `H` and an orthogonal projection `P`. -/
theorem zeno_dynamics (P H : Matrix ι ι ℂ) (hP : IsIdempotentElem P) (t : ℝ) :
    Tendsto (fun n : ℕ => (P * evol H (t / n) * P) ^ n) atTop (𝓝 (evol (P * H * P) t * P)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact tendsto_const_nhds.congr fun n => Subsingleton.elim _ _
  simp_rw [evol_div, evol_corner]
  exact zeno_limit P ((-(t : ℂ) * Complex.I) • H) hP

omit [DecidableEq ι] in
/-- `∑ᵢ ‖vᵢ‖² = ⟨v, v⟩`. -/
theorem sum_norm_sq_eq (v : ι → ℂ) : ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']

/-- `U(s)` is unitary for Hermitian `H`: `U(s)ᴴ U(s) = 1`. -/
theorem conjTranspose_evol_mul_evol (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (s : ℝ) :
    (evol H s)ᴴ * evol H s = 1 := by
  unfold evol
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hH.eq,
    ← Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left _ |>.smul_right _)]
  have : star (-(s : ℂ) * Complex.I) + -(s : ℂ) * Complex.I = 0 := by
    simp
  rw [← add_smul, this, zero_smul, exp_zero]

/-- `U(s)` preserves `∑ᵢ ‖vᵢ‖²` for Hermitian `H`. -/
theorem sum_norm_sq_evol_mulVec (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (s : ℝ) (v : ι → ℂ) :
    ∑ i, ‖(evol H s *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [sum_norm_sq_eq, sum_norm_sq_eq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    conjTranspose_evol_mul_evol H hH, one_mulVec]

/-- **Survival in the measured subspace** (Facchi–Pascazio eqs. (27)–(33)): a unit vector `ψ` in
the range of an orthogonal projection `P` is found in the range of `P` at all `n` measurements
during a time `t` with probability `‖(P U(t/n) P)ⁿ ψ‖²`, and this tends to `1`. -/
theorem tendsto_survival (P H : Matrix ι ι ℂ) (hP : P.IsHermitian) (hPP : IsIdempotentElem P)
    (hH : H.IsHermitian) (ψ : ι → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hPψ : P *ᵥ ψ = ψ) (t : ℝ) :
    Tendsto (fun n : ℕ => ∑ i, ‖((P * evol H (t / n) * P) ^ n *ᵥ ψ) i‖ ^ 2) atTop (𝓝 1) := by
  have hc : Continuous fun M : Matrix ι ι ℂ => ∑ i, ‖(M *ᵥ ψ) i‖ ^ 2 := by
    fun_prop
  have h := (hc.tendsto _).comp (zeno_dynamics P H hPP t)
  have hPHP : (P * H * P).IsHermitian := by
    simp [IsHermitian, Matrix.conjTranspose_mul, hP.eq, hH.eq, Matrix.mul_assoc]
  have hlim : ∑ i, ‖((evol (P * H * P) t * P) *ᵥ ψ) i‖ ^ 2 = 1 := by
    rw [← mulVec_mulVec, hPψ, sum_norm_sq_evol_mulVec _ hPHP, hψ]
  rw [hlim] at h
  exact h

/-- The conjugated matrix `Vₙ ρ Vₙᴴ`, `Vₙ = (P U(t/n) P)ⁿ`, tends to `U_Z(t) ρ U_Z(t)ᴴ` with
`U_Z(t) = e^{−it PHP}`, when `PρP = ρ`. For a density matrix `ρ`, a Hermitian `H` and an
orthogonal projection `P` it is the unnormalized state after the `n` measurements. -/
theorem tendsto_zeno_conj (P H : Matrix ι ι ℂ) (hP : P.IsHermitian) (hPP : IsIdempotentElem P)
    (ρ : Matrix ι ι ℂ) (hρ : P * ρ * P = ρ) (t : ℝ) :
    Tendsto (fun n : ℕ => (P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ)
      atTop (𝓝 (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ)) := by
  have hc : Continuous fun M : Matrix ι ι ℂ => M * ρ * Mᴴ :=
    (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_conjTranspose
  have h := (hc.tendsto _).comp (zeno_dynamics P H hPP t)
  have hlim : evol (P * H * P) t * P * ρ * (evol (P * H * P) t * P)ᴴ
      = evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ := by
    rw [conjTranspose_mul, hP.eq,
      show evol (P * H * P) t * P * ρ * (P * (evol (P * H * P) t)ᴴ)
        = evol (P * H * P) t * (P * ρ * P) * (evol (P * H * P) t)ᴴ by
          simp only [Matrix.mul_assoc], hρ]
  rw [hlim] at h
  exact h

/-- **The survival trace, algebraic form** (Facchi–Pascazio eqs. (28) and (33)): for any matrix
`ρ` with `PρP = ρ` and `tr ρ = 1`, the trace `tr(Vₙ ρ Vₙᴴ)`, `Vₙ = (P U(t/n) P)ⁿ`, tends to
`tr(ρP) = 1`. No positivity is assumed, and without it the trace is not a probability: for
`ρ = diag(2, −1, 0)` it can be `−1`. For a density matrix it is the survival probability; see
`tendsto_survival_density`. -/
theorem tendsto_survival_mixed (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ : P * ρ * P = ρ)
    (htr : ρ.trace = 1) (t : ℝ) :
    Tendsto (fun n : ℕ =>
        ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace)
      atTop (𝓝 1) := by
  have h := (continuous_id.matrix_trace.tendsto _).comp (tendsto_zeno_conj P H hP hPP ρ hρ t)
  have hPHP : (P * H * P).IsHermitian := by
    simp [IsHermitian, Matrix.conjTranspose_mul, hP.eq, hH.eq, Matrix.mul_assoc]
  have hlim : (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ).trace = 1 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_evol_mul_evol _ hPHP, Matrix.one_mul,
      htr]
  simp only [id] at h
  rw [hlim] at h
  exact h

/-- **The normalized limit, algebraic form** (Facchi–Pascazio eqs. (27) and (32)): for any matrix
`ρ` with `PρP = ρ` and `tr ρ = 1`, `Vₙ ρ Vₙᴴ / tr(Vₙ ρ Vₙᴴ)` tends to `U_Z(t) ρ U_Z(t)ᴴ` with
`U_Z(t) = e^{−it PHP}`. Without positivity these matrices need not be states. For a density
matrix the quotient is the state after the `n` measurements whenever its trace is positive,
which holds for all large `n`; see `tendsto_zeno_state_density`. -/
theorem tendsto_zeno_state (P H : Matrix ι ι ℂ) (hP : P.IsHermitian) (hPP : IsIdempotentElem P)
    (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ : P * ρ * P = ρ) (htr : ρ.trace = 1) (t : ℝ) :
    Tendsto (fun n : ℕ =>
        ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace⁻¹ •
          ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ))
      atTop (𝓝 (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ)) := by
  have h := ((tendsto_survival_mixed P H hP hPP hH ρ hρ htr t).inv₀ one_ne_zero).smul
    (tendsto_zeno_conj P H hP hPP ρ hρ t)
  rw [inv_one, one_smul] at h
  exact h

omit [DecidableEq ι] in
/-- `ψψ†` applied to `v` is `⟨ψ, v⟩ ψ`. -/
theorem vecMulVec_star_mulVec (ψ v : ι → ℂ) :
    vecMulVec ψ (star ψ) *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
  ext i
  simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

/-- **The quantum Zeno effect** (Facchi–Pascazio eq. (8)): the probability that a system
prepared in the unit vector `ψ`, checked `n` times during a time `t`, is found in `ψ` at every
check is `|⟨ψ, U(t/n) ψ⟩|^{2n}`, and this tends to `1`. -/
theorem quantum_zeno (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ψ : ι → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (t : ℝ) :
    Tendsto (fun n : ℕ => ‖star ψ ⬝ᵥ (evol H (t / n) *ᵥ ψ)‖ ^ (2 * n)) atTop (𝓝 1) := by
  set P := vecMulVec ψ (star ψ) with hPdef
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by rw [← sum_norm_sq_eq, hψ]; simp
  have hP : P.IsHermitian := by
    ext i j
    simp [hPdef, vecMulVec_apply, mul_comm]
  have hPP : IsIdempotentElem P := by
    rw [IsIdempotentElem, hPdef, vecMulVec_mul_vecMulVec, hψψ, one_smul]
  have hPψ : P *ᵥ ψ = ψ := by rw [hPdef, vecMulVec_star_mulVec, hψψ, one_smul]
  have hpow : ∀ (U : Matrix ι ι ℂ) (n : ℕ),
      (P * U * P) ^ n *ᵥ ψ = (star ψ ⬝ᵥ (U *ᵥ ψ)) ^ n • ψ := by
    intro U n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, ← mulVec_mulVec, ← mulVec_mulVec, hPψ,
        hPdef, vecMulVec_star_mulVec, smul_smul, pow_succ, mul_comm]
  have h := tendsto_survival P H hP hPP hH ψ hψ hPψ t
  refine h.congr fun n => ?_
  rw [hpow]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, mul_pow, ← Finset.mul_sum, hψ,
    mul_one, ← pow_mul, mul_comm n 2]

end Zeno
