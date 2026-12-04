/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.QuantumZeno.Limit
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Algebra.Star.StarProjection

/-!
# Quantum Zeno dynamics for bounded operators

Facchi and Pascazio, *J. Phys. A* 41 (2008) 493001, Section 5, eqs. (76)–(81): for a bounded
self-adjoint Hamiltonian `H` on a Hilbert space `E` and an orthogonal projection `P`,

  `(P e^{−i(t/n)H} P)ⁿ → e^{−it PHP} P`,

uniformly for `t` in compact intervals. Here with the explicit bound
`2 (|t| ‖H‖)² e^{|t| ‖H‖} / n` (`norm_zeno_operator_sub_le`), from `norm_zeno_sub_le` in the
algebra `E →L[ℂ] E`, where an orthogonal projection has norm at most `1`. The theorems hold for
any bounded `H`; self-adjointness is not used.
-/

@[expose] public section

open NormedSpace Filter Topology

namespace Zeno

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]

omit [Nontrivial E] in
/-- An orthogonal projection has norm at most `1`: `‖P‖² = ‖P*P‖ = ‖P‖`. -/
theorem norm_le_one_of_isStarProjection {P : E →L[ℂ] E} (hP : IsStarProjection P) : ‖P‖ ≤ 1 := by
  have h : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← CStarRing.norm_star_mul_self, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  by_contra hlt
  have := not_le.mp hlt
  nlinarith

omit [CompleteSpace E] [Nontrivial E] in
/-- `−i(t/n) H = n⁻¹ • (−it H)`, with the real scalar acting through `ℂ`. -/
theorem smul_div_eq (H : E →L[ℂ] E) (t : ℝ) (n : ℕ) :
    (-((t / n : ℝ) : ℂ) * Complex.I) • H = (n : ℝ)⁻¹ • ((-(t : ℂ) * Complex.I) • H) := by
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- **Zeno dynamics for a bounded generator, with a rate** (Facchi–Pascazio Section 5, where `H`
is a bounded self-adjoint Hamiltonian): for an orthogonal projection `P` and any bounded `H` on a
nonzero complex Hilbert space,
`‖(P e^{−i(t/n)H} P)ⁿ − e^{−it PHP} P‖ ≤ 2 (|t| ‖H‖)² e^{|t| ‖H‖} / n` for `n ≥ 1`. -/
theorem norm_zeno_operator_sub_le (P H : E →L[ℂ] E) (hP : IsStarProjection P) (t : ℝ) (n : ℕ)
    (hn : 1 ≤ n) :
    ‖(P * exp ((-((t / n : ℝ) : ℂ) * Complex.I) • H) * P) ^ n
        - exp ((-(t : ℂ) * Complex.I) • (P * H * P)) * P‖
      ≤ 2 * (|t| * ‖H‖) ^ 2 * Real.exp (|t| * ‖H‖) / n := by
  have h := norm_zeno_sub_le P ((-(t : ℂ) * Complex.I) • H) hP.isIdempotentElem
    (norm_le_one_of_isStarProjection hP) n hn
  have hnorm : ‖(-(t : ℂ) * Complex.I) • H‖ = |t| * ‖H‖ := by
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rw [smul_div_eq]
  rw [mul_smul_comm, smul_mul_assoc, hnorm] at h
  exact h

/-- **Zeno dynamics for a bounded generator** (Facchi–Pascazio Section 5, eq. (81), where `H` is
self-adjoint): for an orthogonal projection `P` and any bounded `H`,
`(P e^{−i(t/n)H} P)ⁿ → e^{−it PHP} P`. -/
theorem tendsto_zeno_operator (P H : E →L[ℂ] E) (hP : IsStarProjection P) (t : ℝ) :
    Tendsto (fun n : ℕ => (P * exp ((-((t / n : ℝ) : ℂ) * Complex.I) • H) * P) ^ n) atTop
      (𝓝 (exp ((-(t : ℂ) * Complex.I) • (P * H * P)) * P)) := by
  have h := zeno_limit P ((-(t : ℂ) * Complex.I) • H) hP.isIdempotentElem
  simp_rw [smul_div_eq]
  rw [mul_smul_comm, smul_mul_assoc] at h
  exact h

end Zeno
