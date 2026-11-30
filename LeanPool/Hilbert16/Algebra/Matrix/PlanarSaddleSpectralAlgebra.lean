/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Spectral algebra of a real planar saddle

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Section 2.4,
proof of `lem:dulac`, lines 265–267; `coord/PROOF_ROUTE.md`, Section 2, item 4.
This is the elementary algebra behind the local smooth eigenframe preparation,
expanded in DAG node `G09A1A_PlanarSaddleSpectralAlgebra`. The manuscript invokes
invariant manifolds; it does not state these algebraic identities separately.

The stable eigenvalue is `-mu` and the unstable eigenvalue is `lam`. No symmetry,
orthogonality, normalization of eigenvectors, or nonresonance is assumed.
-/

@[expose] public section

namespace Matrix

/-- Explicit rates, spectral projectors, and the converse saddle criterion in dimension two.

Source: the eigenframe preparation for Section 2.4, proof of `lem:dulac`, lines 265–267,
as expanded in `G09A1A_PlanarSaddleSpectralAlgebra` and `coord/PROOF_ROUTE.md`, Section 2,
item 4. This is an algebraic expansion of an omitted preparatory step, not a claim
that these formulas are printed in the manuscript.

Proof:
1. Write `A = [[a,b],[c,e]]`. By `Matrix.det_fin_two`, `delta = a*e-b*c`, and
   `T = a+e`. Entrywise multiplication gives `A^2 - T • A + delta • 1 = 0`:
   the diagonal entries are `a^2+b*c-(a+e)*a+a*e-b*c = 0` and
   `c*b+e^2-(a+e)*e+a*e-b*c = 0`, and the off-diagonal entries cancel as well.
   This identity needs no determinant sign assumption.
2. If `delta < 0`, then `d = T^2-4*delta > T^2 ≥ 0`. Put `r = sqrt d`.
   `Real.sqrt_nonneg` and `Real.sq_sqrt` give `r ≥ 0` and `r^2 = d`.
   Hence `r > |T|`: the opposite inequality would imply `r^2 ≤ T^2`.
   Both displayed rates are positive. Expanding their formulas gives
   `lam-mu = T`, `mu+lam = r > 0`, and `mu*lam = -delta`.
3. Substitute these identities in step 1 to obtain
   `(A + mu • 1) * (A - lam • 1) = 0`. The reverse product also vanishes,
   since the two factors are polynomials in `A`. With `h = mu+lam > 0`, direct
   addition gives `Ps+Pu = 1`. The two cross products are `-h⁻²` times the
   vanishing factorizations. Multiplying `Ps+Pu = 1` by either projector now
   gives idempotence. The same factorizations give `A*Ps = -mu • Ps` and
   `A*Pu = lam • Pu`.
4. For `A*s = -mu • s`, the definition gives
   `Ps*s = h⁻¹ • (lam • s - A*s) = s`; the unstable calculation is identical.
   These statements include the zero vector. For any nonzero eigenvector `v`
   with eigenvalue `rho`, applying step 1 to `v` gives
   `(rho^2-T*rho+delta) • v = 0`. A nonzero coordinate of `v` forces the scalar
   to vanish, so `(rho+mu)*(rho-lam) = 0`. If `rho = -alpha < 0`, the second
   factor is strictly negative, giving `alpha = mu`. If `rho = beta > 0`,
   the first factor is strictly positive, giving `beta = lam`.
5. Conversely, suppose `s,u` are nonzero with eigenvalues `-alpha,beta` and
   `alpha,beta > 0`. Applying the unconditional identity in step 1 gives
   `alpha^2+T*alpha+delta = 0` and `beta^2-T*beta+delta = 0`. Subtraction yields
   `(alpha+beta)*(alpha-beta+T) = 0`, hence `T = beta-alpha` and
   `delta = -alpha*beta < 0`. For a relation `x • s + y • u = 0`, applying
   `A - beta • 1` gives `(-(alpha+beta)*x) • s = 0`. Thus `x = 0`, then
   `y = 0`, proving linear independence. The determinant criterion for two
   columns gives the asserted nonzero determinant of their frame matrix.

Edge cases: `diag(-2,1)` has rates `2,1`; `diag(-1,1)` permits equal positive
rates and zero trace. For `A = [[-2,b],[0,1]]`, the projectors are
`[[1,-b/3],[0,0]]` and `[[0,b/3],[0,1]]`, so orthogonality is not required.
The converse has no determinant hypothesis. Zero vectors are excluded precisely
in its hypotheses and in the uniqueness clauses; no assertion with a negative
determinant premise applies to a matrix with zero or positive determinant. -/
theorem planar_saddle_spectral_algebra (A : Matrix (Fin 2) (Fin 2) ℝ) :
    let T := A.trace
    let delta := A.det
    let d := T ^ 2 - 4 * delta
    let mu := (Real.sqrt d - T) / 2
    let lam := (Real.sqrt d + T) / 2
    let Ps := (mu + lam)⁻¹ • (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)
    let Pu := (mu + lam)⁻¹ • (A + mu • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (delta < 0 →
      0 < d ∧ 0 < mu ∧ 0 < lam ∧
      T = lam - mu ∧ delta = -mu * lam ∧
      (A + mu • 1) * (A - lam • 1) = 0 ∧
      Ps + Pu = 1 ∧ Ps * Pu = 0 ∧ Pu * Ps = 0 ∧
      Ps * Ps = Ps ∧ Pu * Pu = Pu ∧ A * Ps = (-mu) • Ps ∧ A * Pu = lam • Pu ∧
      (∀ s : Fin 2 → ℝ, A.mulVec s = (-mu) • s → Ps.mulVec s = s) ∧
      (∀ u : Fin 2 → ℝ, A.mulVec u = lam • u → Pu.mulVec u = u) ∧
      (∀ (alpha : ℝ) (s : Fin 2 → ℝ),
        0 < alpha → s ≠ 0 → A.mulVec s = (-alpha) • s → alpha = mu) ∧
      (∀ (beta : ℝ) (u : Fin 2 → ℝ),
        0 < beta → u ≠ 0 → A.mulVec u = beta • u → beta = lam)) ∧
    (∀ (alpha beta : ℝ) (s u : Fin 2 → ℝ),
      0 < alpha → 0 < beta → s ≠ 0 → u ≠ 0 →
      A.mulVec s = (-alpha) • s → A.mulVec u = beta • u →
        LinearIndependent ℝ ![s, u] ∧
        (!![s 0, u 0; s 1, u 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ∧
        delta = -alpha * beta ∧ delta < 0) := by
  dsimp only
  let T := A.trace
  let delta := A.det
  let d := T ^ 2 - 4 * delta
  let mu := (Real.sqrt d - T) / 2
  let lam := (Real.sqrt d + T) / 2
  let Ps := (mu + lam)⁻¹ • (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A)
  let Pu := (mu + lam)⁻¹ • (A + mu • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  change (_ → _) ∧ _
  -- Specialize the matrix kernel determinant criterion to each eigenvector of A.
  have hpoly (r : ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0)
      (he : A.mulVec v = r • v) : r ^ 2 - T * r + delta = 0 := by
    have hk : (A - r • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec v = 0 := by
      simp [sub_mulVec, smul_mulVec, he]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      apply hv
      ext i
      simpa using not_exists.mp h i
    have hz := det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hk
      (mem_nonZeroDivisors_of_ne_zero hi)
    simp [det_fin_two] at hz
    dsimp [T, delta]
    simp only [trace, Fin.sum_univ_two, diag_apply, det_fin_two]
    nlinarith [hz]
  constructor
  · intro hdet
    change delta < 0 at hdet
    have hd : 0 < d := by dsimp [d]; nlinarith [sq_nonneg T]
    have hsqrt := Real.sq_sqrt hd.le
    have hsqrt0 := Real.sqrt_nonneg d
    have hminus : T < Real.sqrt d := by
      dsimp [d] at hsqrt
      nlinarith
    have hplus : -T < Real.sqrt d := by
      dsimp [d] at hsqrt
      nlinarith
    have hmu : 0 < mu := by dsimp [mu]; linarith
    have hlam : 0 < lam := by dsimp [lam]; linarith
    have hsum0 : mu + lam ≠ 0 := ne_of_gt (add_pos hmu hlam)
    have ht : T = lam - mu := by dsimp [mu, lam]; ring
    have hdelta : delta = -mu * lam := by
      dsimp [mu, lam]
      dsimp [d] at hsqrt
      nlinarith [hsqrt]
    have hchar := aeval_self_charpoly A
    rw [charpoly_fin_two] at hchar
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hchar
    change A ^ 2 - T • A + delta • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 at hchar
    have hf : (A + mu • 1) * (A - lam • 1) = 0 := by
      calc
        _ = A ^ 2 - T • A + delta • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [ht, hdelta]
          simp only [add_mul, mul_sub, Matrix.mul_smul, smul_mul,
            one_mul, mul_one, smul_smul, pow_two, sub_smul, neg_mul, neg_smul]
          module
        _ = 0 := hchar
    have hfr : (A - lam • 1) * (A + mu • 1) = 0 := by
      calc
        _ = (A + mu • 1) * (A - lam • 1) := by
          simp only [add_mul, mul_sub, sub_mul, mul_add, Matrix.mul_smul, smul_mul,
            one_mul, mul_one, smul_smul]
          module
        _ = 0 := hf
    have hneg : lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A = -(A - lam • 1) := by
      abel
    have hsum : Ps + Pu = 1 := by
      calc
        _ = (mu + lam)⁻¹ • ((mu + lam) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
          dsimp [Ps, Pu]
          module
        _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hsum0, one_smul]
    have hups : Pu * Ps = 0 := by
      dsimp [Pu, Ps]
      rw [hneg]
      simp only [smul_mul, Matrix.mul_smul, mul_neg, hf, neg_zero, smul_zero]
    have hss : Ps * Ps = Ps := by
      calc
        _ = (Ps + Pu) * Ps := by rw [add_mul, hups, add_zero]
        _ = Ps := by rw [hsum, one_mul]
    have hsu : Ps * Pu = 0 := by
      have hu : Pu = 1 - Ps := eq_sub_of_add_eq' hsum
      rw [hu, mul_sub, mul_one, hss, sub_self]
    have huu : Pu * Pu = Pu := by
      calc
        _ = Pu * (Ps + Pu) := by rw [mul_add, hups, zero_add]
        _ = Pu := by rw [hsum, mul_one]
    have has : A * Ps = (-mu) • Ps := by
      have hz : (A + mu • 1) * Ps = 0 := by
        dsimp [Ps]
        rw [hneg]
        simp only [Matrix.mul_smul, mul_neg, hf, neg_zero, smul_zero]
      simp only [add_mul, smul_mul, one_mul] at hz
      simpa only [neg_smul] using eq_neg_of_add_eq_zero_left hz
    have hau : A * Pu = lam • Pu := by
      have hz : (A - lam • 1) * Pu = 0 := by
        dsimp [Pu]
        simp only [Matrix.mul_smul, hfr, smul_zero]
      simpa only [sub_mul, smul_mul, one_mul, sub_eq_zero] using hz
    refine ⟨hd, hmu, hlam, ht, hdelta, hf, hsum, hsu, hups, hss, huu, has, hau,
      ?_, ?_, ?_, ?_⟩
    · intro s he
      change A.mulVec s = (-mu) • s at he
      change Ps.mulVec s = s
      dsimp [Ps]
      rw [smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec, he]
      have hv : lam • s - (-mu) • s = (mu + lam) • s := by module
      rw [hv, smul_smul, inv_mul_cancel₀ hsum0, one_smul]
    · intro u he
      change A.mulVec u = lam • u at he
      change Pu.mulVec u = u
      dsimp [Pu]
      rw [smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, he]
      have hv : lam • u + mu • u = (mu + lam) • u := by module
      rw [hv, smul_smul, inv_mul_cancel₀ hsum0, one_smul]
    · intro alpha s ha hs he
      change alpha = mu
      have hp := hpoly (-alpha) s hs he
      have hz : (mu - alpha) * (-alpha - lam) = 0 := by
        rw [ht, hdelta] at hp
        nlinarith [hp]
      rcases mul_eq_zero.mp hz with h | h
      · linarith
      · linarith
    · intro beta u hb hu he
      change beta = lam
      have hp := hpoly beta u hu he
      have hz : (beta + mu) * (beta - lam) = 0 := by
        rw [ht, hdelta] at hp
        nlinarith [hp]
      rcases mul_eq_zero.mp hz with h | h
      · linarith
      · linarith
  · intro alpha beta s u ha hb hs hu hes heu
    have hps := hpoly (-alpha) s hs hes
    have hpu := hpoly beta u hu heu
    have ht : T = beta - alpha := by
      have hz : (alpha + beta) * (alpha - beta + T) = 0 := by
        nlinarith [hps, hpu]
      have h := (mul_eq_zero.mp hz).resolve_left (ne_of_gt (add_pos ha hb))
      linarith
    have hdelta : delta = -alpha * beta := by rw [ht] at hpu; nlinarith
    have hli : LinearIndependent ℝ ![s, u] := by
      apply linearIndependent_fin2.mpr
      refine ⟨hu, ?_⟩
      intro c hc
      change c • u = s at hc
      have he := congrArg A.mulVec hc
      rw [mulVec_smul, heu, hes, ← hc] at he
      have hz : (c * (alpha + beta)) • u = 0 := by
        calc
          _ = c • (beta • u) - (-alpha) • (c • u) := by module
          _ = 0 := sub_eq_zero.mpr he
      have hc0 : c = 0 := by
        have h := (smul_eq_zero.mp hz).resolve_right hu
        exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (add_pos ha hb))
      exact hs (by simpa [hc0] using hc.symm)
    have hframe : (!![s 0, u 0; s 1, u 1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
      apply IsUnit.ne_zero
      apply (isUnit_iff_isUnit_det _).mp
      apply linearIndependent_col_iff_isUnit.mp
      convert hli using 1
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    exact ⟨hli, hframe, hdelta, by change delta < 0; rw [hdelta]; nlinarith [mul_pos ha hb]⟩

end Matrix
