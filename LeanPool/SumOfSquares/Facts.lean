/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.PseudoExpectation

/-!
# Basic facts about pseudo-expectations

* `SoS.PseudoExpectation.sq_apply_mul_le`: the Cauchy–Schwarz inequality
  `𝔼[f g]² ≤ 𝔼[f f] 𝔼[g g]` for `f`, `g` of degree at most `ℓ / 2`.
* `SoS.PseudoExpectation.reweight`: reweighting by a sum of squares `p` of degree at most
  `t ≤ ℓ` with `𝔼 p ≠ 0`, `f ↦ 𝔼[p f] / 𝔼[p]`, a pseudo-expectation of degree `ℓ - t` that still
  satisfies every system `𝔼` satisfies (`SoS.PseudoExpectation.Satisfies.reweight`).
* `SoS.PseudoExpectation.subst`: substitution, `f ↦ 𝔼 f(φ)` for polynomials `φ j` of degree at
  most `e`, a pseudo-expectation of every degree `ℓ'` with `e ℓ' ≤ ℓ`.

## References

* [A. Bakshi and P. K. Kothari, *Outlier-robust clustering of non-spherical mixtures*][BK20]
* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
* [B. Barak, J. A. Kelner, and D. Steurer, *Dictionary learning and tensor decomposition via the
  sum-of-squares method*][BKS15]
* [B. Barak, P. K. Kothari, and D. Steurer, *Quantum entanglement, sum of squares, and the log rank
  conjecture*][BKS17]
-/

@[expose] public section

namespace SoS

namespace PseudoExpectation

open MvPolynomial

variable {σ : Type*} {ℓ : ℕ} (E : PseudoExpectation σ ℓ)

/-- **The Cauchy–Schwarz inequality** for pseudo-expectations: `𝔼[f g]² ≤ 𝔼[f f] 𝔼[g g]` for
`f`, `g` of degree at most `ℓ / 2`.

Known; for pseudo-expectations in [BBHKSZ12, Lemma 3.5]. -/
theorem sq_apply_mul_le {f g : MvPolynomial σ ℝ} (hf : 2 * f.totalDegree ≤ ℓ)
    (hg : 2 * g.totalDegree ≤ ℓ) : E (f * g) ^ 2 ≤ E (f * f) * E (g * g) :=
  E.isPosSemidef.sq_apply_mul_le hf hg

/-- A sum of squares `p` of degree at most `ℓ` with `𝔼 p ≠ 0` has `𝔼 p > 0`.

No SoS source found; for `𝔼 p > 0`, `𝔼` is nonnegative on the sums of squares of degree at most
`ℓ`. -/
theorem pos_of_isSumSq {p : MvPolynomial σ ℝ} (hp : IsSumSq p) (hdeg : p.totalDegree ≤ ℓ)
    (hE : E p ≠ 0) : 0 < E p :=
  (E.nonneg_of_isSumSq hp hdeg).lt_of_ne' hE

/-- **Reweighting**: for a sum of squares `p` of degree at most `t ≤ ℓ` with `𝔼 p ≠ 0`, the
functional `f ↦ 𝔼[p f] / 𝔼[p]` is a pseudo-expectation of degree `ℓ - t`. -/
noncomputable def reweight (t : ℕ) (p : MvPolynomial σ ℝ) (hp : IsSumSq p)
    (hdeg : p.totalDegree ≤ t) (htℓ : t ≤ ℓ) (hE : E p ≠ 0) : PseudoExpectation σ (ℓ - t) where
  toLinearMap := (E p)⁻¹ • (E.toLinearMap ∘ₗ LinearMap.mulLeft ℝ p)
  map_one' := by
    change (E p)⁻¹ * E (p * 1) = 1
    rw [mul_one, inv_mul_cancel₀ hE]
  isPosSemidef := (E.isPosSemidef.comp_mulLeft hp hdeg (by omega)).smul
    (inv_nonneg.2 (E.pos_of_isSumSq hp (hdeg.trans htℓ) hE).le)

@[simp] theorem reweight_apply (t : ℕ) (p : MvPolynomial σ ℝ) (hp : IsSumSq p)
    (hdeg : p.totalDegree ≤ t) (htℓ : t ≤ ℓ) (hE : E p ≠ 0) (f : MvPolynomial σ ℝ) :
    E.reweight t p hp hdeg htℓ hE f = E (p * f) / E p := by
  change (E p)⁻¹ * E (p * f) = _
  rw [div_eq_inv_mul]

variable {E}

/-- The reweighting still satisfies every system that `𝔼` satisfies.

Extends [BKS15, Lemma 3.2] (the reweighting is a pseudo-expectation of degree `ℓ - deg p`, for
`deg p < ℓ`), [BKS17, §3, after Definition 3.1], and [BK20, Fact 3.13] (both state without proof
that it satisfies the systems that `𝔼` satisfies, the first for single constraints): a proof
that it does. -/
theorem Satisfies.reweight {t : ℕ} {p : MvPolynomial σ ℝ} {hp : IsSumSq p}
    {hdeg : p.totalDegree ≤ t} {htℓ : t ≤ ℓ} {hE : E p ≠ 0} {A : System σ}
    (hA : E.Satisfies A) : (E.reweight t p hp hdeg htℓ hE).Satisfies A := by
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · rw [reweight_apply, ← mul_assoc]
    refine div_nonneg (hA.1 S hS (p * s) (hp.mul hs) ?_)
      (E.pos_of_isSumSq hp (hdeg.trans htℓ) hE).le
    have := totalDegree_mul p s
    omega
  · rw [reweight_apply, ← mul_assoc, hA.2 h hh (p * r) ?_, zero_div]
    have := totalDegree_mul p r
    omega

/-! ### Substitution -/

section Subst

variable {τ : Type*} (E)

/-- **Substitution**: for polynomials `φ j` in `x` of degree at most `e`, the functional
`f ↦ 𝔼 f(φ)` on polynomials in the indeterminates `τ` is a pseudo-expectation of every degree `ℓ'`
with `e ℓ' ≤ ℓ`. -/
noncomputable def subst (φ : τ → MvPolynomial σ ℝ) {e ℓ' : ℕ} (hφ : ∀ j, (φ j).totalDegree ≤ e)
    (hℓ : e * ℓ' ≤ ℓ) : PseudoExpectation τ ℓ' where
  toLinearMap := E.toLinearMap ∘ₗ (aeval φ).toLinearMap
  map_one' := by
    change E.toLinearMap (aeval φ 1) = 1
    rw [_root_.map_one]
    exact E.map_one'
  isPosSemidef g hg := by
    change 0 ≤ E.toLinearMap (aeval φ (g * g))
    rw [_root_.map_mul]
    refine E.isPosSemidef _ ?_
    have hdeg := MvPolynomial.totalDegree_aeval_le g fun i _ ↦ hφ i
    calc 2 * (aeval φ g).totalDegree ≤ 2 * g.totalDegree * e := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 2 hdeg
      _ ≤ ℓ' * e := Nat.mul_le_mul_right e hg
      _ ≤ ℓ := by
          rw [mul_comm]
          exact hℓ

@[simp] theorem subst_apply (φ : τ → MvPolynomial σ ℝ) {e ℓ' : ℕ}
    (hφ : ∀ j, (φ j).totalDegree ≤ e) (hℓ : e * ℓ' ≤ ℓ) (f : MvPolynomial τ ℝ) :
    E.subst φ hφ hℓ f = E (aeval φ f) :=
  rfl

end Subst

end PseudoExpectation

end SoS
