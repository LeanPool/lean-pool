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

public import LeanPool.SumOfSquares.Moments
public import LeanPool.SumOfSquares.System
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Pseudo-expectations and pseudo-distributions

A degree-`ℓ` *pseudo-expectation* `𝔼` is a linear functional on real polynomials with `𝔼 1 = 1` and
`𝔼 (f * f) ≥ 0` whenever `deg f ≤ ℓ / 2`, that is, a functional that is positive semidefinite in
degree `ℓ` (`SoS.IsPosSemidef`) and maps `1` to `1`. Only its values on polynomials of degree at
most `ℓ` carry meaning. It is a bundled linear map (`LinearMapClass`), so the lemmas `map_add`,
`map_sum`, … apply to it.

Work on algorithm design often uses instead a degree-`ℓ` *pseudo-distribution* (for example
Barak and Steurer's lecture notes *Proofs, beliefs, and algorithms through the lens of
sum-of-squares*): a finitely supported `D : ℝⁿ → ℝ` with `∑ₓ D(x) = 1` and `∑ₓ D(x) f(x)² ≥ 0`
whenever `deg f ≤ ℓ / 2`, whose pseudo-expectation is `𝔼_D f = ∑ₓ D(x) f(x)`. Both are defined here.
`PseudoDistribution.toPseudoExpectation` and `PseudoExpectation.exists_pseudoDistribution` show
that, for finitely many variables, they describe the same functionals on polynomials of degree at
most `ℓ`. The rest of the library uses pseudo-expectations.

* `SoS.PseudoExpectation σ ℓ`, `SoS.PseudoDistribution σ ℓ`.
* `SoS.PseudoExpectation.ofMoments y`: the pseudo-expectation with moments `y`, for `y 0 = 1` and a
  positive semidefinite moment matrix.
* `SoS.PseudoExpectation.Satisfies E A`: `𝔼` satisfies the system `A`: it is nonnegative on every
  sum of squares times a product of inequality constraints, and zero on every polynomial times an
  equality constraint, of degree at most `ℓ`.
* `SoS.PseudoExpectation.ApproxSatisfies E A η`: the same up to an error `η`, measured against the
  coefficient norms `‖·‖₂`, as the sum-of-squares algorithm guarantees.
* `SoS.PseudoExpectation.ofPoint ℓ y`: the evaluation at a point `y`; it satisfies every system
  whose constraints hold at `y` (`SoS.PseudoExpectation.satisfies_ofPoint`).
* `SoS.PseudoExpectation.uniform ℓ y`: the average of the evaluations at finitely many points `y a`
  (the uniform distribution on them when they are distinct); it
  satisfies every system whose constraints hold at all of them
  (`SoS.PseudoExpectation.satisfies_uniform`), and `𝔼 f ≤ ‖f‖₁` for points in `[-1, 1]^σ`
  (`SoS.PseudoExpectation.uniform_le_coeffNorm1`).
* Satisfaction implies approximate satisfaction with `η = 0`, approximate satisfaction is monotone
  in `η`, and both pass to smaller systems.

## References

* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
* [B. Barak and D. Steurer, *Proofs, beliefs, and algorithms through the lens of
  sum-of-squares*][BS16]
* [T. Ma, J. Shi, and D. Steurer, *Polynomial-time tensor decompositions with
  sum-of-squares*][MSS16]
-/

@[expose] public section

namespace SoS

open MvPolynomial

/-- A degree-`ℓ` pseudo-expectation on polynomials in the variables `σ`: a linear functional
`f ↦ 𝔼 f` with `𝔼 1 = 1` that is positive semidefinite in degree `ℓ`. -/
structure PseudoExpectation (σ : Type*) (ℓ : ℕ) extends MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  /-- `𝔼 1 = 1`. -/
  map_one' : toLinearMap 1 = 1
  /-- `𝔼` is positive semidefinite in degree `ℓ`: `𝔼 (f * f) ≥ 0` whenever `deg f ≤ ℓ / 2`. -/
  isPosSemidef : IsPosSemidef toLinearMap ℓ

namespace PseudoExpectation

variable {σ : Type*} {ℓ : ℕ}

instance : FunLike (PseudoExpectation σ ℓ) (MvPolynomial σ ℝ) ℝ where
  coe E := E.toFun
  coe_injective E E' h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := E
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := E'
    congr

instance : LinearMapClass (PseudoExpectation σ ℓ) ℝ (MvPolynomial σ ℝ) ℝ where
  map_add E := E.map_add'
  map_smulₛₗ E := E.map_smul'

@[ext] theorem ext {E E' : PseudoExpectation σ ℓ} (h : ∀ f, E f = E' f) : E = E' :=
  DFunLike.ext _ _ h

variable (E : PseudoExpectation σ ℓ)

@[simp] theorem coe_toLinearMap : ⇑E.toLinearMap = E := rfl

@[simp] theorem coe_mk (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (h₁ : Λ 1 = 1) (h₂ : IsPosSemidef Λ ℓ) :
    ⇑(⟨Λ, h₁, h₂⟩ : PseudoExpectation σ ℓ) = Λ :=
  rfl

@[simp] theorem map_one : E 1 = 1 := E.map_one'

@[simp] theorem map_C_mul (c : ℝ) (f : MvPolynomial σ ℝ) : E (C c * f) = c * E f := by
  rw [C_mul', map_smul, smul_eq_mul]

@[simp] theorem map_C (c : ℝ) : E (C c) = c := by
  rw [← mul_one (C c), map_C_mul, map_one, mul_one]

theorem map_mul_self_nonneg {f : MvPolynomial σ ℝ} (hf : 2 * f.totalDegree ≤ ℓ) :
    0 ≤ E (f * f) :=
  E.isPosSemidef f hf

/-- `𝔼 h ≥ 0` for every sum of squares `h` of degree at most `ℓ`. -/
theorem nonneg_of_isSumSq {h : MvPolynomial σ ℝ} (hh : IsSumSq h)
    (hdeg : h.totalDegree ≤ ℓ) : 0 ≤ E h :=
  E.isPosSemidef.nonneg_of_isSumSq hh hdeg

/-- A pseudo-expectation of degree `ℓ` is one of every lower degree. -/
def mono {ℓ' : ℕ} (h : ℓ' ≤ ℓ) : PseudoExpectation σ ℓ' where
  toLinearMap := E.toLinearMap
  map_one' := E.map_one'
  isPosSemidef := E.isPosSemidef.mono h

@[simp] theorem mono_apply {ℓ' : ℕ} (h : ℓ' ≤ ℓ) (f : MvPolynomial σ ℝ) : E.mono h f = E f := rfl

/-- The evaluation at a point `y`, a pseudo-expectation of every degree. -/
noncomputable def ofPoint (ℓ : ℕ) (y : σ → ℝ) : PseudoExpectation σ ℓ where
  toLinearMap := (aeval y).toLinearMap
  map_one' := by simp
  isPosSemidef f _ := by simp [mul_self_nonneg]

@[simp] theorem ofPoint_apply (y : σ → ℝ) (f : MvPolynomial σ ℝ) : ofPoint ℓ y f = eval y f := by
  change aeval y f = eval y f
  simp

section Uniform

variable {α : Type*} [Fintype α] [Nonempty α]

/-- The average `f ↦ |α|⁻¹ ∑ₐ f(y a)` of the evaluations at finitely many points `y a`, `a : α`
(the uniform distribution on them when they are distinct), a pseudo-expectation of every degree. -/
noncomputable def uniform (ℓ : ℕ) (y : α → σ → ℝ) : PseudoExpectation σ ℓ where
  toLinearMap := (Fintype.card α : ℝ)⁻¹ • ∑ a, (aeval (y a)).toLinearMap
  map_one' := by simp
  isPosSemidef f _ := by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply, map_mul,
      smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _)

theorem uniform_apply (y : α → σ → ℝ) (f : MvPolynomial σ ℝ) :
    uniform ℓ y f = (Fintype.card α : ℝ)⁻¹ * ∑ a, eval (y a) f := by
  change ((Fintype.card α : ℝ)⁻¹ • ∑ a, (aeval (y a)).toLinearMap) f = _
  simp

/-- `𝔼 f ≤ ‖f‖₁` for the average `𝔼` of the evaluations at points of `[-1, 1]^σ`.

No SoS source found; for the bound on values, every point `y` with coordinates in `[-1, 1]` has
`|f(y)| ≤ ‖f‖₁`, and the bound averages. -/
theorem uniform_le_coeffNorm1 {y : α → σ → ℝ} (hy : ∀ a i, |y a i| ≤ 1) (f : MvPolynomial σ ℝ) :
    uniform ℓ y f ≤ coeffNorm1 f := by
  have h : ∀ a, eval (y a) f ≤ coeffNorm1 f := fun a ↦ by
    have := abs_eval_le (p := f) (b := y a) le_rfl (hy a)
    rw [one_pow, mul_one] at this
    exact (le_abs_self _).trans this
  rw [uniform_apply]
  calc _ ≤ (Fintype.card α : ℝ)⁻¹ * ∑ _a : α, coeffNorm1 f := by
        gcongr with a
        exact h a
    _ = coeffNorm1 f := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

end Uniform

/-- The degree-`ℓ` pseudo-expectation with moments `y`: `𝔼 (xᵐ) = y m`. It needs `y 0 = 1` and a
positive semidefinite moment matrix. -/
noncomputable def ofMoments (y : (σ →₀ ℕ) → ℝ) (h0 : y 0 = 1) (hy : IsPosSemidef (riesz y) ℓ) :
    PseudoExpectation σ ℓ where
  toLinearMap := riesz y
  map_one' := by rw [← C_1, C_apply, riesz_monomial, h0, one_mul]
  isPosSemidef := hy

@[simp] theorem ofMoments_apply (y : (σ →₀ ℕ) → ℝ) (h0 : y 0 = 1) (hy : IsPosSemidef (riesz y) ℓ)
    (f : MvPolynomial σ ℝ) : ofMoments y h0 hy f = riesz y f := rfl

theorem ofMoments_apply_monomial (y : (σ →₀ ℕ) → ℝ) (h0 : y 0 = 1)
    (hy : IsPosSemidef (riesz y) ℓ) (m : σ →₀ ℕ) : ofMoments y h0 hy (monomial m 1) = y m := by
  simp

end PseudoExpectation

/-- A degree-`ℓ` pseudo-distribution: a finitely supported `D : ℝ^σ → ℝ` with `∑ₓ D(x) = 1` and
`∑ₓ D(x) f(x)² ≥ 0` whenever `deg f ≤ ℓ / 2`. -/
structure PseudoDistribution (σ : Type*) (ℓ : ℕ) where
  /-- The function `D`. -/
  mass : (σ → ℝ) →₀ ℝ
  /-- `∑ₓ D(x) = 1`. -/
  sum_mass : (mass.sum fun _ w ↦ w) = 1
  /-- `∑ₓ D(x) f(x)² ≥ 0` whenever `deg f ≤ ℓ / 2`. -/
  sum_mass_mul_sq_nonneg : ∀ f : MvPolynomial σ ℝ, 2 * f.totalDegree ≤ ℓ →
    0 ≤ mass.sum fun x w ↦ w * eval x f ^ 2

namespace PseudoDistribution

variable {σ : Type*} {ℓ : ℕ}

/-- The pseudo-expectation `𝔼_D f = ∑ₓ D(x) f(x)`. -/
noncomputable def expect (D : PseudoDistribution σ ℓ) (f : MvPolynomial σ ℝ) : ℝ :=
  D.mass.sum fun x w ↦ w * eval x f

/-- The pseudo-expectation of a pseudo-distribution. -/
noncomputable def toPseudoExpectation (D : PseudoDistribution σ ℓ) : PseudoExpectation σ ℓ where
  toLinearMap :=
    { toFun := D.expect
      map_add' f g := by
        simp [expect, Finsupp.sum, mul_add, Finset.sum_add_distrib]
      map_smul' c f := by
        simp [expect, Finsupp.sum, Finset.mul_sum, mul_left_comm] }
  map_one' := by simpa [expect] using D.sum_mass
  isPosSemidef f hf := by
    simpa [expect, sq] using D.sum_mass_mul_sq_nonneg f hf

@[simp] theorem toPseudoExpectation_apply (D : PseudoDistribution σ ℓ) (f : MvPolynomial σ ℝ) :
    D.toPseudoExpectation f = D.expect f := rfl

end PseudoDistribution

/-- For finitely many variables, every pseudo-expectation agrees, on polynomials of degree at most
`ℓ`, with the pseudo-expectation of a pseudo-distribution.

Known; on the polynomials of degree at most `ℓ`, a pseudo-expectation is a linear combination of
point evaluations by multivariate interpolation, as in [BS16, Lecture 5.2, proof of Theorem 8] and
[MSS16, Appendix B, proof of Theorem 3.3]. -/
theorem PseudoExpectation.exists_pseudoDistribution {σ : Type*} [Finite σ] {ℓ : ℕ}
    (E : PseudoExpectation σ ℓ) :
    ∃ D : PseudoDistribution σ ℓ, ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ ℓ → D.expect f = E f := by
  classical
  -- The monomials of degree at most `ℓ`; finitely many, since `σ` is finite.
  let T := monomialsLE σ ℓ
  -- The moment vector of a point `x`, and the pseudo-moments of `E`.
  let v : (σ → ℝ) → (T → ℝ) := fun x m ↦ eval x (monomial (m : σ →₀ ℕ) (1 : ℝ))
  let t : T → ℝ := fun m ↦ E (monomial (m : σ →₀ ℕ) 1)
  -- The moment vectors of points span everything: a functional vanishing on all of them is a
  -- polynomial vanishing everywhere, hence zero.
  have hspan : t ∈ Submodule.span ℝ (Set.range v) := by
    by_contra hnot
    obtain ⟨φ, hφt, hφp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hφv : ∀ x, φ (v x) = 0 := by
      intro x
      have hmem : φ (v x) ∈ (Submodule.span ℝ (Set.range v)).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, rfl⟩)
      rw [hφp] at hmem
      simpa using hmem
    let a : T → ℝ := fun m ↦ φ (Pi.single m 1)
    have hφ : ∀ w : T → ℝ, φ w = ∑ m, w m * a m := by
      intro w
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [_root_.map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show Pi.single m (w m) = w m • Pi.single m (1 : ℝ) by ext j; simp [Pi.single_apply],
        _root_.map_smul, smul_eq_mul]
    let P : MvPolynomial σ ℝ := ∑ m : T, C (a m) * monomial (m : σ →₀ ℕ) 1
    have hP : P = 0 := by
      have : Infinite ℝ := Infinite.of_injective ((↑) : ℕ → ℝ) Nat.cast_injective
      refine MvPolynomial.funext fun x ↦ ?_
      rw [_root_.map_zero, ← hφv x, hφ]
      simp [P, v, _root_.map_sum, mul_comm]
    have ha : ∀ m, a m = 0 := by
      intro m₀
      have hcoeff := congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff (m₀ : σ →₀ ℕ)) hP
      simp only [P] at hcoeff
      rw [coeff_sum, Finset.sum_eq_single m₀] at hcoeff
      · simpa [coeff_C_mul, coeff_monomial] using hcoeff
      · intro m _ hm
        rw [coeff_C_mul, coeff_monomial, ite_eq_right (fun h ↦ hm (Subtype.ext h.symm)), mul_zero]
      · simp
    exact hφt (by rw [hφ]; simp [ha])
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hspan
  -- `c` has the pseudo-moments of `E`.
  have hmom : ∀ m : σ →₀ ℕ, m.degree ≤ ℓ →
      (c.sum fun x w ↦ w * eval x (monomial m 1)) = E (monomial m 1) := by
    intro m hm
    have := congrFun hc ⟨m, mem_monomialsLE.2 hm⟩
    simpa [Finsupp.sum, Finset.sum_apply, v, t] using this
  -- So it agrees with `E` on every polynomial of degree at most `ℓ`.
  have hexp : ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ ℓ →
      (c.sum fun x w ↦ w * eval x f) = E f := by
    intro f hf
    have hmono : ∀ m ∈ f.support, monomial m (f.coeff m) = C (f.coeff m) * monomial m 1 := by
      intro m _
      rw [C_mul_monomial, mul_one]
    have hdeg : ∀ m ∈ f.support, m.degree ≤ ℓ := fun m hm ↦ (le_totalDegree hm).trans hf
    conv_lhs => rw [f.as_sum]
    conv_rhs => rw [f.as_sum, map_sum]
    simp only [Finsupp.sum, _root_.map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hmono m hm, E.map_C_mul, ← hmom m (hdeg m hm), Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, eval_C]
    ring
  refine ⟨⟨c, ?_, ?_⟩, ?_⟩
  · simpa using hexp 1 (by simp)
  · intro f hf
    have h₁ := hexp (f * f) ((totalDegree_mul f f).trans (by omega))
    have h₂ := E.map_mul_self_nonneg hf
    rw [← h₁] at h₂
    simpa [sq] using h₂
  · intro f hf
    exact hexp f hf

namespace PseudoExpectation

variable {σ : Type*} {ℓ : ℕ}

/-- `𝔼` satisfies the system `A`: `𝔼 (s ∏_{p ∈ S} p) ≥ 0` for every sum of squares `s` and finite
set `S` of inequality constraints with `deg s + ∑_{p ∈ S} deg p ≤ ℓ`, and `𝔼 (r h) = 0` for every
equality constraint `h` and polynomial `r` with `deg r + deg h ≤ ℓ`. -/
def Satisfies (E : PseudoExpectation σ ℓ) (A : System σ) : Prop :=
  (∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
    ∀ s : MvPolynomial σ ℝ, IsSumSq s → s.totalDegree + ∑ p ∈ S, p.totalDegree ≤ ℓ →
      0 ≤ E (s * ∏ p ∈ S, p)) ∧
  ∀ h ∈ A.eq, ∀ r : MvPolynomial σ ℝ, r.totalDegree + h.totalDegree ≤ ℓ → E (r * h) = 0

/-- `𝔼` satisfies the system `A` up to `η`, measured against the coefficient norms:
`𝔼 (s ∏_{p ∈ S} p) ≥ -η ‖s‖₂ ∏_{p ∈ S} ‖p‖₂` and `|𝔼 (r h)| ≤ η ‖r‖₂ ‖h‖₂` under the degree
conditions of `SoS.PseudoExpectation.Satisfies`. -/
def ApproxSatisfies (E : PseudoExpectation σ ℓ) (A : System σ) (η : ℝ) : Prop :=
  (∀ S : Finset (MvPolynomial σ ℝ), (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq →
    ∀ s : MvPolynomial σ ℝ, IsSumSq s → s.totalDegree + ∑ p ∈ S, p.totalDegree ≤ ℓ →
      -(η * coeffNorm s * ∏ p ∈ S, coeffNorm p) ≤ E (s * ∏ p ∈ S, p)) ∧
  ∀ h ∈ A.eq, ∀ r : MvPolynomial σ ℝ, r.totalDegree + h.totalDegree ≤ ℓ →
    |E (r * h)| ≤ η * coeffNorm r * coeffNorm h

/-- The evaluation at a point where the constraints hold satisfies them.

Known; the expectation over a distribution is a pseudo-expectation of every degree [BBHKSZ12, §3,
after Definition 3.2], and a distribution supported on the solutions of a system of inequalities
satisfies it in every degree [MSS16, §3.1, after Definition 3.2]. -/
theorem satisfies_ofPoint {A : System σ} {y : σ → ℝ} (hy : ∀ p ∈ A.ineq, 0 ≤ eval y p)
    (hyH : ∀ h ∈ A.eq, eval y h = 0) : (ofPoint ℓ y).Satisfies A := by
  refine ⟨fun S hS s hs _ ↦ ?_, fun h hh r _ ↦ ?_⟩
  · rw [ofPoint_apply, eval_mul, map_prod]
    exact mul_nonneg (hs.map (eval y)).nonneg
      (Finset.prod_nonneg fun p hp ↦ hy p (hS hp))
  · rw [ofPoint_apply, eval_mul, hyH h hh, mul_zero]

/-- The average of the evaluations at finitely many points where the constraints hold satisfies
them.

Known; the expectation over a distribution is a pseudo-expectation of every degree [BBHKSZ12, §3,
after Definition 3.2], and a distribution supported on the solutions of a system of inequalities
satisfies it in every degree [MSS16, §3.1, after Definition 3.2]. -/
theorem satisfies_uniform {α : Type*} [Fintype α] [Nonempty α] {A : System σ} {y : α → σ → ℝ}
    (hy : ∀ a, ∀ p ∈ A.ineq, 0 ≤ eval (y a) p) (hyH : ∀ a, ∀ h ∈ A.eq, eval (y a) h = 0) :
    (uniform ℓ y).Satisfies A := by
  have hpt : ∀ a, (ofPoint ℓ (y a)).Satisfies A := fun a ↦ satisfies_ofPoint (hy a) (hyH a)
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · rw [uniform_apply]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun a _ ↦ by simpa using (hpt a).1 S hS s hs hd)
  · rw [uniform_apply, Finset.sum_eq_zero fun a _ ↦ by simpa using (hpt a).2 h hh r hd, mul_zero]

variable {E : PseudoExpectation σ ℓ} {A B : System σ} {η : ℝ}

/-- Satisfaction implies approximate satisfaction with `η = 0`. -/
theorem Satisfies.approxSatisfies (hE : E.Satisfies A) : E.ApproxSatisfies A 0 := by
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · simpa using hE.1 S hS s hs hd
  · simp [hE.2 h hh r hd]

/-- Satisfaction passes to the restriction to a lower degree. -/
theorem Satisfies.mono (hE : E.Satisfies A) {ℓ' : ℕ} (h : ℓ' ≤ ℓ) : (E.mono h).Satisfies A :=
  ⟨fun S hS s hs hd ↦ hE.1 S hS s hs (hd.trans h), fun g hg r hd ↦ hE.2 g hg r (hd.trans h)⟩

/-- Approximate satisfaction passes to the restriction to a lower degree. -/
theorem ApproxSatisfies.mono (hE : E.ApproxSatisfies A η) {ℓ' : ℕ} (h : ℓ' ≤ ℓ) :
    (E.mono h).ApproxSatisfies A η :=
  ⟨fun S hS s hs hd ↦ hE.1 S hS s hs (hd.trans h), fun g hg r hd ↦ hE.2 g hg r (hd.trans h)⟩

/-- Approximate satisfaction for `η` implies it for every `η' ≥ η`. -/
theorem ApproxSatisfies.weaken {η' : ℝ} (hE : E.ApproxSatisfies A η) (hη : η ≤ η') :
    E.ApproxSatisfies A η' := by
  refine ⟨fun S hS s hs hd ↦ (hE.1 S hS s hs hd).trans' ?_, fun h hh r hd ↦
    (hE.2 h hh r hd).trans ?_⟩
  · rw [neg_le_neg_iff, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hη (by positivity)
  · rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hη (by positivity)

/-- Approximate satisfaction up to `η ≤ 0` is satisfaction. -/
theorem ApproxSatisfies.satisfies_of_nonpos (hE : E.ApproxSatisfies A η) (hη : η ≤ 0) :
    E.Satisfies A := by
  have h0 := hE.weaken hη
  exact ⟨fun S hS s hs hd ↦ by simpa using h0.1 S hS s hs hd,
    fun h hh r hd ↦ by simpa using h0.2 h hh r hd⟩

/-- Satisfaction of a larger system implies satisfaction of a smaller one. -/
theorem Satisfies.of_subset (hAB : A ⊆ B) (hE : E.Satisfies B) : E.Satisfies A :=
  ⟨fun S hS ↦ hE.1 S (hS.trans hAB.1), fun h hh ↦ hE.2 h (hAB.2 hh)⟩

/-- Approximate satisfaction of a larger system implies that of a smaller one. -/
theorem ApproxSatisfies.of_subset (hAB : A ⊆ B) (hE : E.ApproxSatisfies B η) :
    E.ApproxSatisfies A η :=
  ⟨fun S hS ↦ hE.1 S (hS.trans hAB.1), fun h hh ↦ hE.2 h (hAB.2 hh)⟩

/-- An inequality constraint `f ≥ 0` of `A` that `𝔼` satisfies has `𝔼 f ≥ 0`. -/
theorem Satisfies.apply_nonneg_of_mem (hE : E.Satisfies A) {f : MvPolynomial σ ℝ}
    (hf : f ∈ A.ineq) (hdeg : f.totalDegree ≤ ℓ) : 0 ≤ E f := by
  simpa using hE.1 {f} (by simpa using hf) 1 IsSumSq.one (by simpa using hdeg)

/-- An inequality constraint `f ≥ 0` of `A` that `𝔼` satisfies up to `η` has
`𝔼 f ≥ -η ‖f‖₂`. -/
theorem ApproxSatisfies.neg_le_apply_of_mem (hE : E.ApproxSatisfies A η) {f : MvPolynomial σ ℝ}
    (hf : f ∈ A.ineq) (hdeg : f.totalDegree ≤ ℓ) : -(η * coeffNorm f) ≤ E f := by
  simpa [coeffNorm_one] using hE.1 {f} (by simpa using hf) 1 IsSumSq.one (by simpa using hdeg)

end PseudoExpectation

end SoS
