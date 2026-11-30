/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.BoundedCongruence

/-!
# Bounds for congruence of the noncommuting logarithm metric

The resolvent bounds yield BKM and trace-Bregman comparisons under invertible
congruence. Equal trace conditions give the corresponding Umegaki bounds.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker Interval Matrix.Norms.L2Operator
namespace C149.PhysicalHS
open C003B C003B.ArithmeticResolvent C003B.UmegakiHessian
variable {k : Type*} [Fintype k] [DecidableEq k]

lemma real_quadratic_smul {n : Type*} [Fintype n]
    (M : Matrix n n ℂ) (r : ℝ) (x : n → ℂ) :
    (star x ⬝ᵥ ((r • M) *ᵥ x)).re = r * (star x ⬝ᵥ (M *ᵥ x)).re := by
  simp only [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma congruence_posDef {R V : Matrix (Q k) (Q k) ℂ}
    (hR : R.PosDef) (hV : IsUnit V) : (V*R*Vᴴ).PosDef :=
  hV.posDef_star_right_conjugate_iff.mpr hR

/-- Literal trace-resolvent form of bounded congruence. -/
theorem bounded_resolvent_trace {R V X : Matrix (Q k) (Q k) ℂ}
    (hR : R.PosDef) (hV : IsUnit V) (hX : X.IsHermitian) {m M t : ℝ}
    (hm : 0 < m) (hM : 0 < M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hlo : m • (1 : Matrix (Q k) (Q k) ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ M • (1 : Matrix (Q k) (Q k) ℂ)) :
    m * PositiveTrace.rTr (X * faithfulResolvent R hR t X) ≤
      PositiveTrace.rTr ((V*X*Vᴴ) * faithfulResolvent (V*R*Vᴴ)
        (congruence_posDef hR hV) t (V*X*Vᴴ)) ∧
    PositiveTrace.rTr ((V*X*Vᴴ) * faithfulResolvent (V*R*Vᴴ)
        (congruence_posDef hR hV) t (V*X*Vᴴ)) ≤
      M * PositiveTrace.rTr (X * faithfulResolvent R hR t X) := by
  obtain ⟨hl,hu⟩ := bounded_inverse_arithmetic_pullback hR hV hm hM ht hlo hhi
  have hi := congrArg Complex.re (inverse_arithmetic_pairing R hR t ht X hX)
  have ho := congrArg Complex.re ((inverse_arithmetic_pairing (V*R*Vᴴ)
    (congruence_posDef hR hV) t ht (V*X*Vᴴ) (congruence_isHermitian V X hX)).symm.trans
      (output_pairing_pullback V X (arithmetic (V*R*Vᴴ) t)⁻¹))
  change (star (vec X) ⬝ᵥ ((arithmetic R t)⁻¹ *ᵥ vec X)).re =
    PositiveTrace.rTr (X * faithfulResolvent R hR t X) at hi
  change PositiveTrace.rTr ((V*X*Vᴴ) * faithfulResolvent (V*R*Vᴴ)
    (congruence_posDef hR hV) t (V*X*Vᴴ)) = _ at ho
  rw [← hi, ho]
  constructor
  · simpa only [real_quadratic_smul] using real_quadratic_mono hl (vec X)
  · simpa only [real_quadratic_smul] using real_quadratic_mono hu (vec X)

/-- DRE23 equation (3), for the actual noncommuting matrix-logarithm BKM form.
The more general invertible V statement includes positive S with bounded S². -/
theorem bounded_bkm_congruence {R V X : Matrix (Q k) (Q k) ℂ}
    (hR : R.PosDef) (hV : IsUnit V) (hX : X.IsHermitian) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M)
    (hlo : m • (1 : Matrix (Q k) (Q k) ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ M • (1 : Matrix (Q k) (Q k) ℂ)) :
    m * faithfulBKM R hR X ≤
      faithfulBKM (V*R*Vᴴ) (congruence_posDef hR hV) (V*X*Vᴴ) ∧
    faithfulBKM (V*R*Vᴴ) (congruence_posDef hR hV) (V*X*Vᴴ) ≤
      M * faithfulBKM R hR X := by
  have hi := intervalIntegrable_resolvent_trace R hR X
  have ho := intervalIntegrable_resolvent_trace (V*R*Vᴴ)
    (congruence_posDef hR hV) (V*X*Vᴴ)
  have hl := intervalIntegral.integral_mono_on zero_le_one (hi.const_mul m) ho
    (fun t ht => (bounded_resolvent_trace hR hV hX hm hM ht hlo hhi).1)
  have hu := intervalIntegral.integral_mono_on zero_le_one ho (hi.const_mul M)
    (fun t ht => (bounded_resolvent_trace hR hV hX hm hM ht hlo hhi).2)
  rw [intervalIntegral.integral_const_mul, integral_resolvent_trace,
    integral_resolvent_trace] at hl hu
  exact ⟨hl,hu⟩

theorem bounded_pathSecond_congruence {A B V : Matrix (Q k) (Q k) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hV : IsUnit V) {m M s : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hlo : m • (1 : Matrix (Q k) (Q k) ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ M • (1 : Matrix (Q k) (Q k) ℂ)) :
    m * pathSecond A (B - A) s ≤
      pathSecond (V*A*Vᴴ) (V * B * Vᴴ - V * A * Vᴴ) s ∧
    pathSecond (V*A*Vᴴ) (V * B * Vᴴ - V * A * Vᴴ) s ≤
      M * pathSecond A (B - A) s := by
  have hP := affinePath_posDef A B hA hB s hs
  have h := bounded_bkm_congruence hP hV
    (hB.isHermitian.sub hA.isHermitian) hm hM hlo hhi
  simp only [faithfulBKM] at h
  rw [← LogBanachIntegral.compactLogDerivative_apply _ hP,
    ← LogBanachIntegral.compactLogDerivative_apply _ (congruence_posDef hP hV)] at h
  simpa only [pathSecond, cq_affinePath, mul_sub, sub_mul] using h

/-- The faithful unnormalized trace-Bregman remainder. Ordinary Umegaki
divergence differs by the explicitly retained trace correction. -/
def traceBregman (B A : Matrix (Q k) (Q k) ℂ) : ℝ :=
  QuantumEntropy.quantumRelEntropy B A - PositiveTrace.rTr (B - A)

lemma traceBregman_eq_integral {A B : Matrix (Q k) (Q k) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    traceBregman B A = ∫ s in (0 : ℝ)..1, (1-s)*pathSecond A (B - A) s := by
  rw [traceBregman, quantumRelEntropy_eq_weighted_integral_add_trace A B hA hB]
  ring

/-- Actual bounded congruence for faithful trace-Bregman divergence, with no
false entropy-isometry or unjustified unequal-trace Umegaki comparison. -/
theorem bounded_traceBregman_congruence {A B V : Matrix (Q k) (Q k) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hV : IsUnit V) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M)
    (hlo : m • (1 : Matrix (Q k) (Q k) ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ M • (1 : Matrix (Q k) (Q k) ℂ)) :
    m * traceBregman B A ≤ traceBregman (V*B*Vᴴ) (V*A*Vᴴ) ∧
    traceBregman (V*B*Vᴴ) (V*A*Vᴴ) ≤ M * traceBregman B A := by
  have hi := weighted_pathSecond_integrable A B hA hB
  have ho := weighted_pathSecond_integrable (V*A*Vᴴ) (V*B*Vᴴ)
    (congruence_posDef hA hV) (congruence_posDef hB hV)
  rw [traceBregman_eq_integral hA hB,
    traceBregman_eq_integral (congruence_posDef hA hV) (congruence_posDef hB hV)]
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (hi.const_mul m) ho
    intro s hs
    have h := (bounded_pathSecond_congruence hA hB hV hm hM hs hlo hhi).1
    convert mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2) using 1
    ring
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one ho (hi.const_mul M)
    intro s hs
    have h := (bounded_pathSecond_congruence hA hB hV hm hM hs hlo hhi).2
    convert mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2) using 1
    ring

/-- Ordinary Umegaki version when both endpoint pairs have equal traces.
Fixed helper marginals provide exactly these trace equalities. -/
theorem bounded_umegaki_congruence {A B V : Matrix (Q k) (Q k) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hV : IsUnit V) {m M : ℝ}
    (hm : 0 < m) (hM : 0 < M)
    (hlo : m • (1 : Matrix (Q k) (Q k) ℂ) ≤ Vᴴ * V)
    (hhi : Vᴴ * V ≤ M • (1 : Matrix (Q k) (Q k) ℂ))
    (htr : PositiveTrace.rTr (B - A) = 0)
    (htrV : PositiveTrace.rTr (V * B * Vᴴ - V * A * Vᴴ) = 0) :
    m * QuantumEntropy.quantumRelEntropy B A ≤
      QuantumEntropy.quantumRelEntropy (V*B*Vᴴ) (V*A*Vᴴ) ∧
    QuantumEntropy.quantumRelEntropy (V*B*Vᴴ) (V*A*Vᴴ) ≤
      M * QuantumEntropy.quantumRelEntropy B A := by
  simpa only [traceBregman, htr, htrV, sub_zero] using
    bounded_traceBregman_congruence hA hB hV hm hM hlo hhi

end C149.PhysicalHS
