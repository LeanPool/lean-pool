/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight

/-! # Polynomial Shear Parameter Budget -/

@[expose] public section
namespace OAI

section

namespace Erdos3

theorem shifted_power_le_fixed_base {p : ℝ} (hp : 0 ≤ p) (C : ℕ) (hC : 2 ≤ C) :
    (p + C) ^ C ≤ (p + 2) ^ ((C + 1) * C) := by
  have hbase : 0 ≤ p + 2 := by linarith
  have hpTerm : p ≤ (p + 2) ^ C := le_power_budget hp (by omega)
  have htwo : (C : ℝ) ≤ (2 : ℝ) ^ C := by
    exact_mod_cast (show C < 2 ^ C from Nat.lt_two_pow_self).le
  have hCTerm : (C : ℝ) ≤ (p + 2) ^ C :=
    htwo.trans (pow_le_pow_left₀ (by norm_num) (by linarith) C)
  have hsum : p + C ≤ (p + 2) ^ (C + 1) := by
    calc
      _ ≤ 2 * (p + 2) ^ C := by linarith
      _ ≤ (p + 2) * (p + 2) ^ C :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hbase _)
      _ = _ := (pow_succ' _ _).symm
  calc
    _ ≤ ((p + 2) ^ (C + 1)) ^ C := pow_le_pow_left₀ (by positivity) hsum C
    _ = _ := (pow_mul _ _ _).symm

theorem exists_natPolynomial_fixed_power_budget (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨(C + 1) * C, by nlinarith, ?_⟩
  intro p hp
  exact (hbound p hp).trans (shifted_power_le_fixed_base hp C hC)

theorem exists_natPolynomial_affine_budget (P : Polynomial ℕ) (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) ((A : ℝ) * (p + 1)) ≤ (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget
    (P.comp (Polynomial.C A * (Polynomial.X + 1)))
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [Polynomial.eval₂_comp] using hbound p hp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

/-- Recursive polynomial majorant for the parameter bounds in relative induction. -/
noncomputable def relativeInductionBudgetPolynomial (b₀ c : ℕ) : ℕ → Polynomial ℕ
  | 0 => (Polynomial.X + 2) ^ b₀
  | q + 1 => (2 + (2 + Polynomial.X +
      (relativeInductionBudgetPolynomial b₀ c q).comp ((Polynomial.X + 2) ^ c)) ^ c) ^ c

@[simp] theorem relativeInductionBudgetPolynomial_eval_zero (b₀ c : ℕ) (p : ℝ) :
    (relativeInductionBudgetPolynomial b₀ c 0).eval₂ (Nat.castRingHom ℝ) p = (p + 2) ^ b₀ := by
  simp [relativeInductionBudgetPolynomial, Polynomial.eval₂_pow]

@[simp] theorem relativeInductionBudgetPolynomial_eval_succ (b₀ c q : ℕ) (p : ℝ) :
    (relativeInductionBudgetPolynomial b₀ c (q + 1)).eval₂ (Nat.castRingHom ℝ) p =
      (2 + (2 + p + (relativeInductionBudgetPolynomial b₀ c q).eval₂
        (Nat.castRingHom ℝ) ((p + 2) ^ c)) ^ c) ^ c := by
  simp only [relativeInductionBudgetPolynomial, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_ofNat, Polynomial.eval₂_X, Polynomial.eval₂_comp]

theorem relativeInductionBudgetPolynomial_nonneg (b₀ c q : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ (relativeInductionBudgetPolynomial b₀ c q).eval₂ (Nat.castRingHom ℝ) p :=
  natPolynomial_eval_nonneg _ hp

theorem exists_relativeInductionPolynomialBudget (b₀ c maxstage : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ q : ℕ, q ≤ maxstage → ∀ p : ℝ, 0 ≤ p →
      0 ≤ (relativeInductionBudgetPolynomial b₀ c q).eval₂ (Nat.castRingHom ℝ) p ∧
      (relativeInductionBudgetPolynomial b₀ c q).eval₂ (Nat.castRingHom ℝ) p ≤ (p + 2) ^ E := by
  let majorant : Polynomial ℕ :=
    ∑ q ∈ Finset.range (maxstage + 1), relativeInductionBudgetPolynomial b₀ c q
  obtain ⟨E, hE, hbound⟩ := exists_natPolynomial_fixed_power_budget majorant
  refine ⟨E, hE, ?_⟩
  intro q hq p hp
  refine ⟨relativeInductionBudgetPolynomial_nonneg b₀ c q hp, ?_⟩
  apply le_trans _ (hbound p hp)
  dsimp only [majorant]
  rw [Polynomial.eval₂_finsetSum]
  exact Finset.single_le_sum (fun i _ => relativeInductionBudgetPolynomial_nonneg b₀ c i hp)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))

/-- Value of the relative induction majorant at stage `q` and parameter `p`. -/
noncomputable def relativeInductionBudgetValue (b₀ c q : ℕ) (p : ℝ) : ℝ :=
  (relativeInductionBudgetPolynomial b₀ c q).eval₂ (Nat.castRingHom ℝ) p

@[simp] theorem relativeInductionBudgetValue_zero (b₀ c : ℕ) (p : ℝ) :
    relativeInductionBudgetValue b₀ c 0 p = (p + 2) ^ b₀ :=
  relativeInductionBudgetPolynomial_eval_zero b₀ c p

@[simp] theorem relativeInductionBudgetValue_succ (b₀ c q : ℕ) (p : ℝ) :
    relativeInductionBudgetValue b₀ c (q + 1) p =
      (2 + (2 + p + relativeInductionBudgetValue b₀ c q ((p + 2) ^ c)) ^ c) ^ c :=
  relativeInductionBudgetPolynomial_eval_succ b₀ c q p

theorem relativeInductionBudgetValue_majorizes (b₀ c maxstage : ℕ)
    (F : ℕ → ℝ → ℝ) (hF : ∀ q p, 0 ≤ p → 0 ≤ F q p)
    (hbase : ∀ p, 0 ≤ p → F 0 p ≤ (p + 2) ^ b₀)
    (hstep : ∀ q, q < maxstage → ∀ p, 0 ≤ p →
      F (q + 1) p ≤ (2 + (2 + p + F q ((p + 2) ^ c)) ^ c) ^ c) :
    ∀ q, q ≤ maxstage → ∀ p, 0 ≤ p → F q p ≤ relativeInductionBudgetValue b₀ c q p := by
  intro q
  induction q with
  | zero =>
    intro _ p hp
    simpa only [relativeInductionBudgetValue_zero] using hbase p hp
  | succ q ih =>
    intro hq p hp
    have hchild : 0 ≤ (p + 2) ^ c := by positivity
    have hFchild := hF q ((p + 2) ^ c) hchild
    have hrec := ih (Nat.le_of_succ_le hq) ((p + 2) ^ c) hchild
    apply (hstep q (Nat.lt_of_succ_le hq) p hp).trans
    rw [relativeInductionBudgetValue_succ]
    apply pow_le_pow_left₀ (by positivity)
    apply add_le_add le_rfl
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add le_rfl hrec

theorem exists_relativeInductionBudget_majorization (b₀ c maxstage : ℕ) :
    ∃ E : ℕ, 2 ≤ E ∧ ∀ F : ℕ → ℝ → ℝ,
      (∀ q p, 0 ≤ p → 0 ≤ F q p) →
      (∀ p, 0 ≤ p → F 0 p ≤ (p + 2) ^ b₀) →
      (∀ q, q < maxstage → ∀ p, 0 ≤ p →
        F (q + 1) p ≤ (2 + (2 + p + F q ((p + 2) ^ c)) ^ c) ^ c) →
      ∀ q, q ≤ maxstage → ∀ p, 0 ≤ p → F q p ≤ (p + 2) ^ E := by
  obtain ⟨E, hE, hbudget⟩ := exists_relativeInductionPolynomialBudget b₀ c maxstage
  refine ⟨E, hE, ?_⟩
  intro F hF hbase hstep q hq p hp
  exact (relativeInductionBudgetValue_majorizes b₀ c maxstage F hF hbase hstep q hq p hp).trans
    (hbudget q hq p hp).2

end Erdos3

end

section

namespace Erdos3

theorem polynomialBudget_four_slack (A : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (p+2)^A+4 ≤ (p+2)^(A+3) := by
  have hbase : (2 : ℝ) ≤ p+2 := by linarith
  have hA : (1 : ℝ) ≤ (p+2)^A := one_le_pow₀ (by linarith)
  have hcube : (8 : ℝ) ≤ (p+2)^3 := by
    simpa only [show (2 : ℝ)^3 = 8 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hbase 3
  calc
    _ ≤ (p+2)^A*8 := by linarith
    _ ≤ (p+2)^A*(p+2)^3 := mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = _ := (pow_add _ _ _).symm

theorem quarterAccuracy_polynomial_budget (A : ℕ) {p τ : ℝ} (hp : 0 ≤ p)
    (hτ : τ⁻¹ ≤ Real.exp ((p + 2) ^ A)) :
    (τ/4)⁻¹ ≤ Real.exp ((p+2)^(A+3)) := by
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ = 4*τ⁻¹ := by rw [inv_div, div_eq_mul_inv]
    _ ≤ 4*Real.exp ((p+2)^A) := mul_le_mul_of_nonneg_left hτ (by norm_num)
    _ ≤ Real.exp 4*Real.exp ((p+2)^A) :=
      mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = Real.exp ((p+2)^A+4) := by rw [← Real.exp_add, add_comm]
    _ ≤ _ := Real.exp_le_exp.mpr (polynomialBudget_four_slack A hp)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

/-- Factor bounding displacement by small shears on the box of radius `B`. -/
def polynomialShearDisplacementBound (s d : ℕ) (B : ℝ≥0) : ℝ≥0 :=
  s * (1 + d * ((s + 1) * (d + 1) ^ s : ℕ) * s) ^ s * B ^ s

/-- Exponent controlling the Lipschitz bound of the shear kernel. -/
def shearKernelLogBudget (s d : ℕ) (M u : ℝ) : ℝ :=
  u + M + d + s + ((s * d : ℕ) * M + 1) * (s * (d + 1) : ℕ)

/-- Exponent controlling the displacement factor for the shear action. -/
def shearActionLogBudget (s d : ℕ) (M : ℝ) : ℝ :=
  s + s * ((d * ((s + 1) * (d + 1) ^ s) * s : ℕ) : ℝ) +
    s * ((s * d : ℕ) * M)

theorem shearKernelLogBudget_nonneg (s d : ℕ) {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) :
    0 ≤ shearKernelLogBudget s d M u := by unfold shearKernelLogBudget; positivity

theorem shearActionLogBudget_nonneg (s d : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ shearActionLogBudget s d M := by unfold shearActionLogBudget; positivity

theorem shearRadius_le_exp (s d : ℕ) (M : ℝ≥0) :
    (((1 + M) ^ (s * d) : ℝ≥0) : ℝ) ≤ Real.exp ((s * d : ℕ) * (M : ℝ)) := by
  simp only [NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one]
  calc
    _ ≤ (Real.exp (M : ℝ)) ^ (s * d) := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Real.add_one_le_exp (M : ℝ)]
    _ = _ := (Real.exp_natCast_mul _ _).symm

theorem shearDisplacementBound_le_exp (s d : ℕ) (M : ℝ≥0) :
    (polynomialShearDisplacementBound s d ((1 + M) ^ (s * d)) : ℝ) ≤
      Real.exp (shearActionLogBudget s d M) := by
  have hs : (s : ℝ) ≤ Real.exp (s : ℝ) := by linarith [Real.add_one_le_exp (s : ℝ)]
  let J : ℝ := d * ((s + 1) * (d + 1) ^ s) * s
  have hB : 1 + J ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
  have hR := shearRadius_le_exp s d M
  have he : (polynomialShearDisplacementBound s d ((1 + M) ^ (s * d)) : ℝ) =
      (s : ℝ) * (1 + J) ^ s * ((((1 + M) ^ (s * d) : ℝ≥0) : ℝ) ^ s) := by
    simp [polynomialShearDisplacementBound, J]
  rw [he]
  calc
    _ ≤ Real.exp (s : ℝ) * (Real.exp J) ^ s *
        (Real.exp ((s * d : ℕ) * (M : ℝ))) ^ s := by gcongr
    _ = _ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [J, shearActionLogBudget]
      push_cast
      ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_shear_parameter_budget (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n d D : ℕ) (p : ℝ),
      0 ≤ p → (n : ℝ) ≤ p → (d : ℝ) ≤ p → D ≤ d * (d + 1) ^ s →
      let M : ℝ := ((s + 1) * (n + d + 1) ^ s : ℕ)
      ∃ t : ℝ, 0 ≤ t ∧ p ≤ t ∧
        (D + s.factorial + 2 * s + 1 : ℕ) ≤ t ∧ M ≤ t ∧
        t + shearKernelLogBudget s d M p + shearActionLogBudget s d M + (t + a) ^ a + 4 ≤
          (p + 2) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Q := 1 + X + Polynomial.C (s.factorial + 2 * s + 1) +
    X * (X + 1) ^ s + Polynomial.C (s + 1) * (2 * X + 1) ^ s
  let K := Q + Q + Q + Polynomial.C s +
    (Polynomial.C s * Q * Q + 1) * (Polynomial.C s * (Q + 1))
  let T := Polynomial.C s + Polynomial.C s *
    (Q * (Polynomial.C (s + 1) * (Q + 1) ^ s) * Polynomial.C s) +
    Polynomial.C s * (Polynomial.C s * Q * Q)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget
    (Q + K + T + (Q + Polynomial.C a) ^ a + 4)
  refine ⟨C, hC, ?_⟩
  intro n d D p hp hn hd hD
  dsimp only
  let M : ℝ := ((s + 1) * (n + d + 1) ^ s : ℕ)
  let t : ℝ := 1 + p + (s.factorial + 2 * s + 1 : ℕ) +
    p * (p + 1) ^ s + (s + 1) * (2 * p + 1) ^ s
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by
    have h1 : 0 ≤ p * (p + 1) ^ s := by positivity
    have h2 : 0 ≤ ((s : ℝ) + 1) * (2 * p + 1) ^ s := by positivity
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) (s.factorial + 2 * s + 1)]
  have hdt : (d : ℝ) ≤ t := hd.trans hpt
  have hDb : (D : ℝ) ≤ p * (p + 1) ^ s := by
    apply (Nat.cast_le.mpr hD).trans
    push_cast
    gcongr
  have hMt : M ≤ t := by
    have hm : M ≤ ((s : ℝ) + 1) * (2 * p + 1) ^ s := by
      dsimp [M]
      push_cast
      gcongr
      linarith
    have h1 : 0 ≤ p * (p + 1) ^ s := by positivity
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) (s.factorial + 2 * s + 1)]
  have hgeo : ((D + s.factorial + 2 * s + 1 : ℕ) : ℝ) ≤ t := by
    have h2 : 0 ≤ ((s : ℝ) + 1) * (2 * p + 1) ^ s := by positivity
    dsimp [t]
    push_cast at *
    linarith
  have hK : shearKernelLogBudget s d M p ≤
      t + t + t + s + ((s : ℝ) * t * t + 1) * ((s : ℝ) * (t + 1)) := by
    unfold shearKernelLogBudget
    push_cast
    gcongr
  have hT : shearActionLogBudget s d M ≤
      s + (s : ℝ) * (t * (((s : ℝ) + 1) * (t + 1) ^ s) * s) +
        s * ((s : ℝ) * t * t) := by
    unfold shearActionLogBudget
    push_cast
    gcongr
  have htotal : t +
      (t + t + t + s + ((s : ℝ) * t * t + 1) * ((s : ℝ) * (t + 1))) +
      (s + (s : ℝ) * (t * (((s : ℝ) + 1) * (t + 1) ^ s) * s) +
        s * ((s : ℝ) * t * t)) + (t + a) ^ a + 4 ≤ (p + 2) ^ C := by
    simpa [X, Q, K, T, t, Polynomial.eval₂_pow, Nat.cast_add, Nat.cast_mul] using hbound p hp
  refine ⟨t, ht0, hpt, hgeo, hMt, ?_⟩
  linarith

end Erdos3

end

end OAI
