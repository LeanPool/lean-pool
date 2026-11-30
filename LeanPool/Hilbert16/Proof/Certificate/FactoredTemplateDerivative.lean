/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.Template
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring

/-!
# Factored formula and derivative of the source template

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, equation `eq:template`,
lines 92–95; the independent checker `literature/source/verify_template.py`, lines 5–6
and `evaluate_f`/`evaluate_h`, lines 99–112. DAG node: `R02_FactoredTemplateDerivative`.

This module identifies the checker's factored real expressions with the source template
and its genuine derivative. The only template definition is the existing `Hilbert16.template`.
The expressions F and D are local explicit functions in the theorem, with no new data or
analytic assumptions. All real parameters and every finite index size, including zero,
are allowed. Interval enclosure and successful certificate checks are separate obligations.

The theorem is stated for stage 3. Its proof uses the existing addition, product and chain
rules, real exponential addition and differentiation, and the constant, linear, finite-sum
and derivative-extraction rules recorded in the DAG. These Mathlib declarations are provided
by the imports above. The unavailable original certificate attachment is not identified
with the supplied independent checker.
-/

@[expose] public section

namespace Hilbert16.Certificate

/-- The factored value and derivative expressions used by the independent checker.

Source: `verify_template.py`, lines 5–6 and 99–112, and manuscript equation `eq:template`,
lines 92–95. DAG node: `R02_FactoredTemplateDerivative`.

Proof. Fix N, a, gamma, alpha and b without any sign restriction. Write
p(w) = exp(a*w) and e_i(w) = alpha_i*exp(-b_i*exp(w)), as local abbreviations.

1. Distribute p(w) over gamma plus the finite sum defining F. Real.exp_add gives
p(w)*exp(-b_i*exp(w)) = exp(a*w-b_i*exp(w)). Commuting alpha_i past p(w) yields
F(w) = gamma*exp(a*w) + sum_i alpha_i*exp(a*w-b_i*exp(w)). Substitute w = -z,
use a*(-z) = -a*z, and subtract the expansions at z and -z. Collect gamma and each
alpha_i. The result is exactly Hilbert16.template N a gamma alpha b z, with the same
alpha_i and b_i in both reflected terms. The finite distributive identities follow
by empty-set and insertion induction: the empty sums vanish, and the insertion step
is distributivity of real multiplication and subtraction over addition. This proves
the first conclusion for every z, hence also the corresponding equality of functions.

2. The map L_c(w) = c*w has derivative c at every real w, by hasDerivAt_const_mul.
This applies to c = a, -b_i, alpha_i and -1, even when a coefficient is zero.
The constant map w to gamma has derivative zero by hasDerivAt_const. The derivative
of exp at w is exp(w) by Real.hasDerivAt_exp. Applying HasDerivAt.comp to exp and
L_a gives HasDerivAt p (exp(a*z)*a) z; the outer derivative is evaluated at a*z.

3. For a fixed i, compose L_(-b_i) with exp to differentiate
u_i(w) = (-b_i)*exp(w), obtaining (-b_i)*exp(z). Compose exp with u_i to differentiate
v_i(w) = exp(-b_i*exp(w)), obtaining exp(-b_i*exp(z))*((-b_i)*exp(z)). Finally compose
L_(alpha_i) with v_i. Associativity of real multiplication identifies the resulting
derivative with e_i(z)*(-b_i*exp(z)). These three chain-rule applications establish
HasDerivAt e_i (e_i(z)*(-b_i*exp(z))) z, without division or a nonzero hypothesis.

4. Apply HasDerivAt.fun_sum to this family over Fin N. It gives derivative
sum_i e_i(z)*(-b_i*exp(z)) for w to sum_i e_i(w). Add the constant gamma using
HasDerivAt.add and its zero derivative. Thus g(w) = gamma + sum_i e_i(w) has derivative
g_prime(z) = sum_i e_i(z)*(-b_i*exp(z)). The empty family is allowed by the same
finite-sum theorem; no series convergence or extra regularity assumption is needed.

5. Use HasDerivAt.mul on F = p*g. Its derivative is
(p(z)*a)*(gamma + sum_i e_i(z)) + p(z)*(sum_i e_i(z)*(-b_i*exp(z))).
Factor p(z), distribute a over the finite sum, and combine the two sums. The bracket
becomes a*gamma + sum_i (a*e_i(z) + e_i(z)*(-b_i*exp(z))), which equals
gamma*a + sum_i e_i(z)*(a-b_i*exp(z)) by real commutativity and distributivity.
The sum identities c*(sum_i u_i) = sum_i c*u_i and
(sum_i u_i)+(sum_i v_i) = sum_i (u_i+v_i) follow by empty-set and insertion induction.
The resulting derivative is exactly D(z). Rewrite the derivative value in the
product-rule conclusion to obtain HasDerivAt F (D z) z for every z.

6. The reflection r(w) = -w is L_(-1), with derivative -1. Apply the preceding
F derivative at -z, then compose with r to obtain derivative D(-z)*(-1) = -D(-z)
for w to F(-w). Compose once more with L_(-1); the derivative of w to -F(-w) is
(-1)*(-D(-z)) = D(-z). Adding F gives derivative D(z)+D(-z) for
w to F(w)+(-F(-w)). Rewrite this function as the template using step 1. This proves
the third conclusion as HasDerivAt, with both reflection signs explicitly accounted for.

7. Apply HasDerivAt.deriv to step 6 to obtain the fourth conclusion. The formulas
match the source's gamma*a initial accumulator, e_i(z)*(a-b_i*exp(z)) summands and
addition of reflected derivatives. The checker puts exp(a*z) on the right of its
final interval multiplication; commuting the corresponding real factors matches F
and D without changing any rounded integer operation.

Edge cases. If N = 0, F(z) = gamma*exp(a*z) and D(z) = gamma*a*exp(a*z), so the
template derivative is gamma*a*(exp(a*z)+exp(-a*z)). At zero the general derivative
is 2*(gamma*a + sum_i alpha_i*exp(-b_i)*(a-b_i)), so reflection must give a plus sign.
Zero or negative parameters and repeated pairs are allowed. If b_i = 0, e_i is
constant and its derivative vanishes. If gamma and every alpha_i vanish, all formulas
are zero. None of these conclusions asserts a nonzero derivative, root simplicity,
interval enclosure or certificate acceptance.
-/
theorem factored_template_derivative (N : ℕ) (a γ : ℝ) (α b : Fin N → ℝ) :
    let F := fun z : ℝ ↦
      Real.exp (a * z) * (γ + ∑ i : Fin N, α i * Real.exp (-b i * Real.exp z))
    let D := fun z : ℝ ↦
      Real.exp (a * z) *
        (γ * a + ∑ i : Fin N, (α i * Real.exp (-b i * Real.exp z)) *
          (a - b i * Real.exp z))
    (∀ z : ℝ, Hilbert16.template N a γ α b z = F z - F (-z)) ∧
      (∀ z : ℝ, HasDerivAt F (D z) z) ∧
      (∀ z : ℝ, HasDerivAt (Hilbert16.template N a γ α b) (D z + D (-z)) z) ∧
      ∀ z : ℝ, deriv (Hilbert16.template N a γ α b) z = D z + D (-z) := by
  intro F D
  have hexpand (w : ℝ) : F w = γ * Real.exp (a * w) +
      ∑ i : Fin N, α i * Real.exp (a * w - b i * Real.exp w) := by
    dsimp [F]
    simp only [mul_add, Finset.mul_sum, sub_eq_add_neg, Real.exp_add, neg_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  have hvalue (z : ℝ) : Hilbert16.template N a γ α b z = F z - F (-z) := by
    rw [hexpand z, hexpand (-z)]
    simp only [Hilbert16.template, mul_neg, neg_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hderiv (z : ℝ) : HasDerivAt F (D z) z := by
    have hp : HasDerivAt (fun w : ℝ ↦ Real.exp (a * w))
        (Real.exp (a * z) * a) z :=
      (Real.hasDerivAt_exp (a * z)).comp z (hasDerivAt_const_mul a)
    have he (i : Fin N) : HasDerivAt (fun w : ℝ ↦ α i * Real.exp (-b i * Real.exp w))
        ((α i * Real.exp (-b i * Real.exp z)) * (-b i * Real.exp z)) z := by
      have hu := (hasDerivAt_const_mul (-b i)).comp z (Real.hasDerivAt_exp z)
      have hv := (Real.hasDerivAt_exp (-b i * Real.exp z)).comp z hu
      have hi := (hasDerivAt_const_mul (α i)).comp z hv
      simpa only [Function.comp_def, mul_assoc] using hi
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ he i)
    have hg := (hasDerivAt_const z γ).add hs
    have hprod := hp.mul hg
    change HasDerivAt F _ z at hprod
    convert hprod using 1
    dsimp [D]
    simp only [zero_add, mul_sub, Finset.sum_sub_distrib,
      mul_add, Finset.mul_sum]
    simp only [neg_mul, mul_neg, Finset.sum_neg_distrib]
    simp only [mul_assoc, mul_left_comm, mul_comm]
    ring
  have hreflect (z : ℝ) : HasDerivAt (Hilbert16.template N a γ α b)
      (D z + D (-z)) z := by
    have hn : HasDerivAt (fun w : ℝ ↦ -w) (-1) z := by
      simpa only [neg_one_mul] using (hasDerivAt_const_mul (x := z) (-1 : ℝ))
    have hr := (hderiv (-z)).comp z hn
    have hnr := (hasDerivAt_const_mul (-1 : ℝ)).comp z hr
    have hsum := (hderiv z).fun_add hnr
    have hfun : Hilbert16.template N a γ α b = fun w ↦ F w + -F (-w) := by
      funext w
      simpa only [sub_eq_add_neg] using hvalue w
    rw [hfun]
    simpa only [Function.comp_def, Pi.add_apply, neg_one_mul, mul_neg_one, neg_neg]
      using hsum
  exact ⟨hvalue, hderiv, hreflect, fun z ↦ (hreflect z).deriv⟩

end Hilbert16.Certificate
