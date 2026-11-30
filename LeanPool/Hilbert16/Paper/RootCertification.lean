/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.Template
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanPool.Hilbert16.Analysis.OddBracketRoots
public import LeanPool.Hilbert16.Paper.TemplateAnalyticOdd
public import LeanPool.Hilbert16.Proof.Certificate.CertificateChecks

/-!
# The 49-pair template has at least 367 simple real roots

Liu, Qin and Sun, [arXiv:2611.37789](https://arxiv.org/abs/2611.37789), Theorem 2.7.

The dyadic parameters and bracket endpoints are those in the authors' published
[candidate witness](https://github.com/AscendFoam/hilbert16-power-lower-bound-lean/blob/45c42d03ac134216ecc9f448831e73edfd129331/certificate/candidate/hilbert16_367_roots.json).
Lean checks the interval inequalities for these values.

This theorem is unconditional. Dyadicity is expressed by integer mantissas and integer powers
of two, including negative exponents. The roots are real numbers and need not be dyadic.
Only a lower bound on the number of roots is asserted.
-/

@[expose] public section

namespace Hilbert16

/-- One positive dyadic 49-pair template has 367 distinct simple roots in `(-22, 22)`.

Proof: Decode the fixed witness's integer pairs as `(m : ℝ) * (2 : ℝ) ^ e` to obtain
`a`, `γ`, and the 49 paired parameters `α i`, `b i`. Their encodings establish the
dyadicity conjuncts. The gamma pair is `[1, -360]`, so `γ = (2 : ℝ) ^ (-360 : ℤ)`.
Use `R02_CertificateChecks` to obtain positivity of all these exact parameters, and exact
endpoints `u i`, `v i` for `i : Fin 183` satisfying
`0 < u i < v i < 22`, `v i < u j` whenever `i < j`,
`H (u i) * H (v i) < 0`, `deriv H x ≠ 0` for every `x ∈ [u i, v i]`,
and `deriv H 0 ≠ 0`, for this same `H = template 49 a γ α b`.
The checker evaluates `F(z) = exp(a*z) * (γ + ∑ i, α i * exp(-b i * exp z))`.
Its soundness bridge identifies `H(z) = F(z) - F(-z)` and
`H'(z) = F'(z) + F'(-z)`, so these inequalities apply to the source template itself.
These are mathematical consequences of the certified interval bounds; neither a Python
report nor a certificate-validity assumption is an input to this theorem.

By `R03_TemplateAnalyticOdd`, this template is analytic everywhere, hence differentiable
and continuous, and satisfies `H(-x) = -H(x)`. Apply `R03_OddBracketRoots` with
`K = 183` and `B = 22`: the opposite endpoint signs and continuity give a root `p i`
in each closed bracket by the intermediate value theorem. The endpoints are nonzero,
so `u i < p i < v i`. The derivative enclosure makes each root simple. Rolle's theorem
excludes two roots in one bracket, since a derivative zero between them would contradict
the same enclosure. The ordered disjoint brackets make the positive roots distinct.

Oddness gives `H 0 = 0`, and the certified origin derivative makes it simple.
Differentiating `H(-x) = -H(x)` gives `deriv H (-x) = deriv H x`; hence each `-p i`
is also a simple root. They are distinct because negation is injective. The positive,
negative, and zero groups are disjoint by sign. Enumerate zero first, followed by the
183 positive roots and their negatives. Each entry belongs to `(-22, 22)`.
The identity `2 * 183 + 1 = 367` converts this injective enumeration to `Fin 367`.
Global differentiability gives the explicit `DifferentiableAt` assertion at every entry.

Edge cases: zero parameters are excluded by strict positivity. The origin is not a
positive bracket root; all bracket endpoints are strictly between 0 and 22. Nonzero
derivatives are required at the roots, not merely at bracket endpoints. No exclusion of
additional roots, and no rationality assertion for the selected roots, is needed.
-/
theorem root_certification :
    ∃ a γ : ℝ, ∃ α b : Fin 49 → ℝ,
      0 < a ∧ 0 < γ ∧ (∀ i, 0 < α i ∧ 0 < b i) ∧
      γ = (2 : ℝ) ^ (-360 : ℤ) ∧
      (∃ m e : ℤ, a = (m : ℝ) * (2 : ℝ) ^ e) ∧
      (∃ m e : ℤ, γ = (m : ℝ) * (2 : ℝ) ^ e) ∧
      (∀ i, (∃ m e : ℤ, α i = (m : ℝ) * (2 : ℝ) ^ e) ∧
        (∃ m e : ℤ, b i = (m : ℝ) * (2 : ℝ) ^ e)) ∧
      ∃ z : Fin 367 → ℝ, Function.Injective z ∧ z 0 = 0 ∧
        ∀ j, z j ∈ Set.Ioo (-22 : ℝ) 22 ∧
          template 49 a γ α b (z j) = 0 ∧
          DifferentiableAt ℝ (template 49 a γ α b) (z j) ∧
          deriv (template 49 a γ α b) (z j) ≠ 0 := by
  open Certificate.WitnessData in
  · obtain ⟨ha, hgamma, hgamma_eq, hpairs, hbrackets, hordered, _, _, hderiv, hzero⟩ :=
      Certificate.certificate_checks
    obtain ⟨_, hf, _, hodd, _⟩ := template_analytic_odd 49 a gamma alpha b
    obtain ⟨_, _, z, hz, hz0, _, hroots⟩ :=
      odd_bracket_roots 183 22 (template 49 a gamma alpha b) u v (by norm_num)
        hf hodd hzero
        (fun k ↦ ⟨(hbrackets k).1, (hbrackets k).2.1, (hbrackets k).2.2.1⟩)
        hordered (fun k ↦ (hbrackets k).2.2.2)
        (fun k x hx ↦ hderiv k x ⟨hx.1.le, hx.2.le⟩)
    refine ⟨a, gamma, alpha, b, ha, hgamma, hpairs, hgamma_eq, ?_, ?_, ?_,
      z, hz, hz0, hroots⟩
    · exact ⟨aRaw.1, aRaw.2, rfl⟩
    · exact ⟨gammaRaw.1, gammaRaw.2, rfl⟩
    · intro i
      exact ⟨⟨(pairRaw i).1.1, (pairRaw i).1.2, rfl⟩,
        ⟨(pairRaw i).2.1, (pairRaw i).2.2, rfl⟩⟩

end Hilbert16
