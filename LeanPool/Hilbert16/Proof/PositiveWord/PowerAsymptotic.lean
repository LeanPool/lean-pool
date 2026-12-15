/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord
public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain
public import LeanPool.Hilbert16.Proof.PositiveWord.EvalAppend
public import LeanPool.Hilbert16.Proof.PositiveWord.ExponentAppend
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.List.Induction

/-!
# Leading-power asymptotics of positive-power words

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Definition `def:word`,
§1.1, lines 53–58, and inverse accounting at lines 61–78 and §3.3, lines 330, 374–379.
DAG node: `C09_WordPowerAsymptotic`.

The manuscript defines the exponent product and uses inverse exponent accounting. This
module states the omitted leading-power bridge for the supplied finite word. The proof
below is agent-supplied and follows the source atom formula and traversal order. The empty
word is included, as required by the seed base in §4.2 and `coord/PROOF_ROUTE.md`, Section 3.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

/-- Every finite positive-power word has positive exponent product and a positive leading
coefficient at positive infinity.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Definition `def:word`,
§1.1, lines 53–58; inverse accounting at lines 61–78 and §3.3, lines 330, 374–379.
This is the agent-supplied leading-power argument of node `C09_WordPowerAsymptotic`.

The quotient uses the existing list evaluation and real power. There is no inverse-identity,
exponent-product-one, nonempty-word, or separate legal-interval hypothesis. Positivity on a
tail follows from `word_legal_domain`, whose proof is independent of this normalized limit.
The witness is for each fixed word; no rate or uniformity over a family is asserted.

Natural-language proof (the seven steps of the node):

1. Use reverse-list induction on the actual word, proving positivity of its exponent
   product and existence of a positive limit coefficient together. For the empty word,
   the folds give exponent product `1` and evaluation `x`. Choose `A = 1`. For `x > 0`,
   `Real.rpow_one` and `x ≠ 0` give `x / x^1 = 1`. Thus the quotient is eventually equal
   at `atTop` to the constant `1` and has that limit. This is not a global identity:
   at zero the total quotient `0 / 0` equals zero.

2. Suppose the shorter word `V` has exponent product `p > 0`, evaluation `f`, and
   `f(x) / x^p → A` for some `A > 0`. Append a segment with translation `a`, coefficient
   `c > 0`, and exponent `nu > 0`. By `eval_append` and singleton evaluation the new map
   is `a + c*f(x)^nu`. By `exponentProduct_append` and singleton exponent product its
   exponent is `q = p*nu > 0`. Appending the segment makes it act last, as required by
   the supplied representation.

3. Apply `word_legal_domain` to `V` and extract `R > 0` with `(R, infinity)` contained
   in its singleton legal domain. For `x > R`, we have `x > 0`; legality at the full
   prefix gives `f(x) > 0`. By `Real.rpow_pos_of_pos`, both `x^p` and `x^q` are positive
   and hence nonzero. These are eventual statements at `atTop` and supply the sign
   hypotheses for all power laws and cancellations below. No sign of `f` away from
   this tail is needed.

4. On this tail `Real.rpow_mul` gives `x^q = (x^p)^nu`. The nonnegative bases `f(x)`
   and `x^p` allow `Real.div_rpow`, giving `(f(x)/x^p)^nu = f(x)^nu / x^q`.
   Also `Real.rpow_add` at the positive base `x`, with exponents `-q` and `q`, gives
   `x^(-q)*x^q = x^0 = 1`. Since `x^q ≠ 0`, cancellation gives
   `a / x^q = a*x^(-q)`. Distribute division over the sum to obtain
   `(a + c*f(x)^nu) / x^q = a*x^(-q) + c*(f(x)/x^p)^nu`.
   This identity is only required eventually at positive infinity.

5. Specialize `ContinuousAt.rpow` to the real identity function, the constant exponent
   `nu`, and the point `A`. Both functions are continuous, and `A > 0` supplies the
   required disjunct `A ≠ 0`. Thus `y ↦ y^nu` is continuous at `A`. Compose its
   `ContinuousAt.tendsto` conclusion with the old ratio limit to get
   `(f(x)/x^p)^nu → A^nu`. This permits every positive real exponent, including
   irrational exponents and exponents less than one.

6. The global theorem `tendsto_rpow_neg_atTop`, applied to `q > 0`, gives
   `x^(-q) → 0`. Multiplication by the arbitrary real translation `a` gives limit zero.
   Multiplying the limit in step 5 by `c` and adding the two limits shows that the sum
   in step 4 tends to `A_next = c*A^nu`. The latter is positive by `c > 0`, `A > 0`,
   and `Real.rpow_pos_of_pos`. Thus the translation disappears after normalization
   regardless of its sign.

7. Orient the eventual identity in step 4 from the sum with known limit to the actual
   normalized evaluation of `V ++ [s]`. Apply `Filter.Tendsto.congr'`, using the append
   identities of step 2, to transfer the limit. Pair it with `q > 0` and `A_next > 0`
   to close the induction. The witnesses satisfy `A_empty = 1` and
   `A_(V ++ [s]) = s.c*A_V^s.nu`; no alternative word or unspecified coefficient
   function is introduced. For example, `2*x^2` followed by `3*x^3` has coefficient
   `24`, while the reverse order has coefficient `18`, although both exponents are `6`.
-/
theorem word_power_asymptotic (W : PositiveWord) :
    0 < W.exponentProduct ∧
      ∃ A : ℝ, 0 < A ∧
        Filter.Tendsto
          (fun x : ℝ ↦ W.eval x / Real.rpow x W.exponentProduct)
          Filter.atTop (nhds A) := by
  induction W using List.reverseRecOn with
  | nil =>
    refine ⟨zero_lt_one, 1, zero_lt_one, ?_⟩
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp [eval, exponentProduct, ne_of_gt hx]
  | append_singleton W s ih =>
    obtain ⟨hp, A, hA, hlim⟩ := ih
    have hexp : exponentProduct (W ++ [s]) = (exponentProduct W) * s.nu := by
      rw [exponentProduct_append]
      simp [exponentProduct]
    have heval (x : ℝ) : eval (W ++ [s]) x = s.a + s.c * eval W x ^ s.nu := by
      rw [eval_append]
      rfl
    rw [hexp]
    have hq := mul_pos hp s.nu_pos
    refine ⟨hq, s.c * A ^ s.nu, mul_pos s.c_pos (Real.rpow_pos_of_pos hA _), ?_⟩
    have hcont : ContinuousAt (fun y : ℝ ↦ y ^ s.nu) A :=
      continuousAt_id.rpow continuousAt_const (Or.inl (ne_of_gt hA))
    have hnext := ((tendsto_rpow_neg_atTop hq).const_mul s.a).add
      ((hcont.tendsto.comp hlim).const_mul s.c)
    simp only [mul_zero, zero_add] at hnext
    apply Filter.Tendsto.congr' _ hnext
    -- A positive limit of the old ratio supplies the needed tail directly.
    -- Thus the analytic and connectedness results of word_legal_domain are unnecessary.
    have hratio := hlim.eventually (isOpen_Ioi.mem_nhds hA)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hratio] with x hx hr
    have hxp : 0 < x ^ (exponentProduct W) := Real.rpow_pos_of_pos hx _
    have hf : 0 < eval W x := (div_pos_iff_of_pos_right hxp).mp hr
    have hden : x ^ ((exponentProduct W) * s.nu) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos hx _)
    have hinv : x ^ (-((exponentProduct W) * s.nu)) =
        1 / x ^ ((exponentProduct W) * s.nu) := by
      apply (eq_div_iff hden).mpr
      rw [← Real.rpow_add hx]
      simp
    simp only [Function.comp_apply, Real.rpow_eq_pow]
    rw [heval, Real.div_rpow hf.le hxp.le, ← Real.rpow_mul hx.le,
      hinv, mul_one_div, add_div, mul_div_assoc]

end Hilbert16.PositiveWord
