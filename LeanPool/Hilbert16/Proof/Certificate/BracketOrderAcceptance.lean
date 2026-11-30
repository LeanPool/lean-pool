/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.TemplateProgram
public import LeanPool.Hilbert16.Proof.Certificate.RawBracketOrder

/-!
# Integer order of the fixed decoded root brackets

Source: `literature/source/verify_template.py`, decoder lines 21–28 and bracket loop
lines 117–121, 127, applied to the `roots` field of
`literature/source/hilbert16_367_roots.json`. DAG node: `R02_BracketOrderAcceptance`.

The statement covers every local endpoint bound and all 182 adjacent pairs among the
183 fixed brackets. It uses the existing integer decoder and scale, with no input
hypothesis. The proof is postponed to stage 3, using the raw finite-table obligation
`R02_RawBracketOrder` and the exact positive-scaling argument below.
-/

@[expose] public section

namespace Hilbert16.Certificate

open TemplateProgram

/-- All fixed decoded brackets have positive width and are strictly separated inside `(0, 22*S)`.

Source: `literature/source/verify_template.py`, lines 21–28, 117–121 and 127; the complete
`roots` field of `literature/source/hilbert16_367_roots.json`. The independent witness
convention is specified in `coord/PROOF_ROUTE.md`. DAG node: `R02_BracketOrderAcceptance`.

Proof. Let P be `WitnessData.bracketRaw`. For k in Fin 183, write l_k and r_k for the
left and right raw mantissas and eL_k and eR_k for their signed exponents.
`R02_RawBracketOrder` gives eL_k = eR_k = -82 and
0 < l_k < r_k < 22 * 2^82 at every index, together with
r_(j.castSucc) < l_(j.succ) for each j in Fin 182. These are conclusions to be proved
about the literal data, not assumptions added to the present theorem.

Set C = (2 : Int)^878 locally. It is positive: 2^0 = 1 > 0, and multiplication by
2 > 0 preserves positivity in the inductive step. The natural-power addition law gives
2^82 * C = 2^(82+878) = 2^960 = scale. That law follows by induction on the second
exponent using the recursive definition of powers and associativity.

For any raw endpoint (m, -82), `IntervalProgram.dyadic` computes the signed shift
-82 + 960 = 878. Since this is nonnegative and its natural conversion is 878, the
exact branch returns (m*C, m*C). Unfold `leftInterval` and `rightInterval` and use
the two raw exponent equalities. Therefore L_k = (l_k*C, l_k*C) and
U_k = (r_k*C, r_k*C), where L_k and U_k are the existing decoded intervals.
The rounded-division branch is not used for these fixed inputs.

Fix k. From l_k > 0 and C > 0, the lower endpoint l_k*C of L_k is positive.
Multiplying l_k < r_k by C > 0 gives L_k.high < U_k.low. Each decoded interval is
a singleton, so L_k.low <= L_k.high and U_k.low <= U_k.high hold by reflexivity.
Multiplying r_k < 22*2^82 by C and using associativity gives
U_k.high = r_k*C < (22*2^82)*C = 22*(2^82*C) = 22*scale.
For completeness, right multiplication by C > 0 preserves strict order because
a < b gives (b-a)*C > 0, hence b*C-a*C > 0. This proves every local bound.

For j in Fin 182, multiply r_(j.castSucc) < l_(j.succ) by the same positive C.
The singleton identities then give U_(j.castSucc).high < L_(j.succ).low.
These indices cover exactly the consecutive pairs (0,1) through (181,182).
Combine the local and adjacent conclusions. Every comparison is over the actual
integer endpoints of the existing decoder; no real enclosure or sign theorem is used.

Edge cases: zero is strictly below every left endpoint, and the upper bound 22*scale
is strict. Internal decoder endpoint order remains weak, permitting singletons.
The adjacent quantifier uses Fin 182 so that both casts lie in Fin 183, without a
predecessor at zero or a successor past index 182. The signed input exponent -82
is converted only after adding 960. This named theorem is the module's only proof
placeholder; the finite raw comparisons remain a separate proof obligation.
-/
theorem bracket_order_acceptance :
    (∀ k : Fin 183,
      0 < (leftInterval k).1 ∧
        (leftInterval k).1 ≤ (leftInterval k).2 ∧
        (leftInterval k).2 < (rightInterval k).1 ∧
        (rightInterval k).1 ≤ (rightInterval k).2 ∧
        (rightInterval k).2 < 22 * scale) ∧
    (∀ j : Fin 182, (rightInterval j.castSucc).2 < (leftInterval j.succ).1) := by
  let C : ℤ := 2 ^ (878 : ℕ)
  have hC : 0 < C := pow_pos (by decide) _
  have hscale : (2 : ℤ) ^ (82 : ℕ) * C = scale := by
    change (2 : ℤ) ^ (82 : ℕ) * 2 ^ (878 : ℕ) = 2 ^ (82 + 878 : ℕ)
    rw [pow_add]
  have decode (p : ℤ × ℤ) (he : p.2 = -82) :
      IntervalProgram.dyadic p = (p.1 * C, p.1 * C) := by
    rcases p with ⟨m, e⟩
    change e = -82 at he
    subst e
    rfl
  have left (k : Fin 183) : leftInterval k =
      ((WitnessData.bracketRaw k).1.1 * C, (WitnessData.bracketRaw k).1.1 * C) :=
    decode _ (raw_bracket_order.1 k).1
  have right (k : Fin 183) : rightInterval k =
      ((WitnessData.bracketRaw k).2.1 * C, (WitnessData.bracketRaw k).2.1 * C) :=
    decode _ (raw_bracket_order.1 k).2.1
  constructor
  · intro k
    obtain ⟨_, _, hl, hwidth, hu⟩ := raw_bracket_order.1 k
    rw [left k, right k]
    refine ⟨mul_pos hl hC, le_rfl, mul_lt_mul_of_pos_right hwidth hC, le_rfl, ?_⟩
    calc
      _ < (22 * (2 : ℤ) ^ (82 : ℕ)) * C := mul_lt_mul_of_pos_right hu hC
      _ = 22 * scale := by rw [mul_assoc, hscale]
  · intro j
    rw [right j.castSucc, left j.succ]
    exact mul_lt_mul_of_pos_right (raw_bracket_order.2 j) hC

end Hilbert16.Certificate
