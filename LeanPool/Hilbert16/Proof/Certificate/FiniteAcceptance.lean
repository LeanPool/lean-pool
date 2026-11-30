/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Certificate.TemplateProgram
public import LeanPool.Hilbert16.Proof.Certificate.ParameterAcceptance
public import LeanPool.Hilbert16.Proof.Certificate.OriginAcceptance
public import LeanPool.Hilbert16.Proof.Certificate.BracketOrderAcceptance
public import LeanPool.Hilbert16.Proof.Certificate.BracketSignsAcceptance
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Basic

/-!
# Closed acceptance statement for the independent finite witness

Source: `literature/source/verify_template.py`, lines 92–132, applied to
`literature/source/hilbert16_367_roots.json`; DAG node `R02_FiniteAcceptance`.
The independent 960-bit witness is authorized in `coord/PROOF_ROUTE.md`.

This module states that the existing integer program accepts exactly its fixed 49 parameter
pairs and 183 brackets. The statement has no hypotheses. Its proof is postponed to stage 3,
using the four component acceptance nodes and the ordered-fold argument below. A successful
external run, analytic enclosure, or a reference to the unavailable original attachment is
not a proof of this closed computation.
-/

@[expose] public section

namespace Hilbert16.Certificate

/-- The fixed independent witness passes every test of the concrete integer program.

Source: `literature/source/verify_template.py`, lines 94–127, and the complete fixed data
in `literature/source/hilbert16_367_roots.json`. DAG node: `R02_FiniteAcceptance`.

Proof. Write TP for `TemplateProgram`, S for `scale = 2^960`, and L_k and U_k for
`TP.leftInterval k` and `TP.rightInterval k`. All data and operations are the existing
definitions. Unfolding `TP.certificateAccepted` leaves the conjunction of `TP.parameterOK`,
`TP.originOK`, and `TP.bracketsOK`. The finite input types already fix the lengths at
49 parameter pairs and 183 brackets.

By `R02_ParameterAcceptance`, `TP.parameterOK = true`. By `R02_OriginAcceptance`,
`IntervalProgram.strictSign (TP.witnessH (0, 0) true) = some (-1)`. Substitute this equality
in the decidable equality defining `TP.originOK`; its result is true.

For each bracket k, `R02_BracketOrderAcceptance` gives
0 < L_k.low <= L_k.high < U_k.low <= U_k.high < 22*S. It also gives
U_j.high < L_(j+1).low for every one of the 182 adjacent pairs. At the first index the
previous right endpoint is zero, so its order test follows from the local bounds. At
index m+1, use the adjacent comparison U_m.high < L_(m+1).low and the four remaining
local bounds. Thus the order test in `TP.bracketOK` is true at precisely the previous
right endpoint used by the source loop; no predecessor is formed at index zero.

By `R02_BracketSignsAcceptance`, for each k there is an integer s equal to 1 or -1 such
that the value-mode strict signs on L_k and U_k are respectively `some (-s)` and `some s`,
and the derivative-mode strict sign on the whole outward hull (L_k.low, U_k.high) is
`some s`. Substitute these three equalities into `TP.signsOK`. Its successful match
leaves the true equalities (-s) = -s and s = s. Combining this with the preceding order
test proves `TP.bracketOK = true` at each index and its correct previous endpoint.

The list `List.ofFn (fun k : Fin 183 => k)` contains the indices 0 through 182 in order.
Induct on its processed prefix length m, with 0 <= m <= 183. The invariant is that
after zero entries the fold state is (0, true), and after m > 0 entries the state is
(U_(m-1).high, true). The zero case is the initializer in `TP.bracketsOK`. If m < 183,
the next index is m. Its bracket test at the current first component is true by the
two preceding paragraphs. The update is therefore (U_m.high, true && true), namely
(U_m.high, true), which is the invariant at m+1. At m = 183 the second projection is
true, proving `TP.bracketsOK = true`.

Rewrite the three factors of `TP.certificateAccepted` by these equalities. The result
is true && true && true = true. All four component theorems are unconditional statements
about the literal data, and their integer calculations must be checked by Lean's kernel.
The proof uses no real interval-soundness theorem, external-run premise, or native
evaluation axiom. It retains the existing 960-bit scale, 48 guarded Taylor updates,
signed floor/ceiling operations, multiplication association, and increasing-index folds.

Edge cases: the first previous endpoint is zero, the last processed index is 182, and
there are exactly 182 adjacent comparisons. A `none` sign is rejected; a prior failure
cannot be overwritten by a later success. The successful sign s may vary with k.
Derivative checks use the full outward hull, including its endpoints.
-/
theorem finite_acceptance : TemplateProgram.certificateAccepted = true := by
  open TemplateProgram in
  have hbracket (previousRight : ℤ) (k : Fin 183)
      (hp : previousRight < (leftInterval k).1) : bracketOK previousRight k = true := by
    obtain ⟨s, _, hL, hR, hD⟩ := bracket_signs_acceptance k
    have horder := (bracket_order_acceptance.1 k).2
    simp only [bracketOK, hL, hR, hD, signsOK, and_self, decide_true, Bool.and_true]
    exact decide_eq_true ⟨hp, horder⟩
  open TemplateProgram in
  let step : ℤ × Bool → Fin 183 → ℤ × Bool := fun state k ↦
    ((rightInterval k).2, state.2 && bracketOK state.1 k)
  open TemplateProgram in
  let previous (n : ℕ) (hn : n ≤ 183) : ℤ :=
    if hz : n = 0 then 0 else (rightInterval ⟨n - 1, by omega⟩).2
  have hfold (n : ℕ) (hn : n ≤ 183) :
      (List.ofFn (fun i : Fin n ↦ (⟨i.val, by omega⟩ : Fin 183))).foldl step (0, true) =
        (previous n hn, true) := by
    induction n with
    | zero => simp only [List.ofFn_zero, List.foldl_nil, previous, dite_eq_left rfl]
    | succ n ih =>
      have hnlt : n < 183 := by omega
      have hnle : n ≤ 183 := by omega
      have hp : previous n hnle < (TemplateProgram.leftInterval ⟨n, hnlt⟩).1 := by
        cases n with
        | zero =>
          exact (bracket_order_acceptance.1 0).1
        | succ m =>
          have hm : m < 182 := by omega
          simpa only [previous, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            using (show (TemplateProgram.rightInterval (⟨m, by omega⟩ : Fin 183)).2 <
                (TemplateProgram.leftInterval (⟨m + 1, hnlt⟩ : Fin 183)).1 from
              bracket_order_acceptance.2 ⟨m, hm⟩)
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_concat]
      change step
        ((List.ofFn (fun i : Fin n ↦ (⟨i.val, by omega⟩ : Fin 183))).foldl step (0, true))
        ⟨n, hnlt⟩ = (previous (n + 1) hn, true)
      rw [ih hnle]
      change ((TemplateProgram.rightInterval ⟨n, hnlt⟩).2,
        true && TemplateProgram.bracketOK (previous n hnle) ⟨n, hnlt⟩) =
          (previous (n + 1) hn, true)
      rw [hbracket _ _ hp]
      simp only [Bool.and_self, previous, Nat.succ_ne_zero, ↓reduceDIte,
        Nat.add_sub_cancel]
  have hbrackets : TemplateProgram.bracketsOK = true := by
    have h := hfold 183 (by omega)
    have hindices :
        List.ofFn (fun i : Fin 183 ↦ (⟨i.val, i.isLt⟩ : Fin 183)) = List.ofFn id := by
      congr 1
    rw [hindices] at h
    unfold TemplateProgram.bracketsOK
    exact congrArg Prod.snd h
  have horigin : TemplateProgram.originOK = true := origin_boolean_acceptance
  rw [TemplateProgram.certificateAccepted, parameter_acceptance, horigin, hbrackets]
  rfl

end Hilbert16.Certificate
