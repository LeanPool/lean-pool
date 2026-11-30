/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.EvalAppend
public import LeanPool.Hilbert16.Proof.PositiveWord.ExponentAppend
public import Mathlib.Data.List.GetD

/-!
# Identity padding and nominal prefix exponents

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 255 and
269–280. DAG node: `G11_IdentityPadding`.

These formulas apply to every word, including the empty word. Padding preserves all
prefixes until the original word ends and then repeats its final value. No positivity
assumption is needed for these equalities; legality is preserved on any set.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

/-- An identity tail acts trivially. Source: §2.4, identity padding at line 255.
Proof: induction on its length, using the total identity `x ^ (1 : ℝ) = x`. -/
theorem eval_replicate_identity (n : ℕ) (x : ℝ) :
    eval (List.replicate n ⟨0, 1, 1, zero_lt_one, zero_lt_one⟩) x = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simpa [eval, PowerSegment.eval, List.replicate_succ] using ih x

/-- Adding identities preserves every prefix value, even beyond either list's length.
Source: §2.4, line 255. Proof: take distributes over append; the remaining replicated
identity tail acts trivially. -/
theorem prefixEval_append_identity (W : PositiveWord) (n k : ℕ) (x : ℝ) :
    prefixEval (W ++ List.replicate n ⟨0, 1, 1, zero_lt_one, zero_lt_one⟩) k x =
      W.prefixEval k x := by
  simp only [prefixEval, List.take_append, List.take_replicate, eval_append,
    eval_replicate_identity]

/-- Identity padding preserves evaluation, exponent product and legality, and has the
requested length when it is at least the original length. Source: §2.4, line 255 and
lines 269–280. Proof: evaluate the identity tail by induction; its exponent fold is
constantly one. Prefixes past the old length equal the old final prefix, giving both
implications for legality. The length identity is natural-number subtraction. -/
theorem identity_padding (W : PositiveWord) (S : ℕ) (hS : W.length ≤ S) :
    let V := W ++ List.replicate (S - W.length) ⟨0, 1, 1, zero_lt_one, zero_lt_one⟩
    V.length = S ∧ V.eval = W.eval ∧ V.exponentProduct = W.exponentProduct ∧
      ∀ K : Set ℝ, V.LegalOn K ↔ W.LegalOn K := by
  dsimp only
  have hlen : (W ++ List.replicate (S - W.length)
      (⟨0, 1, 1, zero_lt_one, zero_lt_one⟩ : PowerSegment)).length = S := by
    simp only [List.length_append, List.length_replicate]
    omega
  have hprod (n : ℕ) : exponentProduct
      (List.replicate n ⟨0, 1, 1, zero_lt_one, zero_lt_one⟩) = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [exponentProduct, List.replicate_succ] using ih
  refine ⟨hlen, ?_, ?_, ?_⟩
  · funext x
    exact (eval_append _ _ x).trans (eval_replicate_identity _ _)
  · rw [exponentProduct_append, hprod, mul_one]
  · intro K
    constructor
    · intro h x hx k hk
      rw [← prefixEval_append_identity W (S - W.length)]
      exact h x hx k (by rw [hlen]; omega)
    · intro h x hx k _
      rw [prefixEval_append_identity]
      by_cases hk : k ≤ W.length
      · exact h x hx k hk
      · simpa [prefixEval, List.take_of_length_le (by omega : W.length ≤ k)] using
          h x hx W.length le_rfl

/-- Exponent products of all words are positive. Source: the positive ratios in §1.1,
line 56 and the scale exponents in §2.4. Proof: induction on the fold accumulator,
using the strict positivity of each segment's exponent. -/
theorem exponentProduct_pos (W : PositiveWord) : 0 < W.exponentProduct := by
  have h : ∀ (V : PositiveWord) (a : ℝ), 0 < a →
      0 < V.foldl (fun p s ↦ p * s.nu) a := by
    intro V
    induction V with
    | nil => exact fun _ ha ↦ ha
    | cons s V ih => exact fun a ha ↦ ih (a * s.nu) (mul_pos ha s.nu_pos)
  exact h W 1 zero_lt_one

/-- Nominal prefix exponents obey the source recurrence. The default is irrelevant
for an index inside the word. Source: §2.4, line 274.
Proof: the next prefix is the old prefix followed by its next segment; exponent
products multiply under append, and real multiplication commutes. -/
theorem exponentProduct_take_succ (W : PositiveWord) (k : ℕ) (hk : k < W.length)
    (default : PowerSegment) :
    exponentProduct (W.take (k + 1)) = (W.getD k default).nu * exponentProduct (W.take k) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, exponentProduct_append,
    List.getD_eq_getElem W default hk]
  simp [exponentProduct, mul_comm]

/-- Prefix evaluation is the fold over the successive indexed segments, on every
valid prefix. Source: the traversal order in §1.1 and the finite composition in §2.4.
Proof: induction on the prefix length. Taking one more element and extending the range
both append the same segment, so the evaluation recurrences agree. -/
theorem prefixEval_eq_range_fold (W : PositiveWord) (default : PowerSegment)
    (k : ℕ) (hk : k ≤ W.length) (x : ℝ) :
    W.prefixEval k x =
      (List.range k).foldl (fun y j ↦ (W.getD j default).eval y) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < W.length := by omega
    simp only [prefixEval, List.take_add_one, List.getElem?_eq_getElem hlt,
      Option.toList_some, eval_append]
    simp only [eval, List.foldl_cons, List.foldl_nil]
    rw [List.range_succ, List.foldl_append]
    simpa only [prefixEval, eval, List.foldl_cons, List.foldl_nil,
      List.getD_eq_getElem W default hlt] using
      congrArg (fun y ↦ W[k].eval y) (ih (by omega))

end Hilbert16.PositiveWord
