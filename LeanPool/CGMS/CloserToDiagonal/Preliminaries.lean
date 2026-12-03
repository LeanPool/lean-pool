/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.Book.Basic
import LeanPool.CGMS.FarFromDiagonal.GoodCliques
import LeanPool.CGMS.ForMathlib.Combinatorics
import LeanPool.CGMS.ForMathlib.SimpleGraph

/-!
# The setup for Theorem 10.1: binomial bounds, the case split on `γ'` and the central vertex

Theorem 10.1 of the paper (`Closer_10_1` in Isabelle) is the lemma for the colouring "closer to the
diagonal", where `γ := l/(k+l) > 1/10`. As in Theorem 9.1, the proof grows a cardinality-maximal
good Blue clique `W` (here capped at `max_m`), lets `U` be its common Blue neighbourhood, and
then recurses either into Lemma 10.2 or into Theorem 9.1 according to the size of
`γ' := (l-m)/(k+l-m)`. This file collects the supporting facts for that argument that do not
depend on the book machinery: the binomial bound `choose_ge_div_pow`, the bound `card U > l+1`
(`closer101_cardU_gt`), the quantity `maxM` and the case split `closer101_gammaPrime_cases`, the
capped extremal clique `exists_max_isGoodClique101_capped` (for the bare-product notion
`isGoodClique101`), and the central-vertex lemma `closer101_central_vertex`.

This file translates part of the Isabelle theory `Closer_To_Diagonal.thy` (lines 232–809) from
L. C. Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.choose_ge_div_pow`: the binomial bound `n.choose r ≥ (n/r)^r`.
* `CGMS.closer101_cardU_induction`: the `q`-induction inside `cardU_gt`.
* `CGMS.NoCliques.closer101_cardU_gt`: the bound `card U > l+1`.
* `CGMS.closer101_small_gap_for_next`: the bound `1/10 - 1/k ≤ γ'`.
* `CGMS.closer101_gammaPrime_cases`: the case split `γ' ≥ 1/10` or `1/10-1/k ≤ γ' ≤ 1/10`.
* `CGMS.NoCliques.isGoodClique101`: the notion of good clique used in `Closer_10_1`.
* `CGMS.NoCliques.exists_max_isGoodClique101_capped`: a cardinality-maximal capped good clique.
* `CGMS.NoCliques.closer101_central_vertex`: the central-vertex lemma.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `n.choose r ≥ (n/r)^r`

A general, reusable real-valued lower bound on binomial coefficients, needed for the `cardU_gt`
induction of `Closer_10_1` (`Closer_To_Diagonal.thy` lines 533–590), whose base case rests on
Isabelle's `gbinomial_ge_n_over_k_pow_k`. Mathlib has no such lemma (the module docstring of
`Mathlib.Data.Nat.Choose.Bounds` notes that the bound `n^r/r^r ≤ n.choose r` is not yet there),
and the closest existing lemma (`Nat.pow_le_choose`, shaped `((n+1-r)^r)/r! ≤ n.choose r`) is
strictly weaker.
-/

section ChooseGeDivPow

namespace CGMS

open Finset


end CGMS

end ChooseGeDivPow

/-!
### `cardU_gt`

Lean counterpart of Isabelle's `cardU_gt` (`Closer_To_Diagonal.thy` lines 533–590), inside
`Closer_10_1`'s case `γ>1/10`: `card U > l+1` (hence `>1`), needed by both branches of the
`γ'_cases` split. It is proved by a fresh induction on `q` from `q₀ := k/10` up to `l`
(Isabelle's `nat_induct_at_least`, here Mathlib's `Nat.le_induction`, as in `far91_induction`),
establishing `l + (l+1-q) ≤ (k+q).choose q / exp(δk)` (`δ := γ/40`) for every such `q`, then
instantiating at `q := l-m`.
-/

section Closer101CardUBase

namespace CGMS

/-- **`Big101a`**: `2+k/2 ≤ exp(2⌊k/10⌋-k/200)`, with `⌊k/10⌋`
represented as `k/10` (nat division, exactly equal to the real floor).
Lean counterpart of Isabelle's `Big101a` (`Closer_To_Diagonal.thy` line
232). -/
@[expose] def Big101a (k : ℕ) : Prop :=
  (2 : ℝ) + (k : ℝ) / 2 ≤ Real.exp (((k / 10 : ℕ) : ℝ) * 2 - (k : ℝ) / 200)

/-- **`ln 10 ≥ 2`**. Lean counterpart of Isabelle's `approximation 5`
call (`Closer_To_Diagonal.thy` line 540). -/
@[expose] def NumericLog10 : Prop := (2 : ℝ) ≤ Real.log 10

/-- **`cardU_gt`'s base case** (`q = k/10`). Lean counterpart of
Isabelle's `Closer_To_Diagonal.thy` lines 536–567. -/
private theorem closer101_cardU_base {k l : ℕ} (hk36 : 36 ≤ k) (hl4k : 4 * l ≤ k)
    (hbig101a : Big101a k) (hln10 : NumericLog10)
    (hγ15 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 5) :
    (l : ℝ) + ((l + 1 - k / 10 : ℕ) : ℝ) ≤
      (((k + k / 10).choose (k / 10) : ℕ) : ℝ) /
        Real.exp (((l : ℝ) / ((k : ℝ) + l) / 40) * k) := by
  set q0 := k / 10 with hq0def
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hq0pos : 0 < q0 := by omega
  have hq0R : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0pos
  have hq0le : (q0 : ℝ) ≤ (k : ℝ) / 10 := Nat.cast_div_le
  have hl4kR : (4 : ℝ) * l ≤ k := by exact_mod_cast hl4k
  have hA : (l : ℝ) + ((l + 1 - q0 : ℕ) : ℝ) ≤ 2 + (k : ℝ) / 2 := by
    have : ((l + 1 - q0 : ℕ) : ℝ) ≤ (l : ℝ) + 1 := by
      exact_mod_cast (by omega : l + 1 - q0 ≤ l + 1)
    linarith
  have hXpos : (0 : ℝ) < 10 + 10 * (q0 : ℝ) / k := by positivity
  -- `exp(q₀·ln 10) ≤ (10+10q₀/k)^q₀`
  have hE : Real.exp ((q0 : ℝ) * Real.log 10) ≤ (10 + 10 * (q0 : ℝ) / k) ^ q0 := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hXpos, mul_comm (Real.log _)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) ?_)
      (Nat.cast_nonneg q0))
    have : (0 : ℝ) ≤ 10 * (q0 : ℝ) / k := by positivity
    linarith
  -- `(10+10q₀/k)^q₀ = ((k+q₀)/(k/10))^q₀ ≤ ((k+q₀)/q₀)^q₀ ≤ (k+q₀).choose q₀`
  have hH : (10 + 10 * (q0 : ℝ) / k) ^ q0 ≤ (((k : ℝ) + q0) / (q0 : ℝ)) ^ q0 := by
    rw [show (10 : ℝ) + 10 * (q0 : ℝ) / k = ((k : ℝ) + q0) / ((k : ℝ) / 10) by field_simp]
    refine pow_le_pow_left₀ (by positivity) ?_ q0
    rw [div_le_div_iff₀ (by positivity) hq0R]
    nlinarith
  have hI : (((k : ℝ) + q0) / (q0 : ℝ)) ^ q0 ≤ (((k + q0).choose q0 : ℕ) : ℝ) := by
    have := choose_ge_div_pow (n := k + q0) (r := q0) hq0pos (by omega)
    rwa [show ((k + q0 : ℕ) : ℝ) = (k : ℝ) + q0 by push_cast; ring] at this
  -- `l + (l+1-q₀) ≤ (k+q₀).choose q₀ · exp(-k/200)`
  have hcombine : (l : ℝ) + ((l + 1 - q0 : ℕ) : ℝ) ≤
      (((k + q0).choose q0 : ℕ) : ℝ) * Real.exp (-(k : ℝ) / 200) :=
    calc _ ≤ 2 + (k : ℝ) / 2 := hA
      _ ≤ Real.exp ((q0 : ℝ) * 2 - (k : ℝ) / 200) := hbig101a
      _ ≤ Real.exp ((q0 : ℝ) * Real.log 10 - (k : ℝ) / 200) :=
          Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left hln10 (Nat.cast_nonneg q0)])
      _ = Real.exp ((q0 : ℝ) * Real.log 10) * Real.exp (-(k : ℝ) / 200) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (10 + 10 * (q0 : ℝ) / k) ^ q0 * Real.exp (-(k : ℝ) / 200) := by gcongr
      _ ≤ (((k : ℝ) + q0) / (q0 : ℝ)) ^ q0 * Real.exp (-(k : ℝ) / 200) := by gcongr
      _ ≤ _ := by gcongr
  -- `exp(-k/200) ≤ exp(-δk)`, hence `choose · exp(-k/200) ≤ choose / exp(δk)`
  have hδk : ((l : ℝ) / ((k : ℝ) + l) / 40) * k ≤ (k : ℝ) / 200 := by
    linarith [mul_le_mul_of_nonneg_right hγ15 hkR.le]
  have hfinal : (((k + q0).choose q0 : ℕ) : ℝ) * Real.exp (-(k : ℝ) / 200) ≤
      (((k + q0).choose q0 : ℕ) : ℝ) / Real.exp (((l : ℝ) / ((k : ℝ) + l) / 40) * k) := by
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith) :
      Real.exp (-(k : ℝ) / 200) ≤ Real.exp (-(((l : ℝ) / ((k : ℝ) + l) / 40) * k)))
      (Nat.cast_nonneg ((k + q0).choose q0) : (0 : ℝ) ≤ _)
    rwa [Real.exp_neg, ← div_eq_mul_inv] at this
  linarith

end CGMS

end Closer101CardUBase

/-!
### `cardU_gt`'s induction

Lean counterpart of Isabelle's induction inside `cardU_gt` (`Closer_To_Diagonal.thy` lines
533–573, inside `Closer_10_1`'s case `γ>1/10`): it extends `closer101_cardU_base` (the base case at
`q=k/10`) to every `q` with `k/10 ≤ q ≤ l`, via `Nat.le_induction` (the same combinator as in
`far91_induction`, for Isabelle's `nat_induct_at_least`).
-/

section Closer101CardUInduction

namespace CGMS

/-- **`cardU_gt`'s induction**: `l+(l+1-q) ≤ (k+q).choose q / exp(δk)`
for every `q` with `k/10 ≤ q ≤ l`. Lean counterpart of Isabelle's
`Closer_To_Diagonal.thy` lines 533–573. -/
private theorem closer101_cardU_induction {k l : ℕ} (hk36 : 36 ≤ k) (hl4k : 4 * l ≤ k)
    (hbig101a : Big101a k) (hln10 : NumericLog10)
    (hγ15 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 5) :
    ∀ q, k / 10 ≤ q → q ≤ l →
      (l : ℝ) + ((l + 1 - q : ℕ) : ℝ) ≤
        ((k + q).choose q : ℝ) / Real.exp (((l : ℝ) / ((k : ℝ) + l) / 40) * k) := by
  intro q hq1
  induction q, hq1 using Nat.le_induction with
  | base => intro _; exact closer101_cardU_base hk36 hl4k hbig101a hln10 hγ15
  | succ q hq ih =>
    intro hqsucc
    have h1 : ((l + 1 - (q + 1) : ℕ) : ℝ) ≤ ((l + 1 - q : ℕ) : ℝ) := by
      exact_mod_cast (by omega : l + 1 - (q + 1) ≤ l + 1 - q)
    have h2 : (k + q).choose q ≤ (k + (q + 1)).choose (q + 1) := by
      have := Nat.choose_succ_succ' (k + q) q
      rw [show k + (q + 1) = k + q + 1 by omega]
      omega
    have h3 := div_le_div_of_nonneg_right (by exact_mod_cast h2 :
      ((k + q).choose q : ℝ) ≤ ((k + (q + 1)).choose (q + 1) : ℝ))
      (Real.exp_pos (((l : ℝ) / ((k : ℝ) + l) / 40) * k)).le
    linarith [ih (by omega)]

end CGMS

end Closer101CardUInduction

/-!
### `small_gap_for_next`

Lean counterpart of Isabelle's `small_gap_for_next` (`Closer_To_Diagonal.thy` lines 503–514,
credited there to "Bhavik"), used inside `Closer_10_1`'s case `γ > 1/10`, sub-case `m = max_m`:
given `k/9 - 1 ≤ l - m` (`§`, derived from the floor bound in `max_m`), it shows
`1/10 - 1/k ≤ γ'` (`γ' := (l-m)/(k+l-m)`).
-/

section Closer101SmallGap

namespace CGMS

/-- **`small_gap_for_next`**: `1/10 - 1/k ≤ γ'` given `k/9-1 ≤ l-m`
(stated denominator-cleared as `k-9 ≤ 9(l-m)`) and `36 ≤ k`. Lean
counterpart of Isabelle's `small_gap_for_next` (`Closer_To_Diagonal.thy`
lines 503–514). -/
private theorem closer101_small_gap_for_next {k l m : ℕ} (hk36 : 36 ≤ k) (hml : m < l)
    (hsection : (k : ℝ) - 9 ≤ 9 * ((l : ℝ) - m)) :
    (1 : ℝ) / 10 - 1 / k ≤ ((l : ℝ) - m) / ((k : ℝ) + l - m) := by
  have hk36R : (36 : ℝ) ≤ k := by exact_mod_cast hk36
  have hkR : (0 : ℝ) < k := by linarith
  have hlmR : (0 : ℝ) < (l : ℝ) - m := by
    have hmlR : (m : ℝ) < l := by exact_mod_cast hml
    linarith
  have hk9 : (0 : ℝ) < 10 * (k : ℝ) - 9 := by linarith
  have hkx : (0 : ℝ) < (k : ℝ) + l - m := by linarith
  have step1 : (1 : ℝ) / 10 - 1 / k ≤ ((k : ℝ) - 9) / (10 * (k : ℝ) - 9) := by
    rw [div_sub_div _ _ (by norm_num : (10 : ℝ) ≠ 0) (by positivity : (k : ℝ) ≠ 0),
      div_le_div_iff₀ (by positivity) hk9]
    nlinarith
  have step2 : ((k : ℝ) - 9) / (10 * (k : ℝ) - 9) ≤ ((l : ℝ) - m) / ((k : ℝ) + l - m) := by
    rw [div_le_div_iff₀ hk9 hkx]
    nlinarith [hsection]
  linarith [step1, step2]

end CGMS

end Closer101SmallGap

/-!
### `max_m` and the unified `γ' ≥ 1/10 - 1/k` bound

Lean counterpart of Isabelle's `max_m` (`Closer_To_Diagonal.thy` line 395) and the derived fact
`110` (line 519), inside `Closer_10_1`'s case `γ > 1/10`.
-/

section Closer101MaxM

namespace CGMS

/-- **`max_m`**: `⌊l - k/9⌋₊ + 1`. Lean counterpart of Isabelle's
`max_m := Suc (nat⌊l - k/9⌋)` (`Closer_To_Diagonal.thy` line 395). -/
noncomputable def maxM (l k : ℕ) : ℕ := ⌊(l : ℝ) - (k : ℝ) / 9⌋₊ + 1

/-- **`l - k/9 ≤ max_m`**. Lean counterpart of the first `maxm_bounds`
conjunct (`Closer_To_Diagonal.thy` line 397). -/
theorem maxM_ge (l k : ℕ) : (l : ℝ) - (k : ℝ) / 9 ≤ (maxM l k : ℝ) := by
  unfold maxM
  push_cast
  linarith [Nat.lt_floor_add_one ((l : ℝ) - (k : ℝ) / 9)]

/-- **`max_m ≤ l+1-k/9`**. Lean counterpart of the second `maxm_bounds`
conjunct (`Closer_To_Diagonal.thy` line 397), given `k ≤ 9l` (so the
floored quantity is nonnegative). -/
theorem maxM_le {l k : ℕ} (hk9l : (k : ℝ) ≤ 9 * l) :
    (maxM l k : ℝ) ≤ (l : ℝ) + 1 - (k : ℝ) / 9 := by
  unfold maxM
  push_cast
  have hx0 : (0 : ℝ) ≤ (l : ℝ) - (k : ℝ) / 9 := by linarith
  linarith [Nat.floor_le hx0]

/-- **`110`: `1/10 - 1/k ≤ γ'`**, where `γ' := (l-m)/(k+l-m)`. Lean
counterpart of Isabelle's `110` (`Closer_To_Diagonal.thy` line 519),
derived directly from `m ≤ max_m` (`W`'s own membership condition in the
capped `GC`) without the finer `m < max_m`/`m = max_m` case split. -/
theorem closer101_gammaPrime_110 {l k m : ℕ} (hk36 : 36 ≤ k) (hml : m < l)
    (hk9l : (k : ℝ) ≤ 9 * l) (hmmax : m ≤ maxM l k) :
    (1 : ℝ) / 10 - 1 / k ≤ ((l : ℝ) - m) / ((k : ℝ) + l - m) := by
  apply closer101_small_gap_for_next hk36 hml
  have h := maxM_le (l := l) (k := k) hk9l
  have hmR : (m : ℝ) ≤ (maxM l k : ℝ) := by exact_mod_cast hmmax
  linarith [h, hmR]

end CGMS

end Closer101MaxM

/-!
### `γ'` vs `1/10`: the real case split

Lean counterpart of Isabelle's `γ'_cases` disjunction (`Closer_To_Diagonal.thy` lines 415–518,
inside `Closer_10_1`'s case `γ > 1/10`): `m < max_m` gives `γ' ≥ 1/10`, while `m = max_m` gives
`1/10 - 1/k ≤ γ' ≤ 1/10`.
-/

section Closer101GammaPrimeCases

namespace CGMS

/-- **`γ' ≥ 1/10`**, given `9(l-m) ≥ k` (Isabelle's `m<max_m` case,
lines 495–498, via `l-m ≥ k/9`). -/
theorem closer101_gammaPrime_ge_tenth {k l m : ℕ} (hml : m < l)
    (hx : (k : ℝ) ≤ 9 * ((l : ℝ) - m)) :
    (1 : ℝ) / 10 ≤ ((l : ℝ) - m) / ((k : ℝ) + l - m) := by
  have hmR : (m : ℝ) < l := by exact_mod_cast hml
  have hlmR : (0 : ℝ) < (l : ℝ) - m := by linarith
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) + l - m)]
  linarith

/-- **`γ' ≤ 1/10`**, given `9(l-m) ≤ k` (Isabelle's `m=max_m` case,
lines 501–502, via `l-m ≤ k/9`). -/
theorem closer101_gammaPrime_le_tenth {k l m : ℕ} (hml : m < l)
    (hx : 9 * ((l : ℝ) - m) ≤ (k : ℝ)) :
    ((l : ℝ) - m) / ((k : ℝ) + l - m) ≤ 1 / 10 := by
  have hmR : (m : ℝ) < l := by exact_mod_cast hml
  have hlmR : (0 : ℝ) < (l : ℝ) - m := by linarith
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) + l - m)]
  linarith

/-- **The `γ'_cases` disjunction**: either `γ' ≥ 1/10` (`m < max_m`), or
`1/10-1/k ≤ γ' ≤ 1/10` (`m = max_m`). Lean counterpart of Isabelle's
`γ'_cases` (`Closer_To_Diagonal.thy` lines 415–518), derived directly
from `m ≤ max_m` (the `GC`-membership condition of `W`) via
`lt_or_eq_of_le` rather than Isabelle's `clique_cases`/`max53`
route (which re-derives `m ≤ max_m` from a fresh contradiction argument
each time; here the capped extremal-clique lemma `exists_max_isGoodClique101_capped`
already gives it directly as part of the construction of `W`). -/
private theorem closer101_gammaPrime_cases {l k m : ℕ} (hk36 : 36 ≤ k) (hml : m < l)
    (hk9l : (k : ℝ) ≤ 9 * l) (hmmax : m ≤ maxM l k) :
    (1 : ℝ) / 10 ≤ ((l : ℝ) - m) / ((k : ℝ) + l - m) ∨
      ((1 : ℝ) / 10 - 1 / k ≤ ((l : ℝ) - m) / ((k : ℝ) + l - m) ∧
        ((l : ℝ) - m) / ((k : ℝ) + l - m) ≤ 1 / 10) := by
  rcases lt_or_eq_of_le hmmax with hlt | heq
  · -- `m < max_m`: `m+1 ≤ max_m ≤ l+1-k/9`, so `k ≤ 9(l-m)`.
    left
    have hmR : (m : ℝ) + 1 ≤ (maxM l k : ℝ) := by exact_mod_cast hlt
    have h := maxM_le (l := l) (k := k) hk9l
    exact closer101_gammaPrime_ge_tenth hml (by linarith)
  · -- `m = max_m`: `l-k/9 ≤ max_m = m`, so `9(l-m) ≤ k`.
    right
    have hmR : (m : ℝ) = (maxM l k : ℝ) := by exact_mod_cast heq
    have h := maxM_ge l k
    refine ⟨closer101_gammaPrime_110 hk36 hml hk9l hmmax, closer101_gammaPrime_le_tenth hml ?_⟩
    linarith

end CGMS

end Closer101GammaPrimeCases

/-!
### A cardinality-capped maximal good clique, for `Closer_10_1`

Lean counterpart of Isabelle's `GC`/`W`/`MaxW`/`max53` extremal-clique step inside `Closer_10_1`'s
case `γ > 1/10` (`Closer_To_Diagonal.thy` lines 345–426).
-/

section IsGoodCliqueCapped

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques)

/-- **`is_good_clique` (`Closer_10_1`'s own, bare-product version)**: a
Blue clique `K` whose common Blue-neighbourhood has size `≥ i ·
(∏_{j<|K|}(P.l-j)/(P.k+P.l-j)) - |K|`. There is *no* `(1+1/15)^{|K|}`
factor, unlike `NoCliques.isGoodClique` (that of `Far_9_1`). Lean
counterpart of Isabelle's locally-redefined `is_good_clique`
(`Closer_To_Diagonal.thy` lines 388–391, inside `Closer_10_1`'s case
`γ>1/10`). -/
@[expose] noncomputable def isGoodClique101 (i : ℕ) (K : Finset P.V) : Prop :=
  P.Blue.IsClique K ∧
    (i : ℝ) * (∏ j ∈ Finset.range K.card, ((P.l : ℝ) - j) / ((P.k : ℝ) + P.l - j)) - K.card ≤
      ((Finset.univ.filter (fun v => ∀ w ∈ K, P.Blue.Adj v w)).card : ℝ)

/-- **A `101`-good clique is smaller than `l`.** Same proof as `isGoodClique_card_lt`
(for `Far_9_1`), since it never depends on the specific
lower-bound-ratio scaling, only on `noBlueClique`. -/
theorem isGoodClique101_card_lt {i : ℕ} {K : Finset P.V}
    (hgood : P.isGoodClique101 i K) : K.card < P.l := by
  by_contra hge
  push Not at hge
  apply P.noBlueClique
  have hclique : P.Blue.IsNClique K.card K := ⟨hgood.1, rfl⟩
  obtain ⟨K', -, hK'⟩ := exists_subclique_of_isNClique hclique hge
  exact ⟨K', hK'⟩

/-- **The empty clique is `101`-good**, provided `i ≤ n`: the bare
product at `m=0` is an empty product, `= 1`, as in `isGoodClique_empty`
(for `Far_9_1`). -/
theorem isGoodClique101_empty {i : ℕ} (hi : i ≤ P.n) : P.isGoodClique101 i ∅ := by
  refine ⟨by simp, ?_⟩
  simpa using hi

open Classical in
/-- **A cardinality-maximal, `maxM`-capped `101`-good clique exists**,
provided `i ≤ n`. Lean counterpart of Isabelle's extraction of `W` via
`Max (card ' GC)` with `GC` capped at `max_m` (`Closer_To_Diagonal.thy`
lines 396–410). -/
theorem exists_max_isGoodClique101_capped {i maxM : ℕ} (hi : i ≤ P.n) :
    ∃ W : Finset P.V, P.isGoodClique101 i W ∧ W.card ≤ maxM ∧
      ∀ K : Finset P.V, P.isGoodClique101 i K → K.card ≤ maxM → K.card ≤ W.card := by
  classical
  set GC : Finset (Finset P.V) :=
    Finset.univ.filter (fun K => P.isGoodClique101 i K ∧ K.card ≤ maxM) with hGCdef
  have hne : GC.Nonempty :=
    ⟨∅, by
      rw [hGCdef, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, P.isGoodClique101_empty hi, Nat.zero_le _⟩⟩
  obtain ⟨W, hWGC, hWmax⟩ := GC.exists_max_image Finset.card hne
  rw [hGCdef, Finset.mem_filter] at hWGC
  refine ⟨W, hWGC.2.1, hWGC.2.2, fun K hK hKmax => hWmax K ?_⟩
  rw [hGCdef, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hK, hKmax⟩

end NoCliques

end CGMS

end IsGoodCliqueCapped

/-!
### `n·(bare U_lower_bound_ratio)(m) > l+1+m`

Lean counterpart of the intermediate fact `U_MINUS_M` inside the step of `Closer_To_Diagonal.thy`
that Paulson describes as a "huge effort just to show that `U` is nontrivial" (lines 533–588,
inside `Closer_10_1`'s case `γ>1/10`). It is the same combination of
`closer101_cardU_induction` with `kl_choose` and the bound `n·exp(δk) > (k+l choose l)` that
`closer101_cardU_gt` uses internally (as its own `hfin`), but exposed here on its own, before the
final step converting it to a `card U` bound. It is needed separately by the `Closer_10_2`
recursion in case 1 of `Closer_10_1` (`Closer_To_Diagonal.thy` line 587/704), which uses this exact
intermediate quantity directly rather than going through `card U`.
-/

section Closer101NUlbGtL1m

namespace CGMS

/-- **`n·(bare ULBR)(m) > l+1+m`**. Lean counterpart of Isabelle's
`U_MINUS_M` (`Closer_To_Diagonal.thy` line ~587), the same content as
the internal `hfin` of `closer101_cardU_gt`, exposed standalone, given
`k/10 ≤ l-m` (however the caller established it). -/
theorem closer101_n_ulb_gt_l1m {l k m n : ℕ} (hml : m < l)
    (hk36 : 36 ≤ k) (hl4k : 4 * l ≤ k) (hbig101a : Big101a k) (hln10 : NumericLog10)
    (hγ15 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 5)
    (hk10le : k / 10 ≤ l - m)
    (hnexp_gt : ((k + l).choose l : ℝ) <
      (n : ℝ) * Real.exp (((l : ℝ) / ((k : ℝ) + l) / 40) * k)) :
    (l : ℝ) + 1 + m < (n : ℝ) * ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i) := by
  have hmlR : (m : ℝ) < l := by exact_mod_cast hml
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hind := closer101_cardU_induction hk36 hl4k hbig101a hln10 hγ15 (l - m) hk10le (by omega)
  rw [show l + 1 - (l - m) = m + 1 by omega] at hind
  push_cast at hind
  have hklchoose := kl_choose l k m hml
  rw [show k + l - m = k + (l - m) by omega] at hklchoose
  have hPMpos : (0 : ℝ) < ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i) :=
    Finset.prod_pos fun i hi => by
      have : (i : ℝ) < l := by exact_mod_cast (Finset.mem_range.1 hi).trans hml
      exact div_pos (by linarith) (by linarith)
  rw [show ((k + (l - m)).choose (l - m) : ℝ) = ((k + l).choose l : ℝ) *
      ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i) by rw [hklchoose]; field_simp,
    mul_div_right_comm] at hind
  have hdiv : ((k + l).choose l : ℝ) / Real.exp (((l : ℝ) / ((k : ℝ) + l) / 40) * k) <
      (n : ℝ) := by
    rw [div_lt_iff₀ (Real.exp_pos _)]
    linarith
  linarith [mul_lt_mul_of_pos_right hdiv hPMpos]

end CGMS

end Closer101NUlbGtL1m

/-!
### `cardU_gt`'s final assembly

Lean counterpart of Isabelle's `cardU_gt` (`Closer_To_Diagonal.thy` lines 519–590, inside
`Closer_10_1`'s case `γ>1/10`): `card U > l+1` (hence `>1`), combining
`closer101_cardU_induction` (instantiated at `q := l-m`, needing `k/10 ≤ l-m`, which is derived
here from `closer101_gammaPrime_110` and a `Big101b` pass-through fact, lines 519–529) with
`kl_choose` and the `nexp_gt` of `closer101_preamble_gt_tenth`, and finally with the defining
inequality of `isGoodClique101` for `W` (`cardU`, `Closer_To_Diagonal.thy` line 454).
-/

section Closer101CardUGt

namespace CGMS

open SimpleGraph

/-- **`Big101b`**: `k²-10k > (k/10)·(10+9k)`. Lean counterpart of
Isabelle's `Big101b` (`Closer_To_Diagonal.thy` line 234). -/
@[expose] def Big101b (k : ℕ) : Prop :=
  (k : ℝ) ^ 2 - 10 * (k : ℝ) > ((k : ℝ) / 10) * (10 + 9 * (k : ℝ))

/-- **`k/10 < a`** from the lower bound `1/10 - 1/k ≤ a/b` on `γ'` (where `b = k + a`) and
`Big101b`; used with `a = l - m`. -/
theorem closer101_k_div_ten_lt {k : ℕ} {a b : ℝ} (hk : 0 < (k : ℝ)) (hb : 0 < b)
    (hbig : Big101b k) (h110 : 1 / 10 - 1 / (k : ℝ) ≤ a / b) (hab : b = k + a) :
    (k : ℝ) / 10 < a := by
  rw [show (1 : ℝ) / 10 - 1 / k = ((k : ℝ) - 10) / (10 * k) by field_simp,
    div_le_div_iff₀ (by positivity) hb, hab] at h110
  unfold Big101b at hbig
  have : (k : ℝ) ^ 2 - 10 * k ≤ a * (10 + 9 * k) := by nlinarith
  nlinarith

namespace NoCliques

variable (P : NoCliques)

/-- **`cardU_gt`**: `card U > l+1` (hence `> 1`). Lean counterpart of
Isabelle's `Closer_To_Diagonal.thy` lines 519–590. -/
theorem closer101_cardU_gt {W U : Finset P.V}
    (hUdef : U = Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w))
    (hWgood : P.isGoodClique101 P.n W) (hWcap : W.card ≤ maxM P.l P.k)
    (hk36 : 36 ≤ P.k) (hl4k : 4 * P.l ≤ P.k)
    (hbig101a : Big101a P.k) (hbig101b : Big101b P.k) (hln10 : NumericLog10)
    (hγ10gt : 1 / 10 < (P.l : ℝ) / ((P.k : ℝ) + P.l))
    (hγ15 : (P.l : ℝ) / ((P.k : ℝ) + P.l) ≤ 1 / 5)
    (hnexp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k)) :
    (P.l : ℝ) + 1 < (U.card : ℝ) := by
  have hml : W.card < P.l := P.isGoodClique101_card_lt hWgood
  have hmlR : (W.card : ℝ) < P.l := by exact_mod_cast hml
  have hkR : (0 : ℝ) < (P.k : ℝ) := by exact_mod_cast (show 0 < P.k by omega)
  have hk9lP : (P.k : ℝ) ≤ 9 * P.l := by
    rw [lt_div_iff₀ (by linarith : (0 : ℝ) < (P.k : ℝ) + P.l)] at hγ10gt
    linarith
  -- `k/10 ≤ l - m`, from `110` and `Big101b`
  have hk10lt := closer101_k_div_ten_lt hkR (by linarith : (0 : ℝ) < (P.k : ℝ) + P.l - W.card)
    hbig101b (closer101_gammaPrime_110 hk36 hml hk9lP hWcap) (by ring)
  have hk10le : P.k / 10 ≤ P.l - W.card := by
    have h1 : ((P.k / 10 : ℕ) : ℝ) ≤ (P.k : ℝ) / 10 := Nat.cast_div_le
    have h2 : ((P.k / 10 : ℕ) : ℝ) ≤ ((P.l - W.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hml.le]; linarith
    exact_mod_cast h2
  have hfin := closer101_n_ulb_gt_l1m hml hk36 hl4k hbig101a hln10 hγ15 hk10le hnexp_gt
  have hcardU : (P.n : ℝ) * (∏ i ∈ Finset.range W.card, ((P.l : ℝ) - i) / ((P.k + P.l : ℝ) - i)) -
      W.card ≤ (U.card : ℝ) := by
    rw [hUdef]; exact hWgood.2
  linarith

end NoCliques

end CGMS

end Closer101CardUGt

/-!
### The bare-product `ulb_ins` arithmetic chain, for `Closer_10_1`

Lean counterpart of the purely numeric half of `Closer_To_Diagonal.thy` lines 662–679 (inside the
central-vertex argument of `Closer_10_1`): the chain of `also have` steps from `ulb_ins` (the
one-step recursion of the bare-product `U_lower_bound_ratio`, a local definition of `Closer_10_1`
with no `(1+1/15)^m` factor, unlike `uLowerBoundRatio` for `Far_9_1`) through to
`Suc m + γ' · (card U - 1)`, where `γ' := (l-m)/(k+l-m)`.
-/

section Closer101UlbStep

namespace CGMS

/-- **The bare-product `ulb_ins` chain**: from `n · PM(m) ≤ m + Ucard`
(`cardU`) and a lower bound `D` on `γ'·(Ucard-1)` (the eventual `*`
fact), conclude `n · PM(m+1) ≤ (m+1) + D`. This is the numeric core of
the defining inequality of `isGoodClique101 n (insert x W)`, leaving aside the `card (insert x
W)` bookkeeping. Lean counterpart of `Closer_To_Diagonal.thy`
lines 662–679. -/
private theorem closer101_ulb_succ_le {l k m Ucard n : ℕ} (D : ℝ) (hml : m < l)
    (hcardU : (n : ℝ) * (∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i)) ≤
      (m : ℝ) + Ucard)
    (hstar : (((l : ℝ) - m) / ((k + l : ℝ) - m)) * ((Ucard : ℝ) - 1) ≤ D) :
    (n : ℝ) * (∏ i ∈ Finset.range (m + 1), ((l : ℝ) - i) / ((k + l : ℝ) - i)) ≤
      ((m : ℝ) + 1) + D := by
  set γ' : ℝ := ((l : ℝ) - m) / ((k + l : ℝ) - m) with hγ'def
  have hmlR : (m : ℝ) < l := by exact_mod_cast hml
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hdenpos : (0 : ℝ) < (k + l : ℝ) - m := by linarith
  have hγ'pos : 0 < γ' := div_pos (by linarith) hdenpos
  have hγ'le : γ' ≤ 1 := by
    rw [hγ'def, div_le_one hdenpos]; linarith
  rw [Finset.prod_range_succ]
  nlinarith [mul_le_mul_of_nonneg_right hcardU hγ'pos.le,
    mul_le_mul_of_nonneg_left hγ'le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

end CGMS

end Closer101UlbStep

/-!
### `insert x W` is `101`-good

Lean counterpart of `Closer_To_Diagonal.thy` lines 646–680 (inside the central-vertex argument of
`Closer_10_1`): given a `101`-good clique `W` and a vertex `x` Blue-adjacent to all of `W`,
`insert x W` is itself `101`-good. The contradiction of this fact with the maximality of `W`
(`W.card < maxM P.l P.k`, the condition of `case 1`) closes the central-vertex lemma.
-/

section Closer101InsertGood

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques)

/-- **`insert x W` is `101`-good**, given `W` is `101`-good, `x` is
Blue-adjacent to all of `W`, and a lower bound on `γ'·(card U - 1)`
already phrased as a bound on the common-Blue-neighbourhood cardinality
of `insert x W` itself. Lean counterpart of `Closer_To_Diagonal.thy`
lines 646–680. -/
theorem isGoodClique101_insert {i : ℕ} {W : Finset P.V} {x : P.V}
    (hWgood : P.isGoodClique101 i W) (hxU : ∀ w ∈ W, P.Blue.Adj x w)
    (hstar : (((P.l : ℝ) - W.card) / ((P.k + P.l : ℝ) - W.card)) *
        (((Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w)).card : ℝ) - 1) ≤
      ((Finset.univ.filter (fun v => ∀ w ∈ insert x W, P.Blue.Adj v w)).card : ℝ)) :
    P.isGoodClique101 i (insert x W) := by
  classical
  have hxW : x ∉ W := fun h => P.Blue.irrefl (hxU x h)
  have hcardU : (i : ℝ) * (∏ j ∈ Finset.range W.card, ((P.l : ℝ) - j) / ((P.k + P.l : ℝ) - j)) ≤
      (W.card : ℝ) + (Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w)).card := by
    linarith [hWgood.2]
  have hulb := closer101_ulb_succ_le
    (((Finset.univ.filter (fun v => ∀ w ∈ insert x W, P.Blue.Adj v w)).card : ℝ))
    (P.isGoodClique101_card_lt hWgood) hcardU hstar
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_insert]
    refine isClique_insert hWgood.1 fun a ha b hb _ => ?_
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact hxU b hb
  · rw [Finset.card_insert_of_notMem hxW]
    push_cast
    linarith

end NoCliques

end CGMS

end Closer101InsertGood

/-!
### `Closer_10_1`'s central-vertex lemma

Lean counterpart of `Closer_To_Diagonal.thy` lines 628–684 (inside `Closer_10_1`'s case `γ>1/10`,
case 1 (`m < max_m`) of the `γ'`-vs-`1/10` split): `graph_density BlueU ≤ γ'`, that is,
`¬(graph_density BlueU > γ')`, proved by extending `W` with a single high-Blue-degree vertex of
`U` to contradict the maximality of `W` (`card < maxM`).
-/

section Closer101CentralVertex

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques)

/-- **The central-vertex lemma**: `graphDensity (P.Blue.comap f) ≤ γ'`,
given `W.card < maxM P.l P.k` (`case 1`). Lean counterpart of `Closer_
To_Diagonal.thy` lines 628–684. -/
theorem closer101_central_vertex {W U : Finset P.V}
    (hUdef : U = Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w))
    (hWgood : P.isGoodClique101 P.n W)
    (hWmax : ∀ K : Finset P.V, P.isGoodClique101 P.n K →
      K.card ≤ maxM P.l P.k → K.card ≤ W.card)
    (hWlt : W.card < maxM P.l P.k) (hUcard1 : 1 < U.card) :
    graphDensity (P.Blue.comap (Function.Embedding.subtype (· ∈ U))) ≤
      ((P.l : ℝ) - W.card) / ((P.k + P.l : ℝ) - W.card) := by
  by_contra hcon
  push Not at hcon
  set γ' : ℝ := ((P.l : ℝ) - W.card) / ((P.k + P.l : ℝ) - W.card) with hγ'def
  set f : ↥U ↪ P.V := (Function.Embedding.subtype (· ∈ U)) with hfdef
  have hUc : Fintype.card ↥U = U.card := Fintype.card_coe U
  obtain ⟨x', hxdeg⟩ :=
    exists_degree_ge_of_graphDensity_le (P.Blue.comap f) (by omega) γ' hcon.le
  rw [card_neighborFinset_comap f P.Blue x', restrict_image_univ P U, hUc] at hxdeg
  set x : P.V := f x' with hxdef
  have hxUmem : x ∈ U := x'.2
  have hxU : ∀ w ∈ W, P.Blue.Adj x w := by
    rw [hUdef] at hxUmem
    exact (Finset.mem_filter.mp hxUmem).2
  have hxW : x ∉ W := fun hmem => P.Blue.irrefl (hxU x hmem)
  -- identify the degree bound with `insert x W`'s own filter cardinality
  have hfilter_eq : P.Blue.neighborFinset x ∩ U =
      Finset.univ.filter (fun v => ∀ w ∈ insert x W, P.Blue.Adj v w) := by
    rw [hUdef, far91_filter_insert]
  rw [hfilter_eq] at hxdeg
  have hstar : γ' * (((Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w)).card : ℝ) - 1) ≤
      ((Finset.univ.filter (fun v => ∀ w ∈ insert x W, P.Blue.Adj v w)).card : ℝ) := by
    rw [← hUdef]; exact hxdeg
  have hcard_ins : (insert x W).card = W.card + 1 := Finset.card_insert_of_notMem hxW
  have hle := hWmax (insert x W) (P.isGoodClique101_insert hWgood hxU hstar)
    (by rw [hcard_ins]; omega)
  omega

end NoCliques

end CGMS

end Closer101CentralVertex
