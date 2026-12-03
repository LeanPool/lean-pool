/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.Book.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Convex.Function
import LeanPool.CGMS.Ramsey.Bounds
import LeanPool.CGMS.ForMathlib.Analysis
import LeanPool.CGMS.ForMathlib.Combinatorics
import LeanPool.CGMS.ForMathlib.SimpleGraph

/-!
# Blue books and the ingredients of Lemma 4.1

This file collects the definitions and auxiliary estimates needed for Lemma 4.1 (`Blue_4_1`) of
the paper, which says that a vertex set with many "bluish" vertices contains a good blue book.
We define Mehta's generalized binomial coefficient `mbinomial`, prove that it is convex, and prove
the exponential estimate `fact_D1_73` of Appendix D of the paper. We then define the parameters
`bOf` and `mOf`, the notions `bluish`, `manyBluish` and `goodBlueBook` of the book algorithm (with
a canonical choice `chooseBlueBook` of a best blue book), and prove the steps of the proof of
Lemma 4.1 leading up to the density estimate `blue41_eq10` and the bound `5 m < |X|`. Finally we
prove the first of the "bigness" conditions on `l` that Lemma 4.1 needs.

The proof of Lemma 4.1 itself is completed in `CGMS.BigBlueSteps.GoodBook`.

This file translates part of the Isabelle theories `Big_Blue_Steps.thy` (lines 53–692) and
`Book.thy` (lines 568–606) from L. C. Paulson's AFP entry *An Exponential Improvement for
Diagonal Ramsey*.

## Main declarations

* `CGMS.mbinomial`: Mehta's generalized binomial coefficient, for a real base.
* `CGMS.convex_mbinomial`: `mbinomial a k` is convex in `a`.
* `CGMS.fact_D1_73`: the exponential sandwich for the generalized binomial coefficient.
* `CGMS.bOf`, `CGMS.mOf`: the parameters `b` and `m` derived from `l`.
* `CGMS.Book.bluish`, `CGMS.Book.manyBluish`, `CGMS.Book.goodBlueBook`: the notions of a bluish
  vertex, of many bluish vertices, and of a good blue book.
* `CGMS.Book.chooseBlueBook`: a canonical choice of a best blue book.
* `CGMS.Book.exists_blueClique_of_manyBluish`: extraction of the seed blue clique `U`.
* `CGMS.Book.blue41_eq10`: the density estimate `μ - 2/k ≤ σ` of the proof of Lemma 4.1.
* `CGMS.Book.blue41_five_m_lt_card`: the bound `5 m < |X|`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### Mehta's generalized binomial coefficient: `mfact`, `mbinomial`

Lean counterpart of the start of `Big_Blue_Steps.thy` (lines 53–129), attributed there to
Bhavik Mehta: a "generalized falling factorial" `mfact a k` and generalized
binomial coefficient `mbinomial a k`, defined for a *real* base `a` and
*natural* exponent `k` — needed because the book algorithm's later Fact D1
estimates (`Big_Blue_Steps.thy` lines 131 onward) apply `n choose k`-style
bounds to expressions that aren't literally natural numbers.
-/

section MBinomial

namespace CGMS

/-- **Mehta's generalized falling factorial.** Lean counterpart of Isabelle's
`mfact` (`Big_Blue_Steps.thy` line 56): the product `a(a-1)⋯(a-k+1)` for a
real base `a`, forced to `0` when `a < k - 1` (so that, e.g., `mfact` stays
well-behaved — bounded below by its value at `a = k - 1` — for `a` strictly
between consecutive integers below `k - 1`, not just at integer points). -/
noncomputable def mfact (a : ℝ) (k : ℕ) : ℝ :=
  if a < (k : ℝ) - 1 then 0 else ∏ i ∈ Finset.range k, (a - i)

/-- **Mehta's generalized binomial coefficient.** Lean counterpart of
Isabelle's `mbinomial` (`Big_Blue_Steps.thy` lines 119–120). -/
noncomputable def mbinomial (a : ℝ) (k : ℕ) : ℝ := mfact a k / k.factorial

/-- **On a natural-number cast, `mfact` is unconditionally the product** —
the `a < k - 1` cutoff never actually fires differently from the product
formula's own behaviour, since when `n < k` (as naturals) the product
already contains a zero factor at `i = n`. A building block for
`mbinomial_eq_choose` below. -/
private theorem mfact_natCast (n k : ℕ) :
    mfact (n : ℝ) k = ∏ i ∈ Finset.range k, ((n : ℝ) - i) := by
  unfold mfact
  split_ifs with h
  · have hnk : n < k := by
      have : (n : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    exact (Finset.prod_eq_zero (Finset.mem_range.2 hnk) (by ring)).symm
  · rfl

/-- **`mbinomial` agrees with `Nat.choose` on natural-number casts.** Lean
counterpart of Isabelle's `mbinomial_eq_choose` (`Big_Blue_Steps.thy` lines
125–126). -/
theorem mbinomial_eq_choose (n k : ℕ) : mbinomial (n : ℝ) k = n.choose k := by
  unfold mbinomial
  rw [mfact_natCast]
  rcases lt_or_ge n k with hnk | hnk
  · rw [Finset.prod_eq_zero (Finset.mem_range.2 hnk) (by ring : (n : ℝ) - (n : ℝ) = 0)]
    rw [Nat.choose_eq_zero_of_lt hnk]
    simp
  · have heq : ∏ i ∈ Finset.range k, ((n : ℝ) - i) = (n.descFactorial k : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      refine Finset.prod_congr rfl fun i hi => ?_
      have hile : i ≤ n := le_trans (Finset.mem_range.1 hi).le hnk
      rw [Nat.cast_sub hile]
    rw [heq, Nat.descFactorial_eq_factorial_mul_choose]
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    push_cast
    field_simp

/-- **`mfact` is exactly the `descPochhammer`/`0` piecewise function.** A
building block connecting `mfact` to Mathlib's existing Pochhammer-polynomial
convexity/monotonicity facts. -/
private theorem mfact_eq_piecewise (k : ℕ) :
    (fun a => mfact a k) = (Set.Ici ((k : ℝ) - 1)).piecewise (descPochhammer ℝ k).eval 0 := by
  classical
  funext a
  unfold mfact
  by_cases h : a < (k : ℝ) - 1
  · rw [ite_eq_left h,
      Set.piecewise_eq_of_notMem (Set.Ici ((k : ℝ) - 1)) (descPochhammer ℝ k).eval 0
        (not_le.mpr h)]
    rfl
  · rw [ite_eq_right h,
      Set.piecewise_eq_of_mem (Set.Ici ((k : ℝ) - 1)) (descPochhammer ℝ k).eval 0
        (not_lt.mp h),
      descPochhammer_eval_eq_prod_range]


/-- **`mfact a k` is convex in `a`, for `k > 0`.** Lean counterpart of
Isabelle's `convex_mfact` (`Big_Blue_Steps.thy` lines 106–117) — see the
section docstring for how this reduces to Mathlib's existing
`descPochhammer` convexity facts. -/
private theorem convex_mfact {k : ℕ} (hk : 0 < k) : ConvexOn ℝ Set.univ (fun a => mfact a k) := by
  rw [mfact_eq_piecewise]
  apply convexOn_univ_piecewise_Ici_of_monotoneOn_Ici_antitoneOn_Iic
    (convexOn_descPochhammer_eval k) (convexOn_const 0 (convex_Iic ((k : ℝ) - 1)))
    (monotoneOn_descPochhammer_eval k) antitoneOn_const
  simpa using descPochhammer_eval_boundary_eq_zero hk

/-- **`mbinomial a k` is convex in `a`, for `k > 0`.** Lean counterpart of
Isabelle's `convex_mbinomial` (`Big_Blue_Steps.thy` lines 122–123). -/
theorem convex_mbinomial {k : ℕ} (hk : 0 < k) :
    ConvexOn ℝ Set.univ (fun a => mbinomial a k) := by
  have hk' : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  simpa [mbinomial, div_eq_mul_inv, mul_comm] using
    (convex_mfact hk).smul (inv_nonneg.2 hk'.le)

/-- **`mbinomial` agrees with the uncutoff `gchoose` above its cutoff.**
Above `mfact`'s `a < k - 1` threshold, `mbinomial a k` is exactly
`(descPochhammer ℝ k).eval a / k!` — the uncutoff generalized binomial
coefficient used for `Fact_D1_73` (see the next section for why `mbinomial` itself is
the *wrong* object there: its cutoff can fire for a small `σ·m`). Needed to connect the two objects
back together once a hypothesis guarantees the cutoff doesn't fire. -/
theorem mbinomial_eq_descPochhammer_div {a : ℝ} {k : ℕ} (ha : (k : ℝ) - 1 ≤ a) :
    mbinomial a k = (descPochhammer ℝ k).eval a / k.factorial := by
  unfold mbinomial mfact
  rw [ite_eq_right (not_lt.mpr ha), ← descPochhammer_eval_eq_prod_range]

end CGMS

end MBinomial

/-!
### Fact D1, page 55: the first algebraic identity

Lean counterpart of the start of `Big_Blue_Steps.thy`'s "Fact D1" subsection
(lines 131–144; from Appendix D of the paper, page 55): `Fact_D1_73_aux`, the algebraic
identity underlying the whole subsection's exponential density estimates
(`Fact_D1_73`/`Fact_D1_75`, themselves feeding the main `Blue_4_1` theorem).
-/

section FactD1

namespace CGMS

/-- **The algebraic core of Fact D1.** Lean counterpart of Isabelle's
`Fact_D1_73_aux` (`Big_Blue_Steps.thy` lines 134–144): rewrites the ratio of
two (uncutoff) generalized binomial coefficients as `σ^b` times a product of
correction factors, each close to `1`. -/
private theorem fact_D1_73_aux {σ : ℝ} {m b : ℕ} (hσ : 0 < σ) (hbm : (b : ℝ) < m) :
    (descPochhammer ℝ b).eval (σ * m) / b.factorial * ((m.choose b : ℝ))⁻¹ =
      σ ^ b * ∏ i ∈ Finset.range b, (1 - ((1 - σ) * i) / (σ * ((m : ℝ) - i))) := by
  have hbm_nat : b < m := by exact_mod_cast hbm
  have hbfact_ne : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  have hmchoose_eq : (m.choose b : ℝ) = (∏ i ∈ Finset.range b, ((m : ℝ) - i)) / b.factorial := by
    have h1 := mbinomial_eq_choose m b
    have h3 := mfact_natCast m b
    unfold mbinomial at h1
    rw [h3] at h1
    linarith
  have hmi_pos : ∀ i ∈ Finset.range b, (0 : ℝ) < (m : ℝ) - i := by
    intro i hi
    have hib : i < b := Finset.mem_range.1 hi
    have hib' : (i : ℝ) < (b : ℝ) := by exact_mod_cast hib
    linarith
  have hprod_ne : (∏ i ∈ Finset.range b, ((m : ℝ) - i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => (hmi_pos i hi).ne'
  rw [descPochhammer_eval_eq_prod_range, hmchoose_eq, inv_div]
  have hstep : (∏ j ∈ Finset.range b, (σ * (m : ℝ) - j)) / (b.factorial : ℝ) *
        ((b.factorial : ℝ) / ∏ i ∈ Finset.range b, ((m : ℝ) - i)) =
      (∏ j ∈ Finset.range b, (σ * (m : ℝ) - j)) / ∏ i ∈ Finset.range b, ((m : ℝ) - i) := by
    field_simp
  rw [hstep, ← Finset.prod_div_distrib]
  rw [show σ ^ b * ∏ i ∈ Finset.range b, (1 - (1 - σ) * (i : ℝ) / (σ * ((m : ℝ) - i))) =
      ∏ i ∈ Finset.range b, (σ * (1 - (1 - σ) * (i : ℝ) / (σ * ((m : ℝ) - i)))) by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hmi := hmi_pos i hi
  field_simp
  ring

/-- **Squares are eventually swamped by powers of two.** Lean counterpart of
Isabelle's `power2_12` (`Big_Blue_Steps.thy` lines 288–310), needed by the
main `Blue_4_1` theorem. -/
private theorem power2_12 : ∀ {m : ℕ}, 12 ≤ m → 25 * m ^ 2 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    calc 25 * (n + 1) ^ 2 ≤ 25 * (2 * n ^ 2) := by nlinarith
      _ = 2 * (25 * n ^ 2) := by ring
      _ ≤ 2 * 2 ^ n := by nlinarith
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- **How `b` is derived from `l`.** Lean counterpart of Isabelle's `b_of`
(`Big_Blue_Steps.thy` line 313). -/
@[expose] noncomputable def bOf (l : ℕ) : ℕ := ⌈(l : ℝ) ^ ((1 : ℝ) / 4)⌉₊

/-- **How `m` is derived from `l`.** Lean counterpart of Isabelle's `m_of`
(`Big_Blue_Steps.thy` line 314). -/
@[expose] noncomputable def mOf (l : ℕ) : ℕ := ⌈(l : ℝ) ^ ((2 : ℝ) / 3)⌉₊

/-- **`m_of l ≤ l`.** Lean counterpart of a `Blue_4_1`-proof fact
(`Big_Blue_Steps.thy` lines 411–412, `m ≤ l`): since `l^(2/3) ≤ l` for
every `l : ℕ` (trivially at `l=0`; via `Real.rpow_le_rpow_of_exponent_le`
at `l ≥ 1`), the ceiling only grows the bound to `⌈l⌉₊ = l`. -/
theorem mOf_le (l : ℕ) : mOf l ≤ l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [mOf]
  · have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hl : (1 : ℝ) ≤ l)
      (by norm_num : (2 : ℝ) / 3 ≤ 1)
    rw [Real.rpow_one] at h
    exact (Nat.ceil_mono h).trans_eq (Nat.ceil_natCast l)

end CGMS

end FactD1

/-!
### `bluish`, `many_bluish`, `good_blue_book`

Lean counterpart of the opening definitions of Isabelle's `context Book`
block in `Book.thy` (lines 568–587), the vocabulary `Blue_4_1`
(`Big_Blue_Steps.thy` lines 372–692) is stated in terms of:
-/

section BlueBook

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`x` is bluish relative to `X`**: `x`'s blue-neighbourhood within `X`
is at least a `μ`-fraction of `X`. Lean counterpart of Isabelle's `bluish`
(`Book.thy` lines 568–569). -/
@[expose] def bluish (X : Finset B.V) (x : B.V) : Prop :=
  B.μ * (X.card : ℝ) ≤ ((X.filter (B.Blue.Adj x)).card : ℝ)

/-- **`X` has many bluish vertices**: at least `RN k (m_of l)` of them.
Lean counterpart of Isabelle's `many_bluish` (`Book.thy` lines 571–572). -/
@[expose] noncomputable def manyBluish (X : Finset B.V) : Prop := by
  classical
  exact ramseyNumber ![B.k, (mOf B.l)] ≤ (X.filter (B.bluish X)).card

/-- **A good blue book for `X`**: a `Blue`-book `(S,T)` with `S,T ⊆ X` and
`T` large enough relative to `μ^|S|·|X|/2`. Lean counterpart of Isabelle's
`good_blue_book` (`Book.thy` lines 574–575). -/
@[expose] def goodBlueBook (X : Finset B.V) (ST : Finset B.V × Finset B.V) : Prop :=
  IsBook B.Blue (↑ST.1) (↑ST.2) ∧ ST.1 ⊆ X ∧ ST.2 ⊆ X ∧
    B.μ ^ ST.1.card * (X.card : ℝ) / 2 ≤ (ST.2.card : ℝ)

/-- **`(∅, X)` is always a good blue book for `X`.** Lean counterpart of
Isabelle's `ex_good_blue_book` (`Book.thy` lines 577–578). -/
theorem exists_goodBlueBook (X : Finset B.V) : B.goodBlueBook X (∅, X) := by
  refine ⟨⟨?_, ?_⟩, Finset.empty_subset X, subset_rfl, ?_⟩
  · simp
  · simp [AllEdgesBetween]
  · simp

/-- **`S` is no larger than `X`, for any good blue book `(S,T)` of `X`.**
Lean counterpart of Isabelle's `bounded_good_blue_book` (`Book.thy` lines
580–581). -/
theorem card_le_of_goodBlueBook {X : Finset B.V} {S T : Finset B.V}
    (h : B.goodBlueBook X (S, T)) : S.card ≤ X.card :=
  Finset.card_le_card h.2.1

open Classical in
/-- **The largest `S`-size achieved by any good blue book of `X`.** Lean
counterpart of Isabelle's `best_blue_book_card` (`Book.thy` lines 583–587,
`GREATEST s. ∃S T. good_blue_book X (S,T) ∧ s = card S`) — the ambient
`B.V` type makes every `Finset` automatically finite, so (unlike
Isabelle) no `finite X` hypothesis is threaded through this or the
following lemmas. -/
noncomputable def bestBlueBookCard (X : Finset B.V) : ℕ :=
  Nat.findGreatest (fun s => ∃ S T : Finset B.V, B.goodBlueBook X (S, T) ∧ s = S.card)
    X.card

open Classical in
/-- **`best_blue_book_card` is an upper bound on every good blue book's `S`
size.** Lean counterpart of Isabelle's `best_blue_book_is_best` (`Book.thy`
lines 589–591). -/
theorem card_le_bestBlueBookCard {X S T : Finset B.V} (h : B.goodBlueBook X (S, T)) :
    S.card ≤ B.bestBlueBookCard X :=
  Nat.le_findGreatest (B.card_le_of_goodBlueBook h) ⟨S, T, h, rfl⟩

open Classical in
/-- **The bound is achieved**: some good blue book of `X` has `S.card` equal
to `best_blue_book_card X`. Lean counterpart of Isabelle's
`ex_best_blue_book` (`Book.thy` lines 593–595). -/
theorem exists_bestBlueBook (X : Finset B.V) :
    ∃ S T, B.goodBlueBook X (S, T) ∧ S.card = B.bestBlueBookCard X := by
  obtain ⟨S, T, hgood, heq⟩ :=
    Nat.findGreatest_spec (P := fun s => ∃ S T : Finset B.V, B.goodBlueBook X (S, T) ∧
      s = S.card) (Nat.zero_le X.card) ⟨∅, X, B.exists_goodBlueBook X, by simp⟩
  exact ⟨S, T, hgood, heq.symm⟩

/-- **`exists_bestBlueBook`, repackaged as a single existential over
pairs** — the form `Classical.choose` needs to build `chooseBlueBook`
below. -/
theorem exists_bestBlueBook' (X : Finset B.V) :
    ∃ ST : Finset B.V × Finset B.V,
      B.goodBlueBook X ST ∧ ST.1.card = B.bestBlueBookCard X := by
  obtain ⟨S, T, h⟩ := B.exists_bestBlueBook X
  exact ⟨(S, T), h⟩

/-- **A concrete choice of best blue book for `X`.** Lean counterpart of
Isabelle's `choose_blue_book` (`Book.thy` lines 597–598,
`@(S,T). good_blue_book X (S,T) ∧ card S = best_blue_book_card X`) — the
Isabelle definition takes the full algorithm-state 4-tuple `(X,Y,A,B)` but
only ever uses `X` (`Y`/`A`/`B` are unused in the defining term), so this
Lean counterpart takes just `X`. -/
@[expose] noncomputable def chooseBlueBook (X : Finset B.V) :
    Finset B.V × Finset B.V :=
  Classical.choose (B.exists_bestBlueBook' X)

/-- **`choose_blue_book` works**: it really is a good blue book of `X`
achieving `best_blue_book_card X`. Lean counterpart of Isabelle's
`choose_blue_book_works` (`Book.thy` lines 600–603). -/
theorem chooseBlueBook_spec (X : Finset B.V) :
    B.goodBlueBook X (B.chooseBlueBook X) ∧ (B.chooseBlueBook X).1.card = B.bestBlueBookCard X :=
  Classical.choose_spec (B.exists_bestBlueBook' X)

/-- **`choose_blue_book`'s two parts are disjoint subsets of `X`.** Lean
counterpart of Isabelle's `choose_blue_book_subset` (`Book.thy` lines
605–606). -/
theorem chooseBlueBook_subset (X : Finset B.V) :
    (B.chooseBlueBook X).1 ⊆ X ∧ (B.chooseBlueBook X).2 ⊆ X ∧
      Disjoint (B.chooseBlueBook X).1 (B.chooseBlueBook X).2 := by
  obtain ⟨⟨hdisj, _⟩, hS, hT, _⟩ := (B.chooseBlueBook_spec X).1
  exact ⟨hS, hT, Finset.disjoint_coe.mp hdisj⟩

end Book

end CGMS

end BlueBook

/-!
### `Blue_4_1`, part 1: extracting the seed blue clique `U`

Lean counterpart of the opening setup of Isabelle's `Blue_4_1`
(`Big_Blue_Steps.thy` lines 372–402): given `many_bluish X` and (part of)
`Big_Blue_4_1 μ l`, extract a blue `m_of l`-clique `U` among `X`'s bluish
vertices, and show `l ≤ card X` and `U ⊂ X`.
-/

section Blue41Setup

namespace CGMS

open SimpleGraph


namespace Book

variable (B : Book)

open Classical in
/-- **`many_bluish` unfolded.** A clean restatement of `manyBluish` as a
plain cardinality inequality, bypassing the `classical`-tactic wrapping in
its definition. -/
theorem manyBluish_iff (X : Finset B.V) :
    B.manyBluish X ↔ ramseyNumber ![B.k, (mOf B.l)] ≤ (X.filter (B.bluish X)).card :=
  Iff.rfl

open Classical in
/-- **Extracting the seed blue clique.** Lean counterpart of Isabelle's
`Blue_4_1` setup (`Big_Blue_Steps.thy` lines 383–402): given `many_bluish
X` and `m_of l ≥ 12`, there is a blue `m_of l`-clique `U` among `X`'s
bluish vertices, with `l ≤ card X` and `U ⊂ X`. -/
theorem exists_blueClique_of_manyBluish {X : Finset B.V}
    (hmanyb : B.manyBluish X) (hm12 : 12 ≤ mOf B.l) :
    ∃ U : Finset B.V, U ⊆ X.filter (B.bluish X) ∧
      SizeClique B.Blue (mOf B.l) U ∧ B.l ≤ X.card ∧ U ⊂ X := by
  set W := X.filter (B.bluish X) with hW
  have hWbig : ramseyNumber ![B.k, (mOf B.l)] ≤ W.card := (B.manyBluish_iff X).1 hmanyb
  obtain ⟨U, hUW, hUclique⟩ := B.toNoCliques.red_blue_ramsey (X := W) hWbig
  rcases hUclique with hred | hblue
  · exact absurd ⟨U, hred⟩ B.noRedClique
  · have hkle : B.k ≤ ramseyNumber ![B.k, (mOf B.l)] := le_ramseyNumber_of_two_le (by omega)
    have hlX : B.l ≤ X.card :=
      B.l_le_k.trans (hkle.trans (hWbig.trans (Finset.card_filter_le X (B.bluish X))))
    refine ⟨U, hUW, hblue, hlX, (hUW.trans (Finset.filter_subset _ X)).ssubset_of_ne ?_⟩
    intro heq
    have hlm : B.l ≤ mOf B.l := by rw [← hblue.card_eq, heq]; exact hlX
    obtain ⟨K', -, hK'clique⟩ := exists_subclique_of_isNClique hblue hlm
    exact B.noBlueClique ⟨K', hK'clique⟩

end Book

end CGMS

end Blue41Setup

/-!
### `Blue_4_1`, part 2: the "first part of (10)" edge-counting bound

Lean counterpart of the next stretch of Isabelle's `Blue_4_1` proof
(`Big_Blue_Steps.thy` lines 419–461, marked there `text ‹First part of
(10)›`): given the seed blue clique `U` from `exists_blueClique_of_manyBluish`,
-/

section Blue41EdgeBound

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

open Classical in
/-- **The per-vertex bound.** For `u` in the seed blue clique `U`, `u`'s
blue-neighbour count within `X∖U` is at least `μ·(card X - card U) -
(1-μ)·card U`. Lean counterpart of the `have` inside Isabelle's `Blue_4_1`
proof establishing this fact (`Big_Blue_Steps.thy` lines 426–452). -/
theorem blue41_perVertex_bound {X U : Finset B.V}
    (hUW : U ⊆ X.filter (B.bluish X)) (hUclique : SizeClique B.Blue (mOf B.l) U)
    (hUX : U ⊆ X) {u : B.V} (hu : u ∈ U) :
    B.μ * ((X.card : ℝ) - U.card) ≤ ((X \ U).filter (B.Blue.Adj u)).card + (1 - B.μ) * U.card := by
  have hubluish : B.bluish X u := (Finset.mem_filter.mp (hUW hu)).2
  have hUu : U.filter (B.Blue.Adj u) = U.erase u := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hxU, hadj⟩ => ⟨hadj.ne', hxU⟩,
      fun ⟨hxu, hxU⟩ => ⟨hxU, (hUclique.isClique hxU hu hxu).symm⟩⟩
  have hcard : (X.filter (B.Blue.Adj u)).card =
      ((X \ U).filter (B.Blue.Adj u)).card + (U.erase u).card := by
    rw [← hUu, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.sdiff_disjoint (s := U) (t := X))),
      ← Finset.filter_union, Finset.sdiff_union_of_subset hUX]
  have hcardR : ((X.filter (B.Blue.Adj u)).card : ℝ) =
      ((X \ U).filter (B.Blue.Adj u)).card + ((U.card : ℝ) - 1) := by
    rw [hcard, Finset.card_erase_of_mem hu, Nat.cast_add,
      Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩), Nat.cast_one]
  have hbig : B.μ * (X.card : ℝ) ≤ (X.filter (B.Blue.Adj u)).card := hubluish
  rw [hcardR] at hbig
  nlinarith [hbig]

open Classical in
/-- **The "first part of (10)" edge-counting bound.** Lean counterpart of
Isabelle's `edge_card_XU` (`Big_Blue_Steps.thy` lines 421–461):
`edge_card Blue U (X∖U) ≥ card U * (μ · card X - card U)`. -/
theorem blue41_edgeCard_bound {X U : Finset B.V}
    (hUW : U ⊆ X.filter (B.bluish X)) (hUclique : SizeClique B.Blue (mOf B.l) U)
    (hUX : U ⊆ X) :
    (U.card : ℝ) * (B.μ * X.card - U.card) ≤ edgeCard B.Blue U (X \ U) := by
  have hsum : (U.card : ℝ) * (B.μ * ((X.card : ℝ) - U.card)) ≤
      ∑ u ∈ U, (((X \ U).filter (B.Blue.Adj u)).card + (1 - B.μ) * U.card) :=
    calc (U.card : ℝ) * (B.μ * ((X.card : ℝ) - U.card))
        = ∑ _u ∈ U, (B.μ * ((X.card : ℝ) - U.card)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun u hu => B.blue41_perVertex_bound hUW hUclique hUX hu
  have hE : (edgeCard B.Blue U (X \ U) : ℝ) =
      ∑ u ∈ U, (((X \ U).filter (B.Blue.Adj u)).card : ℝ) := by
    unfold edgeCard
    push_cast
    rfl
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hE] at hsum
  nlinarith [hsum]

end Book

end CGMS

end Blue41EdgeBound

/-!
### `Blue_4_1`, part 3: the density bound `eq10`

Lean counterpart of the first half of Isabelle's "material between (10)
and (11)" (`Big_Blue_Steps.thy` lines 409–412 and 462–486): `eq10 : μ - 2/k ≤ σ`, where
`σ := blue_density U (X∖U)` (`genDensity B.Blue U (X∖U)` here).
-/

section Blue41Density

namespace CGMS

open SimpleGraph

/-- **The pure-arithmetic core of `eq10`.** `(m/2)·(2+k·(1-μ)) ≤
(k-1)·(m-1)`, given `12 ≤ m ≤ k` and `0 < μ < 1`. Lean counterpart of the
`have`s right after Isabelle's `text ‹First part of (10)›` block
(`Big_Blue_Steps.thy` lines 475–480). -/
private theorem blue41_km_bound {k m : ℕ} {μ : ℝ} (hm12 : 12 ≤ m) (hmk : m ≤ k)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (m : ℝ) / 2 * (2 + k * (1 - μ)) ≤ ((k : ℝ) - 1) * ((m : ℝ) - 1) := by
  have hm12R : (12 : ℝ) ≤ m := by exact_mod_cast hm12
  have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have step1 : (m : ℝ) / 2 * (2 + k * (1 - μ)) ≤ (m : ℝ) / 2 * (2 + k) := by
    have hle : (k : ℝ) * (1 - μ) ≤ k := by nlinarith
    have hm2 : (0 : ℝ) ≤ (m : ℝ) / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hle hm2]
  have step2 : (m : ℝ) / 2 * (2 + k) ≤ ((k : ℝ) - 1) * ((m : ℝ) - 1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 12)
      (by linarith : (0 : ℝ) ≤ (m : ℝ) - 12)]
  linarith

namespace Book

variable (B : Book)

open Classical in
/-- **`RN k m ≤ card X` for `many_bluish X`.** Immediate from `many_
bluish`'s own definition and `Finset.card_filter_le`. -/
theorem ramseyNumber_le_card_of_manyBluish {X : Finset B.V} (hmanyb : B.manyBluish X) :
    ramseyNumber ![B.k, (mOf B.l)] ≤ X.card :=
  ((B.manyBluish_iff X).1 hmanyb).trans (Finset.card_filter_le X (B.bluish X))

/-- **The edge-count consequence of `eq10`'s arithmetic core.**
`U.card·k·(1-μ) < 2·(card X - U.card)`, combining `blue41_km_bound`,
`mul_lt_ramseyNumber`, and `ramseyNumber_le_card_of_manyBluish`. -/
theorem blue41_km_edge_bound {X U : Finset B.V} (hmanyb : B.manyBluish X)
    (hUcard : U.card = mOf B.l) (hm12 : 12 ≤ mOf B.l) (hmk : mOf B.l ≤ B.k)
    (hμ0 : 0 < B.μ) (hμ1 : B.μ < 1) :
    (U.card : ℝ) * B.k * (1 - B.μ) < 2 * ((X.card : ℝ) - U.card) := by
  have h2 := mul_lt_ramseyNumber (by omega : 0 < B.k) (by omega : 0 < mOf B.l)
  have h2R : ((B.k : ℝ) - 1) * ((mOf B.l : ℝ) - 1) < ramseyNumber ![B.k, (mOf B.l)] := by
    have := (Nat.cast_lt (α := ℝ)).2 h2
    push_cast [Nat.cast_sub (by omega : 1 ≤ B.k), Nat.cast_sub (by omega : 1 ≤ mOf B.l)] at this
    exact this
  have h3R : (ramseyNumber ![B.k, (mOf B.l)] : ℝ) ≤ X.card := by
    exact_mod_cast B.ramseyNumber_le_card_of_manyBluish hmanyb
  rw [hUcard]
  nlinarith [blue41_km_bound (μ := B.μ) hm12 hmk hμ0 hμ1]

/-- **`eq10`'s "quotient" form.** `μ - 2/k ≤ (μ·card X - U.card)/(card X
- U.card)`. Lean counterpart of the first `also have` chain step
(`Big_Blue_Steps.thy` lines 484). -/
theorem blue41_frac_ge {X U : Finset B.V} (hUcard_lt : U.card < X.card)
    (hedge : (U.card : ℝ) * B.k * (1 - B.μ) ≤ 2 * ((X.card : ℝ) - U.card)) (hkpos : 0 < B.k) :
    B.μ - 2 / B.k ≤ (B.μ * X.card - U.card) / ((X.card : ℝ) - U.card) := by
  have hkposR : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast hkpos
  have hUX : (U.card : ℝ) < (X.card : ℝ) := by exact_mod_cast hUcard_lt
  have hLHS : B.μ - 2 / (B.k : ℝ) = (B.μ * (B.k : ℝ) - 2) / (B.k : ℝ) := by field_simp
  rw [hLHS, div_le_div_iff₀ hkposR (sub_pos.mpr hUX)]
  nlinarith [hedge]

/-- **`eq10`'s density step.** `(μ·card X - U.card)/(card X - U.card) ≤
σ`, i.e. `genDensity Blue U (X∖U)`. Lean counterpart of the second
`also have` chain step (`Big_Blue_Steps.thy` lines 486–488). -/
theorem blue41_frac_le_density {X U : Finset B.V} (hUX : U ⊆ X) (hUcard_lt : U.card <
    X.card)
    (hUpos : 0 < U.card)
    (hedgeCard : (U.card : ℝ) * (B.μ * X.card - U.card) ≤ edgeCard B.Blue U (X \ U)) :
    (B.μ * X.card - U.card) / ((X.card : ℝ) - U.card) ≤ genDensity B.Blue U (X \ U) := by
  have hcardXUR : ((X \ U).card : ℝ) = (X.card : ℝ) - U.card := by
    rw [Finset.card_sdiff_of_subset hUX, Nat.cast_sub hUcard_lt.le]
  have hUXR : (U.card : ℝ) < (X.card : ℝ) := by exact_mod_cast hUcard_lt
  have hUposR : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUpos
  have hXUposR : (0 : ℝ) < (X.card : ℝ) - U.card := by linarith
  unfold genDensity
  rw [hcardXUR, div_le_div_iff₀ hXUposR (mul_pos hUposR hXUposR)]
  nlinarith [hedgeCard]

/-- **`eq10`**: `μ - 2/k ≤ σ`, where `σ := blue_density U (X∖U)`. Lean
counterpart of Isabelle's `eq10` (`Big_Blue_Steps.thy` lines 462–486). -/
theorem blue41_eq10 {X U : Finset B.V} (hmanyb : B.manyBluish X) (hUX : U ⊆ X)
    (hUcard : U.card = mOf B.l) (hUcard_lt : U.card < X.card)
    (hm12 : 12 ≤ mOf B.l) (hmk : mOf B.l ≤ B.k) (hμ0 : 0 < B.μ) (hμ1 : B.μ < 1)
    (hedgeCard : (U.card : ℝ) * (B.μ * X.card - U.card) ≤ edgeCard B.Blue U (X \ U)) :
    B.μ - 2 / B.k ≤ genDensity B.Blue U (X \ U) := by
  have hkpos : 0 < B.k := lt_of_lt_of_le (by omega) hmk
  have hUpos : 0 < U.card := by omega
  have hedge := B.blue41_km_edge_bound hmanyb hUcard hm12 hmk hμ0 hμ1
  have hfrac := B.blue41_frac_ge hUcard_lt hedge.le hkpos
  have hdens := B.blue41_frac_le_density hUX hUcard_lt hUpos hedgeCard
  linarith

end Book

end CGMS

end Blue41Density

/-!
### `Blue_4_1`, part 5: `5·m < card X`

Lean counterpart of a fact from the remainder of Isabelle's "material between (10) and (11)"
(`Big_Blue_Steps.thy` lines 528–537): `5·m ≤ card X`, needed right after `ble` to bound `card X ≤
5/4·(card X - m)`.
-/

section Blue41CardBound

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`5·m < card X`.** Lean counterpart of an intermediate fact in
Isabelle's `Blue_4_1` proof (`Big_Blue_Steps.thy` lines 528–537), derived
here via the polynomial Ramsey lower bound `mul_lt_ramseyNumber` rather
than Isabelle's exponential `RN_lower_nodiag` — see the section docstring. -/
theorem blue41_five_m_lt_card {X : Finset B.V} (hmanyb : B.manyBluish X)
    (hm12 : 12 ≤ mOf B.l) (hmk : mOf B.l ≤ B.k) :
    5 * (mOf B.l : ℝ) < X.card := by
  have hmpos : 0 < mOf B.l := by omega
  have hchain : (mOf B.l - 1) * (mOf B.l - 1) < X.card :=
    (mul_lt_ramseyNumber hmpos hmpos).trans_le ((ramseyNumber_mono_right hmk).trans
      ((ramseyNumber_comm _ _).le.trans (B.ramseyNumber_le_card_of_manyBluish hmanyb)))
  have hchainR : ((mOf B.l : ℝ) - 1) * ((mOf B.l : ℝ) - 1) < (X.card : ℝ) := by
    have := (Nat.cast_lt (α := ℝ)).2 hchain
    push_cast [Nat.cast_sub hmpos] at this
    exact this
  have hm12R : (12 : ℝ) ≤ (mOf B.l : ℝ) := by exact_mod_cast hm12
  nlinarith [hchainR, hm12R, mul_nonneg (by linarith : (0 : ℝ) ≤ (mOf B.l : ℝ) - 12)
    (by linarith : (0 : ℝ) ≤ (mOf B.l : ℝ) - 12)]

/-- **`card X ≤ 5/4·(card X - card U)`.** Trivial algebraic corollary of
`blue41_five_m_lt_card` (via `card U = m`) — the third of the three facts
Isabelle's `mult_mono` block establishes (`Big_Blue_Steps.thy` lines
560–563), and the only one of the three not needing anything beyond
`blue41_five_m_lt_card` itself. -/
theorem blue41_card_le_of_five_m_lt_card {X U : Finset B.V}
    (hUcard : U.card = mOf B.l) (h5m : 5 * (mOf B.l : ℝ) < X.card) :
    (X.card : ℝ) ≤ 5 / 4 * ((X.card : ℝ) - U.card) := by
  rw [hUcard]; linarith

end Book

end CGMS

end Blue41CardBound

/-!
### Fact D1 of arXiv v1: the exponential bounds

Lean counterpart of Isabelle's `Fact_D1_73` (`Big_Blue_Steps.thy`, lines 147–210).
This is the exponential estimate in Fact 4.2 and equation (73) of
[CGMS, arXiv v1](https://arxiv.org/pdf/2303.09521v1), numbered (77) in v2.
The hypotheses below are `0 < σ ≤ 1` and `b ≤ σm/2`.
-/

section FactD173

namespace CGMS


/-- **The per-term exponential lower bound.** Lean counterpart of Isabelle's
unnamed `*` fact inside `Fact_D1_73` (`Big_Blue_Steps.thy` lines 173–192). -/
private theorem exp_neg_two_div_le_correction_factor {σ : ℝ} {m b i : ℕ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hb : (b : ℝ) ≤ σ * m / 2) (hib : i < b) :
    Real.exp (-2 * (i : ℝ) / (σ * m)) ≤ 1 - (1 - σ) * i / (σ * ((m : ℝ) - i)) := by
  have him : (i : ℝ) < m := by
    have hib' : (i : ℝ) < (b : ℝ) := by exact_mod_cast hib
    nlinarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hσmpos : (0 : ℝ) < σ * m := mul_pos hσ0 hmpos
  have hxnn : (0 : ℝ) ≤ (i : ℝ) / (σ * m) := div_nonneg (Nat.cast_nonneg i) hσmpos.le
  have hxle : (i : ℝ) / (σ * m) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hσmpos (by norm_num)]
    have hib' : (i : ℝ) < (b : ℝ) := by exact_mod_cast hib
    nlinarith
  have hstep1 : Real.exp (-2 * ((i : ℝ) / (σ * m))) ≤ 1 - (i : ℝ) / (σ * m) :=
    exp_neg_two_mul_le_one_sub hxnn hxle
  have hrw : (-2 * (i : ℝ) / (σ * m)) = -2 * ((i : ℝ) / (σ * m)) := by ring
  have hib' : (i : ℝ) < (b : ℝ) := by exact_mod_cast hib
  have hiσm : (i : ℝ) ≤ σ * m := by nlinarith
  rw [hrw]
  refine hstep1.trans ?_
  rw [sub_le_sub_iff_left]
  rw [div_le_div_iff₀ (mul_pos hσ0 (by linarith : (0 : ℝ) < (m:ℝ) - i)) hσmpos]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg i) hσ0.le) (sub_nonneg.2 hiσm)]


private lemma fact_D1_73_eq {σ : ℝ} {m b : ℕ} (hσ0 : 0 < σ) (hbm : (b : ℝ) < m) :
    (descPochhammer ℝ b).eval (σ * m) / b.factorial =
      σ ^ b * (∏ i ∈ Finset.range b, (1 - ((1 - σ) * (i : ℝ)) / (σ * ((m : ℝ) - i)))) *
        (m.choose b : ℝ) := by
  have hchoose_pos : (0 : ℝ) < (m.choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos (by exact_mod_cast hbm : b < m).le
  rw [← fact_D1_73_aux hσ0 hbm]
  field_simp

/-- **The upper bound half of Fact D1, equation (73) in arXiv v1.** Lean counterpart of
the `upper` fact inside Isabelle's `Fact_D1_73` (`Big_Blue_Steps.thy` lines
165–172). -/
private theorem fact_D1_73_upper {σ : ℝ} {m b : ℕ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hb : (b : ℝ) ≤ σ * m / 2) (hbm : (b : ℝ) < m) :
    (descPochhammer ℝ b).eval (σ * m) / b.factorial ≤ σ ^ b * (m.choose b : ℝ) := by
  rw [fact_D1_73_eq hσ0 hbm]
  have hprodle : (∏ i ∈ Finset.range b, (1 - ((1 - σ) * (i : ℝ)) / (σ * ((m : ℝ) - i)))) ≤ 1 :=
    Finset.prod_le_one₀
      (fun i hi => ((Real.exp_pos _).trans_le
        (exp_neg_two_div_le_correction_factor hσ0 hσ1 hb (Finset.mem_range.1 hi))).le)
      fun i hi => sub_le_self _ (div_nonneg (mul_nonneg (by linarith)
        (Nat.cast_nonneg i)) (mul_nonneg hσ0.le (by
          have : (i : ℝ) < b := by exact_mod_cast Finset.mem_range.1 hi
          linarith)))
  calc σ ^ b * (∏ i ∈ Finset.range b, (1 - ((1 - σ) * (i : ℝ)) / (σ * ((m : ℝ) - i)))) *
        (m.choose b : ℝ)
      ≤ σ ^ b * 1 * (m.choose b : ℝ) := by gcongr
    _ = σ ^ b * (m.choose b : ℝ) := by rw [mul_one]

/-- **The lower bound half of Fact D1, equation (73) in arXiv v1.** Lean counterpart of
the `lower` fact inside Isabelle's `Fact_D1_73` (`Big_Blue_Steps.thy` lines
193–207). -/
theorem fact_D1_73_lower {σ : ℝ} {m b : ℕ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hb : (b : ℝ) ≤ σ * m / 2) (hbm : (b : ℝ) < m) :
    σ ^ b * (m.choose b : ℝ) * Real.exp (-(b : ℝ) ^ 2 / (σ * m)) ≤
      (descPochhammer ℝ b).eval (σ * m) / b.factorial := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hσmpos : (0 : ℝ) < σ * m := mul_pos hσ0 hmpos
  have hprod_ge : Real.exp (-(b : ℝ) ^ 2 / (σ * m)) ≤
      ∏ i ∈ Finset.range b, (1 - ((1 - σ) * (i : ℝ)) / (σ * ((m : ℝ) - i))) :=
    calc Real.exp (-(b : ℝ) ^ 2 / (σ * m))
        ≤ Real.exp (∑ i ∈ Finset.range b, (-2 * (i : ℝ) / (σ * m))) := by
          refine Real.exp_le_exp.2 ?_
          rw [← Finset.sum_div, ← Finset.mul_sum]
          exact div_le_div_of_nonneg_right (by linarith [sum_range_cast_le b]) hσmpos.le
      _ = ∏ i ∈ Finset.range b, Real.exp (-2 * (i : ℝ) / (σ * m)) := Real.exp_sum _ _
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i hi =>
          exp_neg_two_div_le_correction_factor hσ0 hσ1 hb (Finset.mem_range.1 hi)
  rw [fact_D1_73_eq hσ0 hbm]
  calc σ ^ b * (m.choose b : ℝ) * Real.exp (-(b : ℝ) ^ 2 / (σ * m))
      = σ ^ b * Real.exp (-(b : ℝ) ^ 2 / (σ * m)) * (m.choose b : ℝ) := by ring
    _ ≤ _ := by gcongr

/-- **Fact D1, equation (73) in arXiv v1.** Lean counterpart of Isabelle's `Fact_D1_73`
(`Big_Blue_Steps.thy` lines 147–210), combining `fact_D1_73_upper` and
`fact_D1_73_lower`. -/
private theorem fact_D1_73 {σ : ℝ} {m b : ℕ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hb : (b : ℝ) ≤ σ * m / 2) (hbm : (b : ℝ) < m) :
    σ ^ b * (m.choose b : ℝ) * Real.exp (-(b : ℝ) ^ 2 / (σ * m)) ≤
        (descPochhammer ℝ b).eval (σ * m) / b.factorial ∧
      (descPochhammer ℝ b).eval (σ * m) / b.factorial ≤ σ ^ b * (m.choose b : ℝ) :=
  ⟨fact_D1_73_lower hσ0 hσ1 hb hbm, fact_D1_73_upper hσ0 hσ1 hb hbm⟩

end CGMS

end FactD173

/-!
### `Big_Blue_4_1`: the bigness conditions `Blue_4_1` needs

Lean counterpart of Isabelle's `Big_Blue_4_1` (`Big_Blue_Steps.thy` lines
316–369): a conjunction of
five conditions on `l` (and, for three of them, on `μ` ranging over a fixed
interval `[μ0, μ1]`) that eventually all hold as `l → ∞`, which the main
`Blue_4_1` theorem needs as a hypothesis. Isabelle proves the whole
conjunction via `real_asymp` (an asymptotics automation
tactic with no Lean/Mathlib equivalent) combined with `eventually_all_geI0`
(a "uniform in a parameter ranging over a compact interval" helper).
-/

section BigBlue41

namespace CGMS

/-- **Eventually, `m_of l ≥ 12`.** The first (and `μ`-independent, hence
simplest) conjunct of Isabelle's `Big_Blue_4_1` (`Big_Blue_Steps.thy` line
332: `∀^∞l. 12 ≤ m_of l`). -/
theorem eventually_twelve_le_mOf : ∀ᶠ l : ℕ in Filter.atTop, 12 ≤ mOf l := by
  filter_upwards [Filter.eventually_ge_atTop 1728] with l hl
  have hl' : (1728 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have h1728 : (1728 : ℝ) ^ ((2 : ℝ) / 3) = 144 := by
    have heq : (1728 : ℝ) = (12 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [heq, ← Real.rpow_natCast (12 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  have hmono : (1728 : ℝ) ^ ((2 : ℝ) / 3) ≤ (l : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by norm_num) hl' (by norm_num)
  have h12le : (12 : ℝ) ≤ (l : ℝ) ^ ((2 : ℝ) / 3) := by rw [h1728] at hmono; linarith
  have hceil : (l : ℝ) ^ ((2 : ℝ) / 3) ≤ (mOf l : ℝ) := Nat.le_ceil _
  have h12le' : (12 : ℝ) ≤ (mOf l : ℝ) := le_trans h12le hceil
  exact_mod_cast h12le'

end CGMS

end BigBlue41

/-!
### `Big_Blue_4_1`'s `μ`-dependent conjuncts

Lean counterpart of the `μ`-dependent conjuncts of Isabelle's
`Big_Blue_4_1` (`Big_Blue_Steps.thy` lines 316–369), using the interval-uniformity helpers
`eventually_all_geI0`/`eventually_all_geI1` (`CGMS.Book.Basic`).
-/

section BigBlue41Conjuncts

namespace CGMS

/-- **Eventually, `(6/μ)^(12/5) ≤ l` for every `μ` in `[μ0,μ1]`.** Lean
counterpart of the second conjunct of Isabelle's `Big_Blue_4_1`
(`Big_Blue_Steps.thy` lines 334–337). -/
theorem eventually_six_div_mu_rpow_le (μ0 μ1 : ℝ) (hμ0 : 0 < μ0) :
    ∀ᶠ l : ℕ in Filter.atTop, ∀ μ, μ0 ≤ μ ∧ μ ≤ μ1 → (6 / μ) ^ ((12 : ℝ) / 5) ≤ (l : ℝ) := by
  apply eventually_all_geI0 (a := μ0) (b := μ1) (L := 0)
  · obtain ⟨N, hN⟩ := exists_nat_ge ((6 / μ0) ^ ((12 : ℝ) / 5))
    filter_upwards [Filter.eventually_ge_atTop N] with l hl
    exact hN.trans (by exact_mod_cast hl)
  · intro l x hP hμ0x _ _
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le hμ0 hμ0x
    have h6x : (6 : ℝ) / x ≤ 6 / μ0 := div_le_div_of_nonneg_left (by norm_num) hμ0 hμ0x
    calc (6 / x) ^ ((12 : ℝ) / 5) ≤ (6 / μ0) ^ ((12 : ℝ) / 5) :=
          Real.rpow_le_rpow (div_nonneg (by norm_num) hxpos.le) h6x (by norm_num)
      _ ≤ (l : ℝ) := hP

/-- **Eventually, `2/l < μ` for every `μ` in `[μ0,μ1]`.** Lean counterpart
of the fourth conjunct of Isabelle's `Big_Blue_4_1` (`Big_Blue_Steps.thy`
line 353). As with `eventually_six_div_mu_rpow_le`, the worst case over
`[μ0,μ1]` is `μ = μ0` (the smallest `μ`, hardest for `2/l` to stay below),
so a single concrete threshold suffices. -/
theorem eventually_two_div_l_lt_mu (μ0 μ1 : ℝ) (hμ0 : 0 < μ0) :
    ∀ᶠ l : ℕ in Filter.atTop, ∀ μ, μ0 ≤ μ ∧ μ ≤ μ1 → 2 / (l : ℝ) < μ := by
  apply eventually_all_geI0 (a := μ0) (b := μ1) (L := 0)
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 / μ0)
    filter_upwards [Filter.eventually_ge_atTop N] with l hl
    have hNl : (N : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    have h2 : (2 : ℝ) < (N : ℝ) * μ0 := by
      rw [div_lt_iff₀ hμ0] at hN
      linarith
    have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by norm_num [h0] at h2
    have hlpos : 0 < l := lt_of_lt_of_le hNpos hl
    have hlpos' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hlpos
    rw [div_lt_iff₀ hlpos']
    nlinarith [mul_le_mul_of_nonneg_right hNl hμ0.le]
  · intro l x hP hμ0x _ _
    linarith

end CGMS

end BigBlue41Conjuncts
