/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.Book.Basic
import LeanPool.CGMS.Ramsey.Pullback
import LeanPool.CGMS.ForMathlib.SimpleGraph

/-!
# The setup for Theorem 9.1: good cliques and the `q`-induction

Theorem 9.1 of the paper (`Far_9_1` in Isabelle) is the first of the "far from the diagonal"
lemmas: it handles the case where the colouring has no Red `k`-clique and no Blue `l`-clique and
`l` is much smaller than `k`. Its proof starts by growing a cardinality-maximal *good* Blue
clique `W` and then recursing into the common Blue neighbourhood `U` of `W`. This file collects
the supporting facts for that argument that do not depend on the book machinery: the
binomial-coefficient identities `kl_choose` and `far91_induction`, the lower-bound ratio
`uLowerBoundRatio`, the notion of a good clique together with the extremal step showing that a
maximal good clique can always be extended unless the Red density of `U` is large
(`far91_gd_RedU_ge`), and the restriction of a `NoCliques` bundle to a subset of vertices.

This file translates part of the Isabelle theory `Far_From_Diagonal.thy` (lines 379–1487) from
L. C. Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.far91_induction`: the `q`-induction bound inside the proof of `Far_9_1`.
* `CGMS.kl_choose`: a binomial-coefficient identity expressed as a telescoping product.
* `CGMS.uLowerBoundRatio`: the lower-bound ratio `(1+ξ)^m · ∏_{i<m} (l-i)/(k+l-i)`.
* `CGMS.far91_cardU_gt`: the bound `card U > 3l+1` on the common neighbourhood of a maximal
  good clique.
* `CGMS.NoCliques.isGoodClique`: the notion of a good Blue clique.
* `CGMS.NoCliques.exists_max_isGoodClique`: a cardinality-maximal good clique exists.
* `CGMS.NoCliques.far91_isGoodClique_insert`: adding a suitable vertex to a good clique keeps it
  good.
* `CGMS.NoCliques.restrict`: restriction of a `NoCliques` bundle to a subset of vertices.
* `CGMS.NoCliques.far91_gd_RedU_ge`: the Red density of the common Blue neighbourhood of a maximal
  good clique is large.
* `CGMS.far91_YMK`: the numeric bound `γ - γ' ≤ m/k`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### The numeric facts about `ekl20`

Lean counterpart of Isabelle's local `ekl20`/`exp120` (`Far_From_Diagonal.thy` lines ~1350–1358,
inside the proof of the final theorem `Far_9_1`): `ekl20 := exp(k/(20(k+l)))` satisfies
`exp(δk) = ekl20^l` (where `δ := l/(k+l)/20`) and `ekl20 ≤ 1+ξ` (`ξ := 1/15`). These are the
numeric facts feeding the `q`-induction bound below. They depend only on `k` and `l`; in
particular the step `ekl20 ≤ exp(1/20)` is pure `k ≤ k+l` monotonicity and does not use the
extremal argument about good cliques.
-/

section Ekl20

namespace CGMS

/-- **`NumericExpOneTwentieth`**: `exp(1/20) ≤ 1 + 1/15` (`≈ 1.0513 ≤ 1.0667`), a concrete,
free-variable-free numeric inequality. Lean counterpart of Isabelle's `approximation 10` call
inside `Far_9_1` (`Far_From_Diagonal.thy` line ~1357), taken as an explicit hypothesis rather
than reproved, as for the other facts needing numeric verification. -/
@[expose] def NumericExpOneTwentieth : Prop := Real.exp (1 / 20 : ℝ) ≤ 1 + 1 / 15

/-- **`ekl20 ≤ exp(1/20)`**: pure `k ≤ k+l` monotonicity of `exp`, needing
only `k > 0` (so the denominator `20(k+l)` is positive). Lean counterpart
of the first half of Isabelle's `exp120` chain (`Far_From_Diagonal.thy`
line ~1354). -/
private theorem ekl20_le_exp_one_twentieth {k l : ℕ} (hk : 0 < k) :
    Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ≤ Real.exp (1 / 20 : ℝ) := by
  apply Real.exp_le_exp.mpr
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hklpos : (0 : ℝ) < 20 * ((k : ℝ) + l) := by positivity
  rw [div_le_div_iff₀ hklpos (by norm_num : (0 : ℝ) < 20)]
  have hlnn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  nlinarith

/-- **`ekl20 ≤ 1 + ξ`** (`ξ := 1/15`). Lean counterpart of Isabelle's
`exp120` (`Far_From_Diagonal.thy` line ~1358). -/
private theorem ekl20_le_one_add_xi {k l : ℕ} (hk : 0 < k) (hnum : NumericExpOneTwentieth) :
    Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ≤ 1 + 1 / 15 :=
  le_trans (ekl20_le_exp_one_twentieth hk) hnum

/-- **`0 < ekl20`**. Lean counterpart of Isabelle's `ekl20_gt0`
(`Far_From_Diagonal.thy` line ~1359). -/
private theorem ekl20_pos (k l : ℕ) : 0 < Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) :=
  Real.exp_pos _

/-- **`exp(δk) = ekl20^l`**, where `δ := l/(k+l)/20`. Lean counterpart of
Isabelle's `ekl20_eq` (`Far_From_Diagonal.thy` line ~1352), via `Real.exp_nat_mul`: the exponent
identity `l·(k/(20(k+l))) = (l/(k+l)/20)·k` is a pure `ring` fact. -/
private theorem exp_delta_k_eq_ekl20_pow (l k : ℕ) :
    Real.exp ((l : ℝ) / ((k : ℝ) + l) / 20 * k) =
      Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ^ l := by
  rw [← Real.exp_nat_mul]
  congr 1
  rcases eq_or_ne ((k : ℝ) + l) 0 with h0 | h0
  · simp [h0]
  · field_simp

end CGMS

end Ekl20

/-!
### `Far_9_1`'s `q`-induction bound

Lean counterpart of Isabelle's local induction inside the proof of the final theorem `Far_9_1`
(`Far_From_Diagonal.thy` lines ~1360–1400): for `1 ≤ q ≤ l`,
-/

section Far91Induction

namespace CGMS

/-- **`Far_9_1`'s `q`-induction bound**. Lean counterpart of the unnamed
induction inside `Far_9_1` (`Far_From_Diagonal.thy` lines ~1360–1400). -/
private theorem far91_induction {l k : ℕ} (hl : 0 < l) (l9k : 9 * l ≤ k)
    (E : ℝ) (hEpos : 0 < E) (hEeq : E = Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ^ l)
    (hnum : NumericExpOneTwentieth) :
    ∀ q, 1 ≤ q → q ≤ l →
      (3 * (l : ℝ) + (l + 1) - q) ≤ ((k + q).choose q : ℝ) / E * (1 + 1 / 15) ^ (l - q) := by
  intro q hq1
  induction q, hq1 using Nat.le_induction with
  | base =>
    intro hql
    -- base case `q = 1`: `4l ≤ (k+1)/E · (1+ξ)^(l-1)`
    have hekl0 : 0 ≤ Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) := (ekl20_pos k l).le
    have hekl : Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ≤ 1 + 1 / 15 :=
      ekl20_le_one_add_xi (by omega) hnum
    have hEeq' : E = Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ^ (l - 1) *
        Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) := by
      rw [hEeq, ← pow_succ]
      congr 1
      omega
    have hEle : E ≤ 2 * (1 + 1 / 15 : ℝ) ^ (l - 1) := by
      rw [hEeq']
      calc Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ^ (l - 1) *
            Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l)))
          ≤ (1 + 1 / 15 : ℝ) ^ (l - 1) * 2 := by
            gcongr
            linarith
        _ = _ := by ring
    have hl9kR : (9 : ℝ) * l ≤ (k : ℝ) := by exact_mod_cast l9k
    have hpow : (0 : ℝ) < (1 + 1 / 15 : ℝ) ^ (l - 1) := by positivity
    rw [Nat.choose_one_right, div_mul_eq_mul_div, le_div_iff₀ hEpos]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hEle (by positivity : (0 : ℝ) ≤ 4 * l),
      mul_le_mul_of_nonneg_right (by linarith : 8 * (l : ℝ) ≤ (k : ℝ) + 1) hpow.le]
  | succ q hq ih =>
    intro hql1
    have hmono : ((k + q).choose q : ℝ) ≤ ((k + q).choose (q + 1) : ℝ) :=
      mod_cast Nat.choose_le_succ_of_lt_half_left (by omega)
    have hpascal : (((k + (q + 1)).choose (q + 1) : ℕ) : ℝ) =
        ((k + q).choose q : ℝ) + ((k + q).choose (q + 1) : ℝ) := by
      rw [show k + (q + 1) = (k + q) + 1 from rfl, Nat.choose_succ_succ]
      push_cast; rfl
    have hpow : (1 + 1 / 15 : ℝ) ^ (l - q) =
        (1 + 1 / 15 : ℝ) * (1 + 1 / 15 : ℝ) ^ (l - (q + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    push_cast
    rw [hpascal]
    calc 3 * (l : ℝ) + (l + 1) - (q + 1)
        ≤ ((k + q).choose q : ℝ) / E * (1 + 1 / 15) ^ (l - q) := by linarith [ih (by omega)]
      _ = ((k + q).choose q : ℝ) * (1 + 1 / 15) * (1 + 1 / 15) ^ (l - (q + 1)) / E := by
          rw [hpow]; ring
      _ ≤ (((k + q).choose q : ℝ) + ((k + q).choose (q + 1) : ℝ)) *
            (1 + 1 / 15) ^ (l - (q + 1)) / E := by
          gcongr
          linarith
      _ = _ := by ring

end CGMS

end Far91Induction

/-!
### `kl_choose`

Lean counterpart of Isabelle's `kl_choose` (`Far_From_Diagonal.thy` lines 1161–1189), a
free-standing arithmetical lemma with no graph content and the first supporting fact for the final
private theorem `Far_9_1`: a binomial-coefficient identity expressing `(k+l-m choose l-m)` as
`(k+l choose l)` times a telescoping product of ratios.
-/

section KlChoose

namespace CGMS

/-- **`kl_choose`**: `(k+l choose l) = (k+l-m choose l-m) / PM`, where
`PM = ∏_{i<m} (l-i)/(k+l-i)`. Lean counterpart of Isabelle's `kl_choose`
(`Far_From_Diagonal.thy` lines 1161–1189). -/
theorem kl_choose (l k m : ℕ) (hml : m < l) :
    ((k + l).choose l : ℝ) =
      ((k + l - m).choose (l - m) : ℝ) /
        ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i) := by
  classical
  have hmlk : m ≤ l := hml.le
  have hmkl : m ≤ k + l := le_trans hmlk (Nat.le_add_left l k)
  have hlm0 : l.choose m ≠ 0 := (Nat.choose_pos hmlk).ne'
  have hlm0R : (l.choose m : ℝ) ≠ 0 := by exact_mod_cast hlm0
  -- The pure `Nat` identity: choosing `l` from `k+l` then `m` from that `l`
  -- equals choosing `m` from `k+l` then `l-m` more from the remaining `k+l-m`.
  have hcm : (k + l).choose l * l.choose m = (k + l).choose m * (k + l - m).choose (l - m) :=
    Nat.choose_mul hmlk
  have hcmR : ((k + l).choose l : ℝ) * (l.choose m : ℝ) =
      ((k + l).choose m : ℝ) * ((k + l - m).choose (l - m) : ℝ) := by exact_mod_cast hcm
  -- `PM = l.choose m / (k+l).choose m`, via `descFactorial`
  have hprod : ∀ n : ℕ, m ≤ n → (∏ i ∈ Finset.range m, ((n : ℝ) - i)) = (n.descFactorial m : ℝ) :=
    fun n hn => by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      exact Finset.prod_congr rfl fun i hi => by
        rw [Nat.cast_sub (by have := Finset.mem_range.1 hi; omega)]
  have hPM : (∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i)) =
      (l.choose m : ℝ) / ((k + l).choose m : ℝ) := by
    have hkl := hprod (k + l) hmkl
    push_cast at hkl
    rw [Finset.prod_div_distrib, hprod l hmlk, hkl]
    have hdl : (l.descFactorial m : ℝ) = (Nat.factorial m : ℝ) * (l.choose m : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose l m
    have hdkl : ((k + l).descFactorial m : ℝ) =
        (Nat.factorial m : ℝ) * ((k + l).choose m : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (k + l) m
    have hmfacR : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    rw [hdl, hdkl]
    field_simp
  rw [hPM, div_div_eq_mul_div, eq_div_iff hlm0R]
  linear_combination hcmR

end CGMS

end KlChoose

/-!
### `U_lower_bound_ratio`

Lean counterpart of Isabelle's local `U_lower_bound_ratio` (`Far_From_Diagonal.thy` line ~1249,
inside the proof of the final theorem `Far_9_1`): `U_lower_bound_ratio m = (1+ξ)^m ·
∏_{i<m} (l-i)/(k+l-i)` with `ξ := 1/15` fixed. This is the lower-bound ratio that the
`is_good_clique`/maximal-clique extremal argument tracks as it grows a Blue clique one vertex at
a time. It is defined as a standalone function of `(l k m : ℕ)` (matching the product `PM` of
`kl_choose`, with the extra factor `(1+ξ)^m`), together with the two basic facts about it that
the proof of `Far_9_1` uses: positivity, and the one-step recursion.
-/

section UBound

namespace CGMS

/-- **`U_lower_bound_ratio`**: `(1+1/15)^m · ∏_{i<m} (l-i)/(k+l-i)`. Lean counterpart of
Isabelle's local `U_lower_bound_ratio` (`Far_From_Diagonal.thy` line ~1249, inside `Far_9_1`). -/
@[expose] noncomputable def uLowerBoundRatio (l k m : ℕ) : ℝ :=
  (1 + (1 : ℝ) / 15) ^ m * ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i)

/-- **The one-step recursion**: `U(m+1) = U(m) · (1+1/15) · (l-m)/(k+l-m)`.
Lean counterpart of Isabelle's `ulb_ins` (`Far_From_Diagonal.thy` line ~1487, inside `Far_9_1`).
A pure algebraic identity (`Finset.prod_range_succ`) that needs no hypothesis on `m`, unlike the
positivity fact below. -/
private theorem uLowerBoundRatio_succ (l k m : ℕ) :
    uLowerBoundRatio l k (m + 1) =
      uLowerBoundRatio l k m * (1 + (1 : ℝ) / 15) * (((l : ℝ) - m) / ((k + l : ℝ) - m)) := by
  unfold uLowerBoundRatio
  rw [Finset.prod_range_succ]
  ring

/-- **Positivity**: `0 < U(m)` whenever `m ≤ l` (so every factor `(l-i)`,
`i < m ≤ l`, is a positive real subtraction) and `k > 0` (so every factor
`(k+l-i)` is positive too). -/
private theorem uLowerBoundRatio_pos {l k m : ℕ} (hml : m ≤ l) (hk : 0 < k) :
    0 < uLowerBoundRatio l k m := by
  unfold uLowerBoundRatio
  refine mul_pos (by positivity) (Finset.prod_pos fun i hi => ?_)
  have : (i : ℝ) < l := by exact_mod_cast (Finset.mem_range.1 hi).trans_le hml
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  exact div_pos (by linarith) (by linarith)

end CGMS

end UBound

/-!
### `Far_9_1`'s `card U > 3l+1` bound

Lean counterpart of the step inside the proof of `Far_9_1` that Paulson describes as a "huge
effort just to show that `U` is nontrivial" (`Far_From_Diagonal.thy` lines 1208–1226): combining
`far91_induction` (at `q := l-m`) with `kl_choose` and the bound `n·exp(δk) > (k+l choose l)`
gives `card U > 3l+1`, where `U` is the common Blue neighbourhood of the maximal good clique `W`
(`m := card W`). The quantity `card U` enters only through the defining inequality of
`is_good_clique`, so it is threaded here as `hcardU`, an abstract bound on any `Ucard : ℕ`.
-/

section Far91CardU

namespace CGMS

/-- **`n·uLowerBoundRatio l k m > 3l+1+m`**. Lean counterpart of Isabelle's
`U_MINUS_M` (`Far_From_Diagonal.thy` line ~1222), the same content as the internal `hfin` of
`far91_cardU_gt`, exposed standalone. -/
theorem far91_n_ulb_gt_3l1m {l k m n : ℕ} (hl9k : 9 * l ≤ k) (hml : m < l)
    (hnum : NumericExpOneTwentieth)
    (hnexp_gt : ((k + l).choose l : ℝ) <
      (n : ℝ) * Real.exp ((l : ℝ) / ((k : ℝ) + l) / 20 * k)) :
    (3 * (l : ℝ) + 1 + m) < (n : ℝ) * uLowerBoundRatio l k m := by
  have hlpos : 0 < l := by omega
  have hEpos : (0 : ℝ) < Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ^ l := by positivity
  have hEeq : Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ^ l =
      Real.exp ((l : ℝ) / ((k : ℝ) + l) / 20 * k) :=
    (exp_delta_k_eq_ekl20_pow l k).symm
  have hind := far91_induction hlpos hl9k
      (Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ^ l) hEpos rfl hnum (l - m) (by omega) (by omega)
  rw [show l - (l - m) = m by omega, Nat.cast_sub hml.le] at hind
  -- bridge to `kl_choose`
  have hklchoose := kl_choose l k m hml
  rw [show k + l - m = k + (l - m) by omega] at hklchoose
  have hPMpos : (0 : ℝ) < ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i) :=
    Finset.prod_pos fun i hi => by
      have : (i : ℝ) < l := by exact_mod_cast (Finset.mem_range.1 hi).trans hml
      exact div_pos (by linarith) (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  rw [show ((k + (l - m)).choose (l - m) : ℝ) = ((k + l).choose l : ℝ) *
      ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i) by rw [hklchoose]; field_simp]
    at hind
  have hdiv : ((k + l).choose l : ℝ) / Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ^ l <
      (n : ℝ) := by
    rw [div_lt_iff₀ hEpos, hEeq]
    linarith
  have hlt := mul_lt_mul_of_pos_right hdiv
    (by positivity : (0 : ℝ) < (∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i)) *
      (1 + 1 / 15 : ℝ) ^ m)
  unfold uLowerBoundRatio
  rw [mul_div_right_comm] at hind
  have hrearr : ((k + l).choose l : ℝ) / Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ^ l *
      (∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i)) * (1 + 1 / 15 : ℝ) ^ m =
      ((k + l).choose l : ℝ) / Real.exp ((k : ℝ) / (20 * ((k : ℝ) + l))) ^ l *
        ((∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i)) * (1 + 1 / 15 : ℝ) ^ m) := by
    ring
  linarith

/-- **`card U > 3l+1`**. Lean counterpart of Isabelle's `cardU_gt`
(`Far_From_Diagonal.thy` line 1225). -/
theorem far91_cardU_gt {l k m n Ucard : ℕ} (hl9k : 9 * l ≤ k) (hml : m < l)
    (hnum : NumericExpOneTwentieth)
    (hcardU : (n : ℝ) * uLowerBoundRatio l k m - m ≤ (Ucard : ℝ))
    (hnexp_gt : ((k + l).choose l : ℝ) <
      (n : ℝ) * Real.exp ((l : ℝ) / ((k : ℝ) + l) / 20 * k)) :
    (3 * (l : ℝ) + 1) < (Ucard : ℝ) := by
  linarith [far91_n_ulb_gt_3l1m hl9k hml hnum hnexp_gt]

end CGMS

end Far91CardU

/-!
### `is_good_clique`

Lean counterpart of Isabelle's local `is_good_clique` (`Far_From_Diagonal.thy` line ~1279, inside
the proof of the final theorem `Far_9_1`): a Blue clique `K` is *good* (relative to a bound `i`)
when its common Blue neighbourhood has at least `i · U_lower_bound_ratio(|K|) - |K|` elements.
The maximal-clique extremal argument of `Far_9_1` repeatedly extends a cardinality-maximal good
clique by one vertex at a time.
-/

section IsGoodClique

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques)

/-- **`is_good_clique`**: `K` is a Blue clique whose common Blue neighbourhood has size
`≥ i · U_lower_bound_ratio(|K|) - |K|`. Lean counterpart of Isabelle's local `is_good_clique`
(`Far_From_Diagonal.thy` line ~1279, inside `Far_9_1`). -/
@[expose] noncomputable def isGoodClique (i : ℕ) (K : Finset P.V) : Prop :=
  P.Blue.IsClique K ∧
    (i : ℝ) * uLowerBoundRatio P.l P.k K.card - K.card ≤
      ((Finset.univ.filter (fun v => ∀ w ∈ K, P.Blue.Adj v w)).card : ℝ)

/-- **A good clique is smaller than `l`.** Lean counterpart of Isabelle's
`is_good_card` (`Far_From_Diagonal.thy` line ~1288): if `K` had `card K ≥
l`, some `l`-subset of it would be a Blue `l`-clique, contradicting
`noBlueClique`. -/
theorem isGoodClique_card_lt {i : ℕ} {K : Finset P.V} (hgood : P.isGoodClique i K) :
    K.card < P.l := by
  by_contra hge
  push Not at hge
  apply P.noBlueClique
  have hclique : P.Blue.IsNClique K.card K := ⟨hgood.1, rfl⟩
  obtain ⟨K', -, hK'⟩ := exists_subclique_of_isNClique hclique hge
  exact ⟨K', hK'⟩

/-- **The empty clique is good**, provided `i ≤ n`. Lean counterpart of
Isabelle's `GC ≠ {}` (`Far_From_Diagonal.thy` line ~1296): with `K = ∅` the
common Blue-neighbourhood is all of `V`, and `uLowerBoundRatio _ _ 0 = 1`
(an empty product), so the defining inequality is exactly `i ≤ n`. -/
theorem isGoodClique_empty {i : ℕ} (hi : i ≤ P.n) : P.isGoodClique i ∅ := by
  refine ⟨by simp, ?_⟩
  simpa [uLowerBoundRatio] using hi

open Classical in
/-- **A cardinality-maximal good clique exists**, provided `i ≤ n`. Lean counterpart of
Isabelle's extraction of `W` via `Max (card ' GC)` (`Far_From_Diagonal.thy` lines ~1299–1303),
using Mathlib's `Finset.exists_max_image` on `GC := Finset.univ.filter (isGoodClique P i)` (a
`Finset (Finset P.V)`, which avoids Isabelle's `Set.Finite`/`⊆ Pow V` detour since
`Finset P.V` is already a `Fintype`). -/
theorem exists_max_isGoodClique {i : ℕ} (hi : i ≤ P.n) :
    ∃ W : Finset P.V, P.isGoodClique i W ∧
      ∀ K : Finset P.V, P.isGoodClique i K → K.card ≤ W.card := by
  classical
  set GC : Finset (Finset P.V) := Finset.univ.filter (P.isGoodClique i) with hGCdef
  have hne : GC.Nonempty :=
    ⟨∅, by rw [hGCdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, P.isGoodClique_empty hi⟩⟩
  obtain ⟨W, hWGC, hWmax⟩ := GC.exists_max_image Finset.card hne
  rw [hGCdef, Finset.mem_filter] at hWGC
  refine ⟨W, hWGC.2, fun K hK => hWmax K ?_⟩
  rw [hGCdef, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hK⟩

end NoCliques

end CGMS

end IsGoodClique

/-!
### `extend_Blue_clique`

Lean counterpart of Isabelle's `extend_Blue_clique` (`Far_From_Diagonal.thy` lines 1301–1328,
inside the proof of the final theorem `Far_9_1`): if `K` is a Blue `(l-m)`-clique inside `U` (the
common Blue neighbourhood of a Blue `m`-clique `W`, disjoint from `K`), then `K ∪ W` is a full
Blue `l`-clique.
-/

section ExtendBlueClique

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques)

/-- **`extend_Blue_clique`**: a Blue clique inside the common Blue-
neighbourhood of another (disjoint) Blue clique unions with it to a full
Blue clique of the combined size. Lean counterpart of Isabelle's `extend_
Blue_clique` (`Far_From_Diagonal.thy` lines 1301–1328). -/
theorem extend_blue_clique {W K : Finset P.V}
    (hWclique : P.Blue.IsClique W) (hKclique : P.Blue.IsClique K)
    (hKsub : K ⊆ Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w))
    (hdisjKW : Disjoint K W) {r : ℕ} (hcard : K.card + W.card = r) :
    HasBlueClique P.C r := by
  have hAllEdges : AllEdgesBetween P.Blue (K : Set P.V) (W : Set P.V) := by
    intro x hx y hy _
    have hx' : x ∈ Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w) := hKsub hx
    simp only [Finset.mem_filter] at hx'
    exact hx'.2 y hy
  have hclique : P.Blue.IsClique ((K : Set P.V) ∪ (W : Set P.V)) :=
    isClique_union hKclique hWclique hAllEdges
  refine ⟨K ∪ W, ?_, ?_⟩
  · rw [Finset.coe_union]; exact hclique
  · rw [Finset.card_union_of_disjoint hdisjKW]; exact hcard

end NoCliques

end CGMS

end ExtendBlueClique

/-!
### From a low Red density to a high-Blue-degree vertex

Lean counterpart of the `§`/`x`/`*` steps inside `Far_9_1`'s proof of `gd_RedU_ge`
(`Far_From_Diagonal.thy` lines 1235–1251): from a Red-density upper bound on the graph of a
`NoCliques` bundle, derive a lower Blue-density bound via complementation (`§`), then extract a
single vertex whose Blue degree already meets a scaled version of that bound (`x`/`*`), via
`existsDensityEdgeDensity` specialised to `k := 1`.
-/

section Far91BlueDegree

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques)

/-- **`§`**: a Red-density upper bound on a `NoCliques` bundle gives a Blue-
density lower bound, via `graphDensity_add_graphDensity_compl` and
`blue_eq_compl_red`. Lean counterpart of the `§` step (`Far_From_Diagonal.
thy` line ~1237). -/
private theorem graphDensity_blue_ge_of_red_lt (hn2 : 2 ≤ P.n) {b : ℝ}
    (hlt : graphDensity P.Red < 1 - b) : b ≤ graphDensity P.Blue := by
  have hcompl := graphDensity_add_graphDensity_compl P.Red hn2
  rw [graphDensity_congr P.blue_eq_compl_red]
  linarith

end NoCliques

/-- **`x`/`*`**: some vertex's `B`-degree is at least `d · (n-1)`, whenever
`B`'s whole-graph density is at least `d`. Lean counterpart of the `x`/`*`
steps (`Far_From_Diagonal.thy` lines 1244–1251), specialising
`existsDensityEdgeDensity` to `k := 1` and converting `genDensity B {x}
{x}ᶜ` to `B.degree x / (n-1)`. -/
theorem exists_degree_ge_of_graphDensity_le {V : Type*} [Fintype V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (hn : 1 < Fintype.card V) (d : ℝ)
    (hd : d ≤ graphDensity B) :
    ∃ x : V, d * ((Fintype.card V : ℝ) - 1) ≤ ((B.neighborFinset x).card : ℝ) := by
  classical
  set n := Fintype.card V with hnV
  obtain ⟨U, hUcard, hUdensity⟩ := existsDensityEdgeDensity B (le_refl 1) hn
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hUcard
  refine ⟨x, ?_⟩
  have hgd : genDensity B {x} ({x} : Finset V)ᶜ = (B.degree x : ℝ) / ((n : ℝ) - 1) := by
    unfold genDensity edgeCard
    have hfilter : (({x} : Finset V)ᶜ.filter (B.Adj x)) = B.neighborFinset x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨fun hxy => (B.ne_of_adj h) hxy.symm, h⟩⟩
    simp only [Finset.sum_singleton, Finset.card_singleton]
    rw [hfilter, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_compl,
      Finset.card_singleton, Nat.cast_sub (by omega : (1 : ℕ) ≤ n)]
    norm_num
  rw [hgd] at hUdensity
  have hn1pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have := (le_div_iff₀ hn1pos).mp (hd.trans hUdensity)
  rwa [← SimpleGraph.card_neighborFinset_eq_degree] at this

end CGMS

end Far91BlueDegree

/-!
### The `ulb_ins` arithmetic chain of `Far_9_1`'s "`insert x W` is good" step

Lean counterpart of the purely numeric half of `Far_From_Diagonal.thy` lines 1271–1283 (inside
`Far_9_1`'s proof of `gd_RedU_ge`): the chain of `also have` steps from `ulb_ins`
(the one-step recursion `uLowerBoundRatio_succ`) through to `Suc m + (γ'+η) * (card U - 1)`, where
`γ' := (l-m)/(k+l-m)` and `η := (1/15) * γ'`.
-/

section Far91UlbStep

namespace CGMS

/-- **The `ulb_ins` chain**: from `n · ULB(m) ≤ m + Ucard` (`cardU`) and a lower bound `D` on
`(γ'+η)·(Ucard-1)` (the `*` fact obtained from `exists_degree_ge_of_graphDensity_le`, once bridged
to a common-Blue-neighbourhood cardinality), conclude `n · ULB(m+1) ≤ (m+1) + D`. This is the
numeric core of the defining inequality of `isGoodClique n (insert x W)`, leaving aside the
`card (insert x W)` bookkeeping. Lean counterpart of `Far_From_Diagonal.thy` lines 1271–1283. -/
private theorem far91_ulb_succ_le {l k m Ucard n : ℕ} (D : ℝ) (hml : m < l) (hl9k : 9 * l ≤ k)
    (hcardU : (n : ℝ) * uLowerBoundRatio l k m ≤ (m : ℝ) + Ucard)
    (hstar : ((((l : ℝ) - m) / ((k + l : ℝ) - m)) +
        (1 / 15) * (((l : ℝ) - m) / ((k + l : ℝ) - m))) * ((Ucard : ℝ) - 1) ≤ D) :
    (n : ℝ) * uLowerBoundRatio l k (m + 1) ≤ ((m : ℝ) + 1) + D := by
  set γ' : ℝ := ((l : ℝ) - m) / ((k + l : ℝ) - m) with hγ'def
  have hmlR : (m : ℝ) < l := by exact_mod_cast hml
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hdenpos : (0 : ℝ) < (k + l : ℝ) - m := by linarith
  have hγ'pos : 0 < γ' := div_pos (by linarith) hdenpos
  have hl9kR : (9 : ℝ) * l ≤ k := by exact_mod_cast hl9k
  have hγ'le : (1 + 1 / 15) * γ' ≤ 1 := by
    rw [hγ'def, ← mul_div_assoc, div_le_one hdenpos]
    linarith
  rw [uLowerBoundRatio_succ]
  nlinarith [mul_le_mul_of_nonneg_right hcardU (by positivity : (0 : ℝ) ≤ (1 + 1 / 15) * γ'),
    mul_le_mul_of_nonneg_left hγ'le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

end CGMS

end Far91UlbStep

/-!
### `insert x W` is a good clique

Lean counterpart of `Far_From_Diagonal.thy` lines 1259–1291 (inside `Far_9_1`'s proof of
`gd_RedU_ge`): given a good clique `W` and a vertex `x` Blue-adjacent to all of `W` (that is, `x`
lies in the common Blue neighbourhood of `W`), `insert x W` is itself a good clique. This
contradicts the maximality of `W` (`max49`, here `exists_max_isGoodClique`) and so closes
`gd_RedU_ge`.
-/

section Far91InsertGood

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques)

/-- **`NB_Int_U`, one level up**: the common Blue neighbourhood of
`insert x W` is `x`'s Blue neighbours intersected with the common Blue neighbourhood of `W`.
Lean counterpart of the set-level identity underlying `Far_From_Diagonal.thy`'s `NB_Int_U`
(line ~1270), stated directly for the `Finset.filter` vocabulary used by `isGoodClique` instead of
Isabelle's `Neighbours`/`Inter`. -/
theorem far91_filter_insert (W : Finset P.V) (x : P.V) :
    Finset.univ.filter (fun v => ∀ w ∈ insert x W, P.Blue.Adj v w) =
      P.Blue.neighborFinset x ∩ Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w) := by
  classical
  apply Finset.ext
  intro v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  constructor
  · intro h
    exact ⟨(h x (Or.inl rfl)).symm, fun w hw => h w (Or.inr hw)⟩
  · rintro ⟨hxv, hW⟩ w hw
    rcases hw with rfl | hw
    · exact hxv.symm
    · exact hW w hw

/-- **`insert x W` is good**, given `W` is good, `x` is Blue-adjacent to all of `W`, the standing
`9l ≤ k` bound, and a lower bound on `(γ'+η)·(card U - 1)` already phrased as a bound on the
common-Blue-neighbourhood cardinality of `insert x W` itself (`*`, bridged from the degree bound of
`exists_degree_ge_of_graphDensity_le`). Lean counterpart of `Far_From_Diagonal.thy` lines
1259–1291 (the `is_good_clique_def` proof inside `Far_9_1`), assembling `isClique_insert` with
`far91_ulb_succ_le`. -/
theorem far91_isGoodClique_insert {i : ℕ} {W : Finset P.V} {x : P.V}
    (hWgood : P.isGoodClique i W) (hxU : ∀ w ∈ W, P.Blue.Adj x w) (hl9k : 9 * P.l ≤ P.k)
    (hstar : ((((P.l : ℝ) - W.card) / ((P.k + P.l : ℝ) - W.card)) +
        (1 / 15) * (((P.l : ℝ) - W.card) / ((P.k + P.l : ℝ) - W.card))) *
        (((Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w)).card : ℝ) - 1) ≤
      ((Finset.univ.filter (fun v => ∀ w ∈ insert x W, P.Blue.Adj v w)).card : ℝ)) :
    P.isGoodClique i (insert x W) := by
  classical
  have hxW : x ∉ W := fun h => P.Blue.irrefl (hxU x h)
  have hcardU : (i : ℝ) * uLowerBoundRatio P.l P.k W.card ≤
      (W.card : ℝ) + (Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w)).card := by
    linarith [hWgood.2]
  have hulb := far91_ulb_succ_le
    (((Finset.univ.filter (fun v => ∀ w ∈ insert x W, P.Blue.Adj v w)).card : ℝ))
    (P.isGoodClique_card_lt hWgood) hl9k hcardU hstar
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

end Far91InsertGood

/-!
### Restricting a `NoCliques` bundle to a subset

Lean counterpart of the `Book_Basis`/`No_Cliques` reinterpretation that Isabelle's `Far_9_1` builds
on the common Blue neighbourhood `U` of the maximal good clique `W` (`Far_From_Diagonal.thy`
lines ~1428–1442: `interpret UBB: Book_Basis U (E ∩ Pow U) p0_min` and the later
`No_Cliques U (E∩Pow U) p0_min RedU BlueU (l-m) k` used to recurse into `Far_9_2`). Given a
`NoCliques` bundle `P` and a `Finset P.V` `U`, it produces a fresh `NoCliques` bundle on the
subtype `↥U`, with `k`/`l` unchanged, by pulling `P.C` back along the subtype embedding
`↥U ↪ P.V`.
-/

section NoCliquesRestrict

namespace CGMS

open SimpleGraph


namespace NoCliques

variable (P : NoCliques)

/-- **`restrict`**: a fresh `NoCliques` bundle on `↥U`, obtained by
pulling `P.C` back along the subtype embedding `↥U ↪ P.V`. Lean counterpart of the
`Book_Basis`/`No_Cliques U (E∩Pow U) ...`
reinterpretation inside `Far_9_1`. -/
@[expose] noncomputable def restrict (U : Finset P.V) : NoCliques where
  V := ↥U
  C := P.C.pullback (Function.Embedding.subtype (· ∈ U))
  k := P.k
  l := P.l
  l_le_k := P.l_le_k
  noRedClique := by
    intro ⟨K, hK⟩
    apply P.noRedClique
    have hcomap : EdgeLabeling.labelGraph (P.C.pullback (Function.Embedding.subtype (· ∈ U))) true =
        P.Red.comap (Function.Embedding.subtype (· ∈ U)) :=
      TopEdgeLabeling.labelGraph_pullback P.C (Function.Embedding.subtype (· ∈ U)) true
    rw [RedClique, hcomap] at hK
    exact ⟨_, isNClique_of_isNClique_comap hK⟩
  noBlueClique := by
    intro ⟨K, hK⟩
    apply P.noBlueClique
    have hcomap : EdgeLabeling.labelGraph
        (P.C.pullback (Function.Embedding.subtype (· ∈ U))) false =
        P.Blue.comap (Function.Embedding.subtype (· ∈ U)) :=
      TopEdgeLabeling.labelGraph_pullback P.C (Function.Embedding.subtype (· ∈ U)) false
    rw [BlueClique, hcomap] at hK
    exact ⟨_, isNClique_of_isNClique_comap hK⟩

/-- The vertex type of `P.restrict U` has `U.card` elements. -/
@[simp] theorem restrict_n (U : Finset P.V) : (P.restrict U).n = U.card :=
  Fintype.card_coe U

/-- `P.restrict U` has the same Red clique bound `k` as `P`. -/
@[simp] theorem restrict_k (U : Finset P.V) : (P.restrict U).k = P.k := rfl

/-- `P.restrict U` has the same Blue clique bound `l` as `P`. -/
@[simp] theorem restrict_l (U : Finset P.V) : (P.restrict U).l = P.l := rfl

/-- The Red graph of `P.restrict U` is the pullback of `P.Red` along `↥U ↪ P.V`. -/
private theorem restrict_Red (U : Finset P.V) :
    (P.restrict U).Red = P.Red.comap (Function.Embedding.subtype (· ∈ U)) :=
  TopEdgeLabeling.labelGraph_pullback P.C (Function.Embedding.subtype (· ∈ U)) true

/-- The Blue graph of `P.restrict U` is the pullback of `P.Blue` along `↥U ↪ P.V`. -/
private theorem restrict_Blue (U : Finset P.V) :
    (P.restrict U).Blue = P.Blue.comap (Function.Embedding.subtype (· ∈ U)) :=
  TopEdgeLabeling.labelGraph_pullback P.C (Function.Embedding.subtype (· ∈ U)) false

/-- The image of the subtype embedding `↥U ↪ P.V` is `U` itself. -/
theorem restrict_image_univ (U : Finset P.V) :
    Finset.univ.image (Function.Embedding.subtype (· ∈ U)) = U := by
  classical
  ext v
  simp

/-- **`restrictL`**: like `restrict`, a fresh `NoCliques` bundle on `↥U` pulling `P.C`
back along the subtype embedding of `U`, but with the forbidden Blue-clique size
*overridden* to a caller-supplied `l'` (and its own `noBlueClique` witness supplied by the caller)
rather than inherited as `P.l`. Lean counterpart of the `UBB_NC := No_Cliques U (E∩Pow U) p0_min
RedU BlueU (l-m) k` interpretation inside the `False` branch of `Far_9_1`
(`Far_From_Diagonal.thy` lines 384–392), where the recursive `Far_9_2` call needs a `NoCliques`
bundle whose own `l` is `l-m`, not `P.l`. The proof of `noRedClique` is reused from `restrict`
(it only depends on `k`, which is unchanged); `noBlueClique` cannot be reused, since Isabelle
derives it there from the enclosing `ccontr` hypothesis (`neg`) rather than from `P.noBlueClique`,
so it is taken here as an explicit hypothesis. -/
@[expose] noncomputable def restrictL (U : Finset P.V) (l' : ℕ) (hl'k : l' ≤ P.k)
    (hnoBlueClique : ¬ HasBlueClique (P.C.pullback (Function.Embedding.subtype (· ∈ U))) l') :
    NoCliques where
  V := ↥U
  C := P.C.pullback (Function.Embedding.subtype (· ∈ U))
  k := P.k
  l := l'
  l_le_k := hl'k
  noRedClique := by
    intro ⟨K, hK⟩
    apply P.noRedClique
    have hcomap : EdgeLabeling.labelGraph (P.C.pullback (Function.Embedding.subtype (· ∈ U))) true =
        P.Red.comap (Function.Embedding.subtype (· ∈ U)) :=
      TopEdgeLabeling.labelGraph_pullback P.C (Function.Embedding.subtype (· ∈ U)) true
    rw [RedClique, hcomap] at hK
    exact ⟨_, isNClique_of_isNClique_comap hK⟩
  noBlueClique := hnoBlueClique

variable {U : Finset P.V} {l' : ℕ} {hl'k : l' ≤ P.k}
  {hnb : ¬ HasBlueClique (P.C.pullback (Function.Embedding.subtype (· ∈ U))) l'}

/-- The vertex type of `P.restrictL U l' _ _` has `U.card` elements. -/
@[simp] theorem restrictL_n : (P.restrictL U l' hl'k hnb).n = U.card :=
  Fintype.card_coe U

/-- `P.restrictL U l' _ _` has the same Red clique bound `k` as `P`. -/
@[simp] theorem restrictL_k : (P.restrictL U l' hl'k hnb).k = P.k := rfl

/-- `P.restrictL U l' _ _` has Blue clique bound `l'`. -/
@[simp] theorem restrictL_l : (P.restrictL U l' hl'k hnb).l = l' := rfl

/-- The Red graph of `P.restrictL U l' _ _` is the pullback of `P.Red` along `↥U ↪ P.V`. -/
theorem restrictL_Red :
    (P.restrictL U l' hl'k hnb).Red = P.Red.comap (Function.Embedding.subtype (· ∈ U)) :=
  TopEdgeLabeling.labelGraph_pullback P.C (Function.Embedding.subtype (· ∈ U)) true

/-- The Blue graph of `P.restrictL U l' _ _` is the pullback of `P.Blue` along `↥U ↪ P.V`. -/
private theorem restrictL_Blue :
    (P.restrictL U l' hl'k hnb).Blue = P.Blue.comap (Function.Embedding.subtype (· ∈ U)) :=
  TopEdgeLabeling.labelGraph_pullback P.C (Function.Embedding.subtype (· ∈ U)) false

end NoCliques


end CGMS

end NoCliquesRestrict

/-!
### `gd_RedU_ge`: the capstone of the extremal argument in `Far_9_1`

Lean counterpart of `Far_From_Diagonal.thy` lines 1233–1295 (inside `Far_9_1`): given a
cardinality-maximal good clique `W` and `U` its common Blue neighbourhood, the restriction of the
colouring of `P` to `U` has Red density at least `1-γ'-η` (`γ' := (l-m)/(k+l-m)`,
`η := (1/15)γ'`, `m := card W`).
-/

section Far91GdRedUGe

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques)

/-- **`gd_RedU_ge`**: the restriction to `W`'s common Blue neighbourhood `U` (via
`f := (Function.Embedding.subtype (· ∈ U))`) has Red density at least `1-γ'-η`. Lean counterpart of
`Far_From_Diagonal.thy` lines 1233–1295, the capstone of the extremal argument in `Far_9_1`. -/
theorem far91_gd_RedU_ge {W U : Finset P.V}
    (hUdef : U = Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w))
    (hWgood : P.isGoodClique P.n W)
    (hWmax : ∀ K : Finset P.V, P.isGoodClique P.n K → K.card ≤ W.card)
    (hl9k : 9 * P.l ≤ P.k) (hUcard1 : 1 < U.card) :
    1 - ((((P.l : ℝ) - W.card) / ((P.k + P.l : ℝ) - W.card)) +
      (1 / 15) * (((P.l : ℝ) - W.card) / ((P.k + P.l : ℝ) - W.card))) ≤
      graphDensity (P.Red.comap (Function.Embedding.subtype (· ∈ U))) := by
  by_contra hcon
  push Not at hcon
  set γ' : ℝ := ((P.l : ℝ) - W.card) / ((P.k + P.l : ℝ) - W.card) with hγ'def
  set f : ↥U ↪ P.V := (Function.Embedding.subtype (· ∈ U)) with hfdef
  -- `§`: `P.Blue.comap f = (P.Red.comap f)ᶜ`, so a low Red density on `U` forces a high Blue
  -- density there
  have hcomap_compl : P.Blue.comap f = (P.Red.comap f)ᶜ := by
    ext a b
    simp only [SimpleGraph.comap_adj, P.blue_eq_compl_red, SimpleGraph.compl_adj,
      f.injective.ne_iff]
  have hUc : Fintype.card ↥U = U.card := Fintype.card_coe U
  have hcompl := graphDensity_add_graphDensity_compl (P.Red.comap f) (by omega)
  have hblue : γ' + (1 / 15) * γ' ≤ graphDensity (P.Blue.comap f) := by
    rw [graphDensity_congr hcomap_compl]; linarith
  obtain ⟨x', hxdeg⟩ :=
    exists_degree_ge_of_graphDensity_le (P.Blue.comap f) (by omega) (γ' + (1 / 15) * γ') hblue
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
  have hstar : (γ' + (1 / 15) * γ') *
      (((Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w)).card : ℝ) - 1) ≤
      ((Finset.univ.filter (fun v => ∀ w ∈ insert x W, P.Blue.Adj v w)).card : ℝ) := by
    rw [← hUdef]; exact hxdeg
  have hle := hWmax (insert x W) (P.far91_isGoodClique_insert hWgood hxU hl9k hstar)
  rw [Finset.card_insert_of_notMem hxW] at hle
  omega

end NoCliques

end CGMS

end Far91GdRedUGe

/-!
### `γ - γ' ≤ m/k`

Lean counterpart of `Far_From_Diagonal.thy` lines 379–382 (inside the `False` branch of
`Far_9_1`, `YMK`): `γ := l/(k+l)`, `γ' := (l-m)/(k+l-m)`. This is needed for the
`expexp`/`hnV`-equivalent numeric chain feeding `Far_9_2`.
-/

section Far91Ymk

namespace CGMS

/-- **`γ - γ' ≤ m/k`**. Lean counterpart of `Far_From_Diagonal.thy` lines 379–382 (`YMK`). -/
theorem far91_YMK {k l m : ℕ} (hml : m < l) (hk : 0 < k) :
    (l : ℝ) / ((k : ℝ) + l) - ((l : ℝ) - m) / (((k : ℝ) + l) - m) ≤ (m : ℝ) / k := by
  have hmR : (m : ℝ) < l := by exact_mod_cast hml
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlpos : (0 : ℝ) < l := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hklR : (0 : ℝ) < (k : ℝ) + l := by linarith
  have hklmR : (0 : ℝ) < (k : ℝ) + l - m := by linarith
  rw [div_sub_div _ _ hklR.ne' hklmR.ne', div_le_div_iff₀ (by positivity) hkR]
  have hY : (0 : ℝ) ≤ 2 * (k : ℝ) * l + (l : ℝ) ^ 2 - (m : ℝ) * ((k : ℝ) + l) := by
    nlinarith [mul_lt_mul_of_pos_right hmR hklR, mul_pos hkR hlpos]
  nlinarith [mul_nonneg hm0 hY]

end CGMS

end Far91Ymk
