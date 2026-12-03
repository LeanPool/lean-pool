/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Piecewise
public import Mathlib.Analysis.SpecialFunctions.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Binomial-coefficient and finite-sum lemmas used by the proof

Facts about binomial coefficients, descending Pochhammer symbols and finite sums and products,
used in the proof of the Campos–Griffiths–Morris–Sahasrabudhe theorem.

These lemmas mention nothing from this library and are candidates for Mathlib.
Some of these lemmas translate facts from L. C. Paulson's AFP entry *An Exponential
Improvement for Diagonal Ramsey*; each such lemma names the Isabelle fact it translates.

## Main declarations

* `CGMS.descPochhammer_eval_boundary_eq_zero`
* `CGMS.sum_range_cast_le`
* `CGMS.prod_range_ratio_telescope`
* `CGMS.choose_ge_div_pow`
* `CGMS.choose_le_choose_succ_succ`
* `CGMS.choose_one_le_choose_of_le_half`
* `CGMS.choose_ratio_telescope`
* `CGMS.card_powersetCard_mem_not_mem`
* `CGMS.choose_mul_eq_two_mul_choose_two_mul`

## References

* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

namespace CGMS

/-- **`descPochhammer ℝ k` vanishes exactly at the boundary `a = k - 1`,
when `k > 0`.** A building block for `convex_mfact` below. -/
theorem descPochhammer_eval_boundary_eq_zero {k : ℕ} (hk : 0 < k) :
    (descPochhammer ℝ k).eval ((k : ℝ) - 1) = 0 := by
  rw [descPochhammer_eval_eq_prod_range]
  refine Finset.prod_eq_zero (i := k - 1) (Finset.mem_range.2 (by omega)) ?_
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  rw [hcast]
  ring

open SimpleGraph in
/-- **The sum of the first `b` naturals is at most `b²/2`.** A building
block for the lower bound. -/
theorem sum_range_cast_le (b : ℕ) : (∑ i ∈ Finset.range b, (i : ℝ)) ≤ (b : ℝ) ^ 2 / 2 := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [ih]

open SimpleGraph in
/-- **General telescoping-product identity**: `∏_{j<n} f(j+1)/f(j) =
f(n)/f(0)`, given `f(0) ≠ 0` and every `f(j)` for `j<n` is nonzero —
note `f(n)` itself is *not* required to be nonzero, since it only ever
appears as a numerator. -/
theorem prod_range_ratio_telescope (f : ℕ → ℝ) (n : ℕ) (h0 : f 0 ≠ 0)
    (hpos : ∀ j < n, f j ≠ 0) :
    (∏ j ∈ Finset.range n, f (j + 1) / f j) = f n / f 0 := by
  induction n with
  | zero => rw [div_self h0]; simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun j hj => hpos j (by omega))]
    have hn : f n ≠ 0 := hpos n (by omega)
    field_simp

open Finset in
/-- **`n.choose r ≥ (n/r)^r`**, for `0 < r ≤ n`. Lean counterpart of
Isabelle's `gbinomial_ge_n_over_k_pow_k`. -/
theorem choose_ge_div_pow {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n) :
    ((n : ℝ) / r) ^ r ≤ (n.choose r : ℝ) := by
  -- `r! = ∏_{i<r} (r-i)` and `n.descFactorial r = ∏_{i<r} (n-i)`
  have hrev : ∏ j ∈ range r, (r - j) = Nat.factorial r := by
    rw [Nat.factorial_eq_prod_range_add_one, ← Finset.prod_range_reflect (fun i => i + 1) r]
    exact Finset.prod_congr rfl fun j hj => by have := Finset.mem_range.1 hj; omega
  have hdescR : (n.descFactorial r : ℝ) = ∏ i ∈ range r, ((n : ℝ) - i) := by
    rw [Nat.descFactorial_eq_prod_range]
    push_cast
    exact Finset.prod_congr rfl fun i hi => by
      rw [Nat.cast_sub (by have := Finset.mem_range.1 hi; omega)]
  have hfactR : (Nat.factorial r : ℝ) = ∏ i ∈ range r, ((r : ℝ) - i) := by
    rw [← hrev]
    push_cast
    exact Finset.prod_congr rfl fun i hi => by
      rw [Nat.cast_sub (by have := Finset.mem_range.1 hi; omega)]
  -- `n.choose r = ∏_{i<r} (n-i)/(r-i)`
  have hchoose : (n.choose r : ℝ) = ∏ i ∈ range r, (((n : ℝ) - i) / ((r : ℝ) - i)) := by
    have hid : (n.descFactorial r : ℝ) = (Nat.factorial r : ℝ) * (n.choose r : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n r
    have : (n.choose r : ℝ) = (n.descFactorial r : ℝ) / (Nat.factorial r : ℝ) := by
      rw [hid]; field_simp
    rw [this, hdescR, hfactR, ← Finset.prod_div_distrib]
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hnrR : (r : ℝ) ≤ n := by exact_mod_cast hrn
  rw [hchoose, show ((n : ℝ) / r) ^ r = ∏ _i ∈ range r, ((n : ℝ) / r) by
    rw [Finset.prod_const, Finset.card_range]]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
  have hiR : (i : ℝ) < r := by exact_mod_cast Finset.mem_range.1 hi
  rw [div_le_div_iff₀ hrR (by linarith)]
  nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) (sub_nonneg.2 hnrR)]

open Real SimpleGraph in
/-- **A one-step Pascal's-rule inequality**: `n.choose r ≤ (n+1).choose(r+1)`,
via `Nat.choose_succ_succ` and `Nat.le_add_right`. -/
theorem choose_le_choose_succ_succ (n r : ℕ) : n.choose r ≤ (n + 1).choose (r + 1) :=
  Nat.le.intro (Nat.choose_succ_succ n r).symm

open Real SimpleGraph in
/-- **`choose` is monotone in its second argument, up to the half-way
point**: `(n).choose 1 ≤ n.choose r` whenever `1 ≤ r ≤ n/2`. Built by
chaining `Nat.choose_le_succ_of_lt_half_left` one step at a time, matching
the private helper `Nat.choose_le_middle_of_le_half_left`'s own technique
(not directly reusable, since it is `private`). -/
theorem choose_one_le_choose_of_le_half {n : ℕ} {r : ℕ} (hr1 : 1 ≤ r) (hrhalf : r ≤ n / 2) :
    n.choose 1 ≤ n.choose r := by
  induction r, hr1 using Nat.le_induction with
  | base => exact le_refl _
  | succ r hr ih =>
    have hrlt : r < n / 2 := by omega
    exact le_trans (ih (by omega)) (Nat.choose_le_succ_of_lt_half_left hrlt)

open SimpleGraph in
/-- **`choose_ratio_telescope`**: `(k+l-t choose l)/(k+l choose l) =
∏i<t, (k-i)/(k+l-i)`, for `t≤k`, `0<l`. Lean counterpart of the
telescoping-product identity opening Isabelle's `D2`'s proof
(`Far_From_Diagonal.thy` lines 368–376). -/
theorem choose_ratio_telescope (k l : ℕ) (hl : 0 < l) :
    ∀ t : ℕ, t ≤ k →
      ((k + l - t).choose l : ℝ) / ((k + l).choose l : ℝ) =
        ∏ i ∈ Finset.range t, ((k : ℝ) - i) / ((k : ℝ) + l - i) := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Finset.range_zero, Finset.prod_empty]
    exact div_self (by exact_mod_cast (Nat.choose_pos (by omega : l ≤ k + l)).ne')
  | succ t ih =>
    intro hSt
    have ht : t ≤ k := by omega
    rw [Finset.prod_range_succ, ← ih ht]
    -- the nat-level "absorption" recurrence, via `Nat.choose_mul_succ_eq`
    have hkey : (k + l - (t + 1)).choose l * (k + l - t) = (k + l - t).choose l * (k - t) := by
      have h := Nat.choose_mul_succ_eq (k + l - (t + 1)) l
      rwa [show k + l - (t + 1) + 1 = k + l - t by omega, show k + l - t - l = k - t by omega] at h
    have hkeyR : ((k + l - (t + 1)).choose l : ℝ) * ((k : ℝ) + l - t) =
        ((k + l - t).choose l : ℝ) * ((k : ℝ) - t) := by
      have hR : ((k + l - (t + 1)).choose l : ℝ) * ((k + l - t : ℕ) : ℝ) =
          ((k + l - t).choose l : ℝ) * ((k - t : ℕ) : ℝ) := by exact_mod_cast hkey
      rwa [Nat.cast_sub (by omega : t ≤ k + l), Nat.cast_sub ht, Nat.cast_add] at hR
    have hklR : (0 : ℝ) < ((k + l).choose l : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : l ≤ k + l)
    have htR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht
    have hkltposR : (0 : ℝ) < (k : ℝ) + l - t := by linarith
    rw [div_mul_div_comm, div_eq_div_iff hklR.ne' (mul_ne_zero hklR.ne' hkltposR.ne')]
    linear_combination ((k + l).choose l : ℝ) * hkeyR

open SimpleGraph in
/-- **The number of `k`-element subsets containing `x` but not `y`**, for
`x ≠ y`, is `(n-2).choose(k-1)`. The combinatorial core of the crossing-
count identity below. -/
theorem card_powersetCard_mem_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    {x y : V} (hxy : x ≠ y) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    ((Finset.univ.powersetCard k).filter (fun U : Finset V => x ∈ U ∧ y ∉ U)).card =
      (Fintype.card V - 2).choose (k - 1) := by
  classical
  have hA : ((Finset.univ.powersetCard k).filter (fun U : Finset V => x ∈ U)).card =
      (Fintype.card V - 1).choose (k - 1) := by
    simpa using Finset.card_filter_powersetCard_subset ({x} : Finset V) Finset.univ k
      (Finset.subset_univ _) (by simpa using (by omega : 1 ≤ k))
  have hB : ((Finset.univ.powersetCard k).filter
      (fun U : Finset V => x ∈ U ∧ y ∈ U)).card = (Fintype.card V - 2).choose (k - 2) := by
    simpa [Finset.card_pair hxy, Finset.insert_subset_iff] using
      Finset.card_filter_powersetCard_subset ({x, y} : Finset V) Finset.univ k
        (Finset.subset_univ _) (by rwa [Finset.card_pair hxy])
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ.powersetCard k).filter
    (fun U : Finset V => x ∈ U)) (fun U => y ∈ U)
  simp only [Finset.filter_filter] at h
  have hp := Nat.choose_succ_succ' (Fintype.card V - 2) (k - 2)
  rw [show Fintype.card V - 2 + 1 = Fintype.card V - 1 by omega,
    show k - 2 + 1 = k - 1 by omega] at hp
  omega

open SimpleGraph in
/-- **The pure binomial identity** underlying the crossing-count/average
match: `n.choose k · (k·(n-k)) = 2·(n-2).choose(k-1) · n.choose 2`. Derived
from two applications of `Nat.succ_mul_choose_eq`/`Nat.choose_mul_succ_eq`
rather than re-proving from scratch. -/
theorem choose_mul_eq_two_mul_choose_two_mul (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    n.choose k * (k * (n - k)) = 2 * (n - 2).choose (k - 1) * n.choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq (m + 1) j
  have h2 := Nat.choose_mul_succ_eq m j
  have h3 := Nat.add_one_mul_choose_eq (m + 1) 1
  rw [Nat.choose_one_right] at h3
  rw [show m + 2 - (j + 1) = m + 1 - j by omega, Nat.add_sub_cancel]
  simp only [add_assoc, Nat.reduceAdd, Nat.add_sub_cancel] at h1 h2 h3 ⊢
  linear_combination (m + 1 - j) * h1.symm + (m + 2) * h2.symm + m.choose j * h3

end CGMS
