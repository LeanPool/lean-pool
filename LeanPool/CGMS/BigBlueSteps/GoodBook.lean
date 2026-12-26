/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.BigBlueSteps.BlueBook
import LeanPool.CGMS.ForMathlib.Analysis

/-!
# Existence of a good blue book: Lemma 4.1

This file proves Lemma 4.1 (`Blue_4_1`) of the paper: if a vertex set `X` has many bluish
vertices (`manyBluish`) and `l` is sufficiently large, then `X` contains a good blue book `(S, T)`
with `|S| ≥ l^(1/4)`. The "sufficiently large" hypothesis is the predicate `BigBlue41`, a
conjunction of six asymptotic inequalities in `l` and `μ`; we prove the remaining five conjuncts
(the first two are in `CGMS.BigBlueSteps.BlueBook`) and show that they hold eventually,
uniformly for `μ` in a compact interval (`eventually_bigBlue41`).

The proof of `Blue_4_1` then proceeds as in the paper. One extracts a seed blue clique `U` of size
`m` (see `CGMS.BigBlueSteps.BlueBook`), bounds the density `σ` of blue edges between `U` and
`X ∖ U` from below, applies the exponential estimate `fact_D1_73` and Jensen's inequality for the
convex function `mbinomial` to obtain inequality `(11)` in arXiv v1 (`(13)` in v2), and finds, by an
averaging argument, a `b`-subset `A` of `U` whose common blue neighbourhood in `X ∖ U` is large
enough for `(A, Int_NB A)` to be a good blue book.

This file translates part of the Isabelle theory `Big_Blue_Steps.thy` (lines 312–692) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.BigBlue41`: the "bigness" predicate on `(μ, l)` needed by `Blue_4_1`.
* `CGMS.eventually_bigBlue41`: `BigBlue41 μ l` holds eventually, uniformly for `μ ∈ [μ0, μ1]`.
* `CGMS.Book.blue41_ble`: the inequality `b ≤ σ m / 2`.
* `CGMS.Book.blue41_phi_ge`: the Jensen bound for the sum `Φ`.
* `CGMS.Book.blue41_eq11`: inequality `(11)` in arXiv v1 (`(13)` in v2).
* `CGMS.Book.blue41_exists_intNB_ge`: the averaging step.
* `CGMS.Book.exists_goodBlueBook_card_ge`: **Lemma 4.1**, the existence of a good blue book.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [CGMS, arXiv v1](https://arxiv.org/pdf/2303.09521v1) for the equation numbers in this file.
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/
public section

/-!
### Towards `Big_Blue_4_1`'s exponential conjunct

Lean counterpart of a building block for Isabelle's `Big_Blue_4_1`'s
`exp`-based conjunct (`Big_Blue_Steps.thy` lines 338–352): the real-analysis
fact underlying `∀^∞l. 4 ≤ 5·exp(-(b_of l)²/((μ0-2/l)·m_of l))` is that
`(b_of l)²/m_of l → 0` as `l → ∞`, since `b_of l = ⌈l^(1/4)⌉₊ = O(l^(1/4))`
and `m_of l = ⌈l^(2/3)⌉₊ ≥ l^(2/3)`, so `(b_of l)²/m_of l = O(l^(1/2-2/3)) =
O(l^(-1/6)) → 0`. Isabelle gets this from `real_asymp`; here it's built
directly from `Real.tendsto_rpow_neg_atTop` plus explicit `Nat.ceil`
bounds.
-/

section BigBlue41Exp

namespace CGMS

private lemma bOf_le_two_mul_rpow {l : ℕ} (hl : 1 ≤ l) :
    (bOf l : ℝ) ≤ 2 * (l : ℝ) ^ ((1 : ℝ) / 4) := by
  have h1 : (1 : ℝ) ≤ (l : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hl) (by norm_num)
  have h2 : (bOf l : ℝ) < (l : ℝ) ^ ((1 : ℝ) / 4) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg l) _)
  linarith

/-- **`(b_of l)²/m_of l → 0` as `l → ∞`.** The core real-analysis fact
underlying Isabelle's `real_asymp`-proved bound inside `Big_Blue_4_1`
(`Big_Blue_Steps.thy` line 341). -/
private theorem tendsto_bOf_sq_div_mOf :
    Filter.Tendsto (fun l : ℕ => (bOf l : ℝ) ^ 2 / (mOf l : ℝ)) Filter.atTop (nhds 0) := by
  have hbound : ∀ᶠ l : ℕ in Filter.atTop,
      (bOf l : ℝ) ^ 2 / (mOf l : ℝ) ≤ 4 * (l : ℝ) ^ (-(1 : ℝ) / 6) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    have hlnn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hm_pos : (0 : ℝ) < (l : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hl) _
    calc (bOf l : ℝ) ^ 2 / (mOf l : ℝ)
        ≤ (2 * (l : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / (l : ℝ) ^ ((2 : ℝ) / 3) :=
          div_le_div₀ (by positivity)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (bOf_le_two_mul_rpow hl) 2) hm_pos (Nat.le_ceil _)
      _ = 4 * (l : ℝ) ^ (-(1 : ℝ) / 6) := by
          rw [mul_pow, mul_div_assoc, ← Real.rpow_natCast ((l : ℝ) ^ ((1 : ℝ) / 4)) 2,
            ← Real.rpow_mul hlnn, ← Real.rpow_sub (by exact_mod_cast hl)]
          norm_num
  have hzero : Filter.Tendsto (fun l : ℕ => 4 * (l : ℝ) ^ (-(1 : ℝ) / 6)) Filter.atTop
      (nhds 0) := by
    have h0 : Filter.Tendsto (fun l : ℕ => (l : ℝ) ^ (-(1 : ℝ) / 6)) Filter.atTop (nhds 0) := by
      have := tendsto_rpow_neg_atTop (y := (1 : ℝ) / 6) (by norm_num)
      have hcomp := this.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simp only [Function.comp_def, ← neg_div] at hcomp
      exact hcomp
    simpa using h0.const_mul (4 : ℝ)
  have hnonneg : ∀ᶠ l : ℕ in Filter.atTop, (0 : ℝ) ≤ (bOf l : ℝ) ^ 2 / (mOf l : ℝ) := by
    filter_upwards with l
    positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero hnonneg hbound

/-- **Eventually, `4 ≤ 5·exp(-(b_of l)²/((μ0-2/l)·m_of l))`.** Lean
counterpart of the `real_asymp`-proved fact at the heart of Isabelle's
`Big_Blue_4_1` `exp`-based conjunct (`Big_Blue_Steps.thy` lines 340–341),
built from `tendsto_bOf_sq_div_mOf` by folding in the `μ0-2/l → μ0` limit
and the continuity of `exp` at `0`. -/
private theorem eventually_exp_bound_at_mu0 {μ0 : ℝ} (hμ0 : 0 < μ0) :
    ∀ᶠ l : ℕ in Filter.atTop,
      4 ≤ 5 * Real.exp (-((bOf l : ℝ) ^ 2 / ((μ0 - 2 / l) * mOf l))) := by
  have hmu_tendsto : Filter.Tendsto (fun l : ℕ => μ0 - 2 / (l : ℝ)) Filter.atTop (nhds μ0) := by
    have h2 : Filter.Tendsto (fun l : ℕ => (2 : ℝ) / l) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    simpa using (tendsto_const_nhds (x := μ0)).sub h2
  have hfrac_tendsto :
      Filter.Tendsto (fun l : ℕ => (bOf l : ℝ) ^ 2 / ((μ0 - 2 / l) * mOf l)) Filter.atTop
        (nhds 0) := by
    have heq : ∀ l : ℕ, (bOf l : ℝ) ^ 2 / ((μ0 - 2 / l) * mOf l) =
        ((bOf l : ℝ) ^ 2 / mOf l) / (μ0 - 2 / l) := by
      intro l; rw [div_div, mul_comm]
    simp_rw [heq]
    have hdiv := tendsto_bOf_sq_div_mOf.div hmu_tendsto hμ0.ne'
    rw [zero_div] at hdiv
    exact hdiv
  have hexp_tendsto :
      Filter.Tendsto (fun l : ℕ => Real.exp (-((bOf l : ℝ) ^ 2 / ((μ0 - 2 / l) * mOf l))))
        Filter.atTop (nhds 1) := by
    have hneg := hfrac_tendsto.neg
    rw [neg_zero] at hneg
    have := (Real.continuous_exp.tendsto 0).comp hneg
    simp only [Function.comp_def, Real.exp_zero] at this
    exact this
  have hmul_tendsto :
      Filter.Tendsto (fun l : ℕ => 5 * Real.exp (-((bOf l : ℝ) ^ 2 / ((μ0 - 2 / l) * mOf l))))
        Filter.atTop (nhds 5) := by
    simpa using hexp_tendsto.const_mul (5 : ℝ)
  filter_upwards [hmul_tendsto.eventually_const_lt (by norm_num : (4 : ℝ) < 5)] with l hl
  linarith

/-- **Eventually, `4 ≤ 5·exp(-(b_of l)²/((μ-2/l)·m_of l))` for every `μ` in
`[μ0,μ1]`.** Lean counterpart of the fourth conjunct of Isabelle's
`Big_Blue_4_1` (`Big_Blue_Steps.thy` lines 338–352), transferring
`eventually_exp_bound_at_mu0` across the interval via `eventually_all_geI0`
with `L = nat⌈3/μ0⌉` — Isabelle's own choice, chosen exactly so that `l ≥ L`
already forces `2/l < μ0`. -/
private theorem eventually_exp_bound (μ0 μ1 : ℝ) (hμ0 : 0 < μ0) :
    ∀ᶠ l : ℕ in Filter.atTop, ∀ μ, μ0 ≤ μ ∧ μ ≤ μ1 →
      4 ≤ 5 * Real.exp (-((bOf l : ℝ) ^ 2 / ((μ - 2 / l) * mOf l))) := by
  apply eventually_all_geI0 (a := μ0) (b := μ1) (L := ⌈3 / μ0⌉₊)
  · exact eventually_exp_bound_at_mu0 hμ0
  · intro l x hP hμ0x _ hLl
    have hLl' : (⌈3 / μ0⌉₊ : ℝ) ≤ (l : ℝ) := by exact_mod_cast hLl
    have h3 : (3 : ℝ) / μ0 ≤ (⌈3 / μ0⌉₊ : ℝ) := Nat.le_ceil _
    have hl3 : (3 : ℝ) / μ0 ≤ (l : ℝ) := h3.trans hLl'
    have hlmu : (3 : ℝ) ≤ (l : ℝ) * μ0 := by
      rw [div_le_iff₀ hμ0] at hl3
      linarith
    have hlpos : (0 : ℝ) < (l : ℝ) := by nlinarith [hlmu, hμ0]
    have h2l : (2 : ℝ) / l < μ0 := by
      rw [div_lt_iff₀ hlpos]
      nlinarith [hlmu]
    have hden0 : (0 : ℝ) < μ0 - 2 / l := by linarith
    have hdenx : μ0 - 2 / l ≤ x - 2 / l := by linarith
    have hmpos' : (0 : ℝ) < (l : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hlpos _
    have hmge : (l : ℝ) ^ ((2 : ℝ) / 3) ≤ (mOf l : ℝ) := Nat.le_ceil _
    have hmpos : (0 : ℝ) < (mOf l : ℝ) := lt_of_lt_of_le hmpos' hmge
    have hfrac_le : (bOf l : ℝ) ^ 2 / ((x - 2 / l) * mOf l) ≤
        (bOf l : ℝ) ^ 2 / ((μ0 - 2 / l) * mOf l) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hden0 hmpos)
        (mul_le_mul_of_nonneg_right hdenx hmpos.le)
    have hexp_le : Real.exp (-((bOf l : ℝ) ^ 2 / ((μ0 - 2 / l) * mOf l))) ≤
        Real.exp (-((bOf l : ℝ) ^ 2 / ((x - 2 / l) * mOf l))) :=
      Real.exp_le_exp.2 (by linarith)
    linarith [hP, hexp_le]

end CGMS

end BigBlue41Exp

/-!
### `Big_Blue_4_1`'s fifth and final conjunct

Lean counterpart of the fifth and last conjunct of Isabelle's
`Big_Blue_4_1` (`Big_Blue_Steps.thy` lines 355–369):
`∀^∞ l. ∀μ ∈ [μ0,μ1]. 2/l ≤ (μ-2/l)·((5/4)^(1/b_of l) - 1)`.
-/

section BigBlue41Final

namespace CGMS

open Filter


/-- **`(2/l)·b_of l → 0` as `l → ∞`.** -/
private theorem tendsto_two_div_l_mul_bOf :
    Tendsto (fun l : ℕ => (2 : ℝ) / l * (bOf l : ℝ)) atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => (0 : ℝ))
    (h := fun l : ℕ => 4 * (l : ℝ) ^ (-((3 : ℝ) / 4)))
  · exact tendsto_const_nhds
  · have h1 : Tendsto (fun x : ℝ => x ^ (-((3 : ℝ) / 4))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (y := (3 : ℝ) / 4) (by norm_num)
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    have h3 := h2.const_mul (4 : ℝ)
    simpa using h3
  · filter_upwards with l
    positivity
  · filter_upwards [eventually_ge_atTop 1] with l hl
    have hlposR : (0 : ℝ) < l := by exact_mod_cast hl
    calc (2 : ℝ) / l * (bOf l : ℝ) ≤ 2 / l * (2 * (l : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (bOf_le_two_mul_rpow hl) (by positivity)
      _ = 4 * (l : ℝ) ^ (-((3 : ℝ) / 4)) := by
          rw [show -((3 : ℝ) / 4) = (1 : ℝ) / 4 - 1 by norm_num, Real.rpow_sub hlposR,
            Real.rpow_one]
          ring

/-- **Base case of the fifth conjunct, at `μ = μ0`.** -/
private theorem eventually_final_conjunct_at_mu0 {μ0 : ℝ} (hμ0 : 0 < μ0) :
    ∀ᶠ l : ℕ in atTop, 2 / (l : ℝ) ≤ (μ0 - 2 / l) * ((5 / 4 : ℝ) ^ (1 / (bOf l : ℝ)) - 1) := by
  have hlog_pos : (0 : ℝ) < Real.log (5 / 4) := Real.log_pos (by norm_num)
  have htend : Tendsto (fun l : ℕ => (μ0 - 2 / (l : ℝ)) * Real.log (5 / 4) -
      2 / (l : ℝ) * (bOf l : ℝ)) atTop (nhds (μ0 * Real.log (5 / 4))) := by
    have h1 : Tendsto (fun l : ℕ => (2 : ℝ) / (l : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    have h2 : Tendsto (fun l : ℕ => μ0 - 2 / (l : ℝ)) atTop (nhds μ0) := by
      simpa using tendsto_const_nhds.sub h1
    have h3 := h2.mul (tendsto_const_nhds (x := Real.log (5 / 4)))
    have h4 := h3.sub tendsto_two_div_l_mul_bOf
    simpa using h4
  have hgap : ∀ᶠ l : ℕ in atTop,
      2 / (l : ℝ) * (bOf l : ℝ) < (μ0 - 2 / l) * Real.log (5 / 4) := by
    have hpos : (0 : ℝ) < μ0 * Real.log (5 / 4) := mul_pos hμ0 hlog_pos
    filter_upwards [htend.eventually_const_lt hpos] with l hl
    linarith
  filter_upwards [hgap, eventually_gt_atTop 0] with l hgapl hl0
  have hlposR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl0
  have hbpos0 : (0 : ℕ) < bOf l := Nat.ceil_pos.mpr (by positivity)
  have hbposR : (0 : ℝ) < (bOf l : ℝ) := by exact_mod_cast hbpos0
  have hdiv : 2 / (l : ℝ) < (μ0 - 2 / l) * Real.log (5 / 4) / (bOf l : ℝ) := by
    rw [lt_div_iff₀ hbposR]
    linarith [hgapl]
  have hlogbnd : Real.log (5 / 4) / (bOf l : ℝ) ≤ (5 / 4 : ℝ) ^ (1 / (bOf l : ℝ)) - 1 := by
    have h := rpow_sub_one_ge_mul_log (1 / (bOf l : ℝ))
    rwa [show Real.log (5 / 4) / (bOf l : ℝ) = 1 / (bOf l : ℝ) * Real.log (5 / 4) from by
      ring]
  have hden_nonneg : (0 : ℝ) ≤ μ0 - 2 / l := by
    have hbnn : (0 : ℝ) ≤ (bOf l : ℝ) := hbposR.le
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) / l) hbnn]
  have hstep2 : (μ0 - 2 / l) * Real.log (5 / 4) / (bOf l : ℝ) ≤
      (μ0 - 2 / l) * ((5 / 4 : ℝ) ^ (1 / (bOf l : ℝ)) - 1) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlogbnd hden_nonneg
  linarith [hdiv, hstep2]

/-- **The fifth (final) conjunct of `Big_Blue_4_1`**, for every `μ ∈
[μ0,μ1]`. -/
private theorem eventually_final_conjunct {μ0 μ1 : ℝ} (hμ0 : 0 < μ0) :
    ∀ᶠ l : ℕ in atTop, ∀ μ, μ0 ≤ μ ∧ μ ≤ μ1 →
      2 / (l : ℝ) ≤ (μ - 2 / l) * ((5 / 4 : ℝ) ^ (1 / (bOf l : ℝ)) - 1) := by
  apply eventually_all_geI0
    (P := fun μ l => 2 / (l : ℝ) ≤ (μ - 2 / l) * ((5 / 4 : ℝ) ^ (1 / (bOf l : ℝ)) - 1))
    (a := μ0) (b := μ1) (L := 0)
  · exact eventually_final_conjunct_at_mu0 hμ0
  · rintro l μ hP0 hμ0le _ -
    have h0le : (0 : ℝ) ≤ 1 / (bOf l : ℝ) := by positivity
    have h1le : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ (1 / (bOf l : ℝ)) := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5 / 4) h0le
      simpa using this
    have hnonneg : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ (1 / (bOf l : ℝ)) - 1 := by linarith
    have hle : μ0 - 2 / (l : ℝ) ≤ μ - 2 / l := by linarith
    calc 2 / (l : ℝ) ≤ (μ0 - 2 / l) * ((5 / 4 : ℝ) ^ (1 / (bOf l : ℝ)) - 1) := hP0
      _ ≤ (μ - 2 / l) * ((5 / 4 : ℝ) ^ (1 / (bOf l : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_right hle hnonneg

end CGMS

end BigBlue41Final

/-!
### `Big_Blue_4_1`: the assembled six-conjunct "bigness" predicate

Lean counterpart of Isabelle's `Big_Blue_4_1` definition and lemma
(`Big_Blue_Steps.thy` lines 312–369): the full six-way conjunction
-/

section BigBlue41Assembly

namespace CGMS

open Filter

/-- **`Big_Blue_4_1 μ l`**: the six-conjunct "bigness" predicate Isabelle's
`Blue_4_1` theorem is built on (`Big_Blue_Steps.thy` lines 315–318). -/
@[expose] def BigBlue41 (μ : ℝ) (l : ℕ) : Prop :=
  12 ≤ mOf l ∧
    (6 / μ) ^ ((12 : ℝ) / 5) ≤ (l : ℝ) ∧
      15 ≤ l ∧
        1 ≤ 5 / 4 * Real.exp (-((bOf l : ℝ) ^ 2 / ((μ - 2 / l) * mOf l))) ∧
          2 / (l : ℝ) < μ ∧
            2 / (l : ℝ) ≤ (μ - 2 / l) * ((5 / 4 : ℝ) ^ (1 / (bOf l : ℝ)) - 1)

/-- **`Big_Blue_4_1`**: all six conjuncts, uniformly for `μ ∈ [μ0,μ1]`. Lean
counterpart of Isabelle's `Big_Blue_4_1` lemma (`Big_Blue_Steps.thy` lines
319–369). -/
theorem eventually_bigBlue41 {μ0 μ1 : ℝ} (hμ0 : 0 < μ0) :
    ∀ᶠ l : ℕ in atTop, ∀ μ, μ0 ≤ μ ∧ μ ≤ μ1 → BigBlue41 μ l := by
  filter_upwards [eventually_twelve_le_mOf, eventually_six_div_mu_rpow_le μ0 μ1 hμ0,
    eventually_ge_atTop 15, eventually_exp_bound μ0 μ1 hμ0,
    eventually_two_div_l_lt_mu μ0 μ1 hμ0, eventually_final_conjunct (μ0 := μ0) (μ1 := μ1) hμ0]
    with l hl1 hl2 hl3 hl4 hl5 hl6 μ hμ
  refine ⟨hl1, hl2 μ hμ, hl3, ?_, hl5 μ hμ, hl6 μ hμ⟩
  linarith [hl4 μ hμ]

end CGMS

end BigBlue41Assembly

/-!
### `Blue_4_1`, part 4: `ble`

Lean counterpart of the next stretch of Isabelle's `Blue_4_1` proof
(`Big_Blue_Steps.thy` lines 491–521): `ble : b ≤ σ·m/2`.
-/

section Blue41Ble

namespace CGMS

namespace Book

variable (B : Book)

/-- **`ble`**: `b ≤ σ·m/2`. Lean counterpart of Isabelle's `ble`
(`Big_Blue_Steps.thy` lines 491–521). -/
theorem blue41_ble {σ : ℝ} (hbig : BigBlue41 B.μ B.l)
    (heq10 : B.μ - 2 / (B.k : ℝ) ≤ σ) :
    (bOf B.l : ℝ) ≤ σ * (mOf B.l : ℝ) / 2 := by
  obtain ⟨hm12, hconj2, hl15, -, -, -⟩ := hbig
  have hlpos0 : 0 < B.l := by omega
  have hlpos : (0 : ℝ) < B.l := by exact_mod_cast hlpos0
  have hmpos : (0 : ℝ) < mOf B.l := by exact_mod_cast (by omega : 0 < mOf B.l)
  have hμ0 : 0 < B.μ := B.mu_pos
  have hl1 : (1 : ℝ) ≤ B.l := by exact_mod_cast hlpos0
  -- `6/μ ≤ l^(5/12)`, i.e. `6 / l^(5/12) ≤ μ`
  have hA : (6 : ℝ) / B.μ ≤ (B.l : ℝ) ^ ((5 : ℝ) / 12) := by
    have hbase : (0 : ℝ) ≤ 6 / B.μ := by positivity
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hconj2
      (by norm_num : (0 : ℝ) ≤ (5 : ℝ) / 12)
    rwa [← Real.rpow_mul hbase, show (12 : ℝ) / 5 * ((5 : ℝ) / 12) = 1 by norm_num,
      Real.rpow_one] at h2
  have hCpos : (0 : ℝ) < (B.l : ℝ) ^ ((5 : ℝ) / 12) := Real.rpow_pos_of_pos hlpos _
  have hG : (6 : ℝ) / (B.l : ℝ) ^ ((5 : ℝ) / 12) ≤ B.μ := by
    rw [div_le_iff₀ hCpos]
    rw [div_le_iff₀ hμ0] at hA
    linarith
  -- with `A = l^(1/4)`, `C = l^(5/12)`, `Bv = l^(2/3) = A * C`
  have hA1 : (1 : ℝ) ≤ (B.l : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hl1 (by norm_num)
  have hBpos : (0 : ℝ) < (B.l : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hlpos _
  have hBleL : (B.l : ℝ) ^ ((2 : ℝ) / 3) ≤ B.l := by
    simpa using Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num : (2 : ℝ) / 3 ≤ 1)
  have hAC : (B.l : ℝ) ^ ((1 : ℝ) / 4) * (B.l : ℝ) ^ ((5 : ℝ) / 12) =
      (B.l : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hlpos]; norm_num
  have hCleB : (B.l : ℝ) ^ ((5 : ℝ) / 12) ≤ (B.l : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← hAC]; nlinarith
  have hb : (bOf B.l : ℝ) < (B.l : ℝ) ^ ((1 : ℝ) / 4) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg hlpos.le _)
  have h1 : 2 * (bOf B.l : ℝ) / mOf B.l ≤
      2 / (B.l : ℝ) ^ ((5 : ℝ) / 12) + 2 / (B.l : ℝ) ^ ((2 : ℝ) / 3) :=
    calc 2 * (bOf B.l : ℝ) / mOf B.l
        ≤ 2 * ((B.l : ℝ) ^ ((1 : ℝ) / 4) + 1) / (mOf B.l) :=
          (div_le_div_iff_of_pos_right hmpos).2 (by linarith)
      _ ≤ 2 * ((B.l : ℝ) ^ ((1 : ℝ) / 4) + 1) / (B.l : ℝ) ^ ((2 : ℝ) / 3) :=
          div_le_div_of_nonneg_left (by positivity) hBpos (Nat.le_ceil _)
      _ = _ := by rw [← hAC]; field_simp
  have h2 : 2 / (B.l : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 / (B.l : ℝ) ^ ((5 : ℝ) / 12) :=
    div_le_div_of_nonneg_left (by norm_num) hCpos hCleB
  have h3 : 2 / (B.l : ℝ) ≤ 2 / (B.l : ℝ) ^ ((2 : ℝ) / 3) :=
    div_le_div_of_nonneg_left (by norm_num) hBpos hBleL
  have h4 : (2 : ℝ) / B.k ≤ 2 / B.l :=
    div_le_div_of_nonneg_left (by norm_num) hlpos (by exact_mod_cast B.l_le_k)
  have h5 : (6 : ℝ) / (B.l : ℝ) ^ ((5 : ℝ) / 12) = 3 * (2 / (B.l : ℝ) ^ ((5 : ℝ) / 12)) := by ring
  have h6 := (div_le_iff₀ hmpos).1 (show 2 * (bOf B.l : ℝ) / mOf B.l ≤ σ by linarith)
  linarith

end Book

end CGMS

end Blue41Ble

/-!
### `Blue_4_1`, part 6: the `mult_mono` block

Lean counterpart of the remaining two of Isabelle's three `mult_mono`
facts (`Big_Blue_Steps.thy` lines 493–556) — the third, `card X ≤ 5/4·(card X - card U)`, is
`Book.blue41_card_le_of_five_m_lt_card` (`CGMS.BigBlueSteps.BlueBook`).
-/

section Blue41MultMono

namespace CGMS

namespace Book

variable (B : Book)

/-- **`μ - 2/l ≤ σ`.** The common first step both `mult_mono` facts need:
weakening `eq10`'s `μ - 2/k ≤ σ` using `l ≤ k`. -/
theorem blue41_mu_sub_le {σ : ℝ} (hbig : BigBlue41 B.μ B.l)
    (heq10 : B.μ - 2 / (B.k : ℝ) ≤ σ) :
    B.μ - 2 / (B.l : ℝ) ≤ σ := by
  obtain ⟨-, -, hl15, -, -, -⟩ := hbig
  have hlpos0 : 0 < B.l := by omega
  have hlpos : (0 : ℝ) < (B.l : ℝ) := by exact_mod_cast hlpos0
  have hkpos0 : 0 < B.k := lt_of_lt_of_le hlpos0 B.l_le_k
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast hkpos0
  have hlk : (2 : ℝ) / (B.k : ℝ) ≤ 2 / (B.l : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hlpos (by exact_mod_cast B.l_le_k)
  linarith [heq10, hlk]

/-- **`μ^b ≤ 5/4·σ^b`.** Lean counterpart of the first of Isabelle's
`mult_mono` facts (`Big_Blue_Steps.thy` lines 530–544). -/
theorem blue41_mu_pow_le {σ : ℝ} (hbig : BigBlue41 B.μ B.l)
    (heq10 : B.μ - 2 / (B.k : ℝ) ≤ σ) :
    B.μ ^ (bOf B.l) ≤ 5 / 4 * σ ^ (bOf B.l) := by
  obtain ⟨-, -, hl15, -, -, hconj6⟩ := hbig
  have hlpos0 : 0 < B.l := by omega
  have hlpos : (0 : ℝ) < (B.l : ℝ) := by exact_mod_cast hlpos0
  have hkpos0 : 0 < B.k := lt_of_lt_of_le hlpos0 B.l_le_k
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast hkpos0
  have hbpos0 : 0 < bOf B.l := Nat.ceil_pos.mpr (by positivity)
  have hlk : (2 : ℝ) / (B.k : ℝ) ≤ 2 / (B.l : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hlpos (by exact_mod_cast B.l_le_k)
  have hstep1 : B.μ - 2 / (B.l : ℝ) ≤ σ := by linarith [heq10, hlk]
  have h0le : (0 : ℝ) ≤ 1 / (bOf B.l : ℝ) := by positivity
  have h1le : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ (1 / (bOf B.l : ℝ)) := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 5 / 4) h0le
    simpa using this
  have hnonneg : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ (1 / (bOf B.l : ℝ)) - 1 := by linarith
  have hstep2 : (B.μ - 2 / (B.l : ℝ)) * ((5 / 4 : ℝ) ^ (1 / (bOf B.l : ℝ)) - 1) ≤
      σ * ((5 / 4 : ℝ) ^ (1 / (bOf B.l : ℝ)) - 1) :=
    mul_le_mul_of_nonneg_right hstep1 hnonneg
  have hchain : (2 : ℝ) / (B.k : ℝ) ≤ σ * ((5 / 4 : ℝ) ^ (1 / (bOf B.l : ℝ)) - 1) :=
    hlk.trans (hconj6.trans hstep2)
  have hexpand2 : σ * (5 / 4 : ℝ) ^ (1 / (bOf B.l : ℝ)) =
      σ * ((5 / 4 : ℝ) ^ (1 / (bOf B.l : ℝ)) - 1) + σ := by ring
  have hmuleq : B.μ ≤ σ * (5 / 4 : ℝ) ^ (1 / (bOf B.l : ℝ)) := by
    linarith [hchain, heq10, hexpand2]
  have hpow := pow_le_pow_left₀ B.mu_pos.le hmuleq (bOf B.l)
  have hexpand : (σ * (5 / 4 : ℝ) ^ (1 / (bOf B.l : ℝ))) ^ (bOf B.l) = σ ^ (bOf B.l) *
      (5 / 4 : ℝ) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast ((5 / 4 : ℝ) ^ (1 / (bOf B.l : ℝ))) (bOf B.l),
      ← Real.rpow_mul (by norm_num)]
    rw [show (1 / (bOf B.l : ℝ)) * (bOf B.l : ℝ) = 1 from by
      field_simp]
    exact Real.rpow_one _
  rw [hexpand] at hpow
  linarith [hpow]

/-- **`1 ≤ 5/4·exp(-b²/(σ·m))`.** Lean counterpart of the second of
Isabelle's `mult_mono` facts (`Big_Blue_Steps.thy` lines 545–552). -/
theorem blue41_exp_le {σ : ℝ} (hbig : BigBlue41 B.μ B.l)
    (heq10 : B.μ - 2 / (B.k : ℝ) ≤ σ) :
    1 ≤ 5 / 4 * Real.exp (-((bOf B.l : ℝ) ^ 2 / (σ * (mOf B.l : ℝ)))) := by
  have hl15 := hbig.2.2.1
  have hmpos : (0 : ℝ) < mOf B.l := by exact_mod_cast (by have := hbig.1; omega : 0 < mOf B.l)
  have hstep1 := B.blue41_mu_sub_le hbig heq10
  have hpos1 : (0 : ℝ) < B.μ - 2 / (B.l : ℝ) := by linarith [hbig.2.2.2.2.1]
  have hle : (bOf B.l : ℝ) ^ 2 / (σ * (mOf B.l : ℝ)) ≤
      (bOf B.l : ℝ) ^ 2 / ((B.μ - 2 / (B.l : ℝ)) * (mOf B.l : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hpos1 hmpos) (by gcongr)
  linarith [hbig.2.2.2.1, Real.exp_le_exp.2 (neg_le_neg hle)]

/-- **The assembled `mult_mono` conclusion**: `μ^b/2·card X ≤
σ^b·exp(-b²/(σm))·card(X∖U)`. Lean counterpart of Isabelle's `mult_mono`
block in full (`Big_Blue_Steps.thy` lines 530–571): the three
`mult_mono` facts (`blue41_mu_pow_le`, `blue41_exp_le`,
`blue41_card_le_of_five_m_lt_card`) combine to `μ^b·1·card X ≤
125/64·σ^b·exp(...)·(card X - card U) ≤ 2·σ^b·exp(...)·(card X - card
U)`, then `card X - card U = card (X∖U)`. -/
theorem blue41_mult_mono {σ : ℝ} {X U : Finset B.V} (hbig : BigBlue41 B.μ B.l)
    (heq10 : B.μ - 2 / (B.k : ℝ) ≤ σ) (hσ0 : 0 ≤ σ) (hUX : U ⊆ X)
    (hUcard : U.card = mOf B.l) (h5m : 5 * (mOf B.l : ℝ) < X.card) :
    B.μ ^ (bOf B.l) / 2 * (X.card : ℝ) ≤
      σ ^ (bOf B.l) * Real.exp (-((bOf B.l : ℝ) ^ 2 / (σ * (mOf B.l : ℝ)))) *
        ((X \ U).card : ℝ) := by
  have hf1 := B.blue41_mu_pow_le hbig heq10
  have hf2 := B.blue41_exp_le hbig heq10
  have hf3 := B.blue41_card_le_of_five_m_lt_card hUcard h5m
  set S := σ ^ (bOf B.l) with hSdef
  set E := Real.exp (-((bOf B.l : ℝ) ^ 2 / (σ * (mOf B.l : ℝ)))) with hEdef
  have hSnn : 0 ≤ S := pow_nonneg hσ0 _
  have hEnn : 0 ≤ E := (Real.exp_pos _).le
  have hUXcard : (U.card : ℝ) ≤ X.card := by exact_mod_cast Finset.card_le_card hUX
  have h123 := mul_le_mul (mul_le_mul hf1 hf2 zero_le_one (by linarith : (0 : ℝ) ≤ 5 / 4 * S)) hf3
    (Nat.cast_nonneg _) (by positivity)
  rw [Finset.card_sdiff_of_subset hUX, Nat.cast_sub (Finset.card_le_card hUX)]
  nlinarith [mul_nonneg (mul_nonneg hSnn hEnn) (sub_nonneg.2 hUXcard)]

end Book

end CGMS

end Blue41MultMono

/-!
### `Blue_4_1`, part 7: the `Φ`-sum convexity bound

Lean counterpart of the convexity (Jensen's inequality) step inside Isabelle's `Blue_4_1`
(`Big_Blue_Steps.thy` lines 578–589): `Φ := ∑ v∈X∖U, (card(Neighbours Blue v ∩ U) choose b)` (here,
since `Neighbours Blue v ∩ U` is represented as `U.filter (B.Blue.Adj v)` throughout
`CGMS.Neighbours`, `blue41Phi` sums `(U.filter (B.Blue.Adj v)).card.choose b` instead), and the
bound `mbinomial (σ·m) b · card(X∖U) ≤ Φ`.
-/

section Blue41Phi

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Φ`**: the sum, over `X∖U`, of `(card(Neighbours Blue v ∩ U)) choose
b`. Lean counterpart of Isabelle's `Φ` (`Big_Blue_Steps.thy`'s `Φ_def`,
inside `Blue_4_1`'s proof, around line 578), with `Neighbours Blue v ∩ U`
represented as `U.filter (B.Blue.Adj v)` per the convention of `CGMS.Neighbours`. -/
noncomputable def blue41Phi (X U : Finset B.V) : ℕ :=
  ∑ v ∈ X \ U, (U.filter (B.Blue.Adj v)).card.choose (bOf B.l)

/-- **The `Φ`-sum convexity bound.** `mbinomial (σ·m) b · card(X∖U) ≤ Φ`,
where `σ := genDensity Blue U (X∖U)` and `m := mOf B.l`. Lean counterpart
of the convexity (`convex_on_sum`/Jensen) step inside Isabelle's
`Blue_4_1` (`Big_Blue_Steps.thy` lines 578–589). -/
theorem blue41_phi_ge {X U : Finset B.V} (hUcard : U.card = mOf B.l)
    (hm12 : 12 ≤ mOf B.l) (hXUne : (X \ U).Nonempty) :
    mbinomial (genDensity B.Blue U (X \ U) * (mOf B.l : ℝ)) (bOf B.l) * ((X \ U).card : ℝ) ≤
      (B.blue41Phi X U : ℝ) := by
  have hlposR : (0 : ℝ) < B.l := by exact_mod_cast (by have := mOf_le B.l; omega : 0 < B.l)
  have hbpos0 : 0 < bOf B.l := Nat.ceil_pos.mpr (by positivity)
  set Y := X \ U with hYdef
  set b := bOf B.l with hbdef
  set m := mOf B.l with hmdef
  have hYcardposR : (0 : ℝ) < Y.card := by exact_mod_cast Finset.card_pos.mpr hXUne
  set w : B.V → ℝ := fun _ => 1 / (Y.card : ℝ) with hwdef
  set p : B.V → ℝ := fun v => ((U.filter (B.Blue.Adj v)).card : ℝ) with hpdef
  have h0 : ∀ i ∈ Y, 0 ≤ w i := fun i _ => by simp only [hwdef]; positivity
  have h1 : ∑ i ∈ Y, w i = 1 := by
    simp only [hwdef, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hjensen := (convex_mbinomial hbpos0).map_sum_le h0 h1 fun i _ => Set.mem_univ (p i)
  have hargeq : ∑ i ∈ Y, w i • p i = genDensity B.Blue U Y * (m : ℝ) := by
    simp only [hwdef, hpdef, smul_eq_mul, one_div]
    rw [← Finset.mul_sum, ← Nat.cast_sum, ← edgeCard_eq_sum_neighbours]
    unfold genDensity
    rw [hUcard]
    field_simp
  have hrhseq : ∑ i ∈ Y, w i • mbinomial (p i) b = (B.blue41Phi X U : ℝ) / (Y.card : ℝ) := by
    simp only [hwdef, hpdef, smul_eq_mul, one_div, mbinomial_eq_choose]
    rw [← Finset.mul_sum, ← Nat.cast_sum]
    unfold blue41Phi
    rw [← hYdef, ← hbdef]
    ring
  rw [hargeq, hrhseq] at hjensen
  exact (le_div_iff₀ hYcardposR).mp hjensen

end Book

end CGMS

end Blue41Phi

/-!
### `Blue_4_1`, part 8: inequality `(11)` in arXiv v1

Lean counterpart of assembling Isabelle's `mult_mono` block
(`blue41_mult_mono`), `Fact_D1_73`'s lower bound
(`fact_D1_73_lower`), and the `Φ`-sum convexity bound
(`blue41_phi_ge`) into inequality `(11)` in arXiv v1:
`μ^b/2 · card X ≤ Φ / (m choose b)`
(`Big_Blue_Steps.thy` lines 553–577).
-/

section Blue41Eq11

namespace CGMS

namespace Book

variable (B : Book)

/-- **Inequality `(11)`**: `μ^b/2·card X ≤ Φ/(m choose b)`. Lean
counterpart of Isabelle's unnamed `11` fact inside `Blue_4_1`
(`Big_Blue_Steps.thy` lines 553–577), assembling `blue41_mult_mono`,
`fact_D1_73_lower`, and `blue41_phi_ge`. -/
theorem blue41_eq11 {X U : Finset B.V} (hbig : BigBlue41 B.μ B.l)
    (hmanyb : B.manyBluish X) (hUX : U ⊆ X) (hUcard : U.card = mOf B.l)
    (hm12 : 12 ≤ mOf B.l) (hmk : mOf B.l ≤ B.k) (hμ0 : 0 < B.μ) (hμ1 : B.μ < 1)
    (hedgeCard : (U.card : ℝ) * (B.μ * X.card - U.card) ≤ edgeCard B.Blue U (X \ U))
    (h5m : 5 * (mOf B.l : ℝ) < X.card) (hXUne : (X \ U).Nonempty) :
    B.μ ^ (bOf B.l) / 2 * (X.card : ℝ) ≤
      (B.blue41Phi X U : ℝ) / ((mOf B.l).choose (bOf B.l) : ℝ) := by
  have hl15 := hbig.2.2.1
  have hmpos : (0 : ℝ) < mOf B.l := by exact_mod_cast (by omega : 0 < mOf B.l)
  have hUcard_lt : U.card < X.card := by
    exact_mod_cast (show (U.card : ℝ) < X.card by rw [hUcard]; linarith)
  have heq10 : B.μ - 2 / (B.k : ℝ) ≤ genDensity B.Blue U (X \ U) :=
    B.blue41_eq10 hmanyb hUX hUcard hUcard_lt hm12 hmk hμ0 hμ1 hedgeCard
  have hble := B.blue41_ble hbig heq10
  have hphi := B.blue41_phi_ge hUcard hm12 hXUne
  have hμl := B.blue41_mu_sub_le hbig heq10
  set σ := genDensity B.Blue U (X \ U) with hσdef
  have hσ1 : σ ≤ 1 := genDensity_le_one B.Blue U (X \ U)
  have hσ0 : 0 < σ := lt_of_lt_of_le (by linarith [hbig.2.2.2.2.1]) hμl
  have hmult := B.blue41_mult_mono hbig heq10 hσ0.le hUX hUcard h5m
  have hbm : (bOf B.l : ℝ) < mOf B.l := by nlinarith
  have hchoosepos : (0 : ℝ) < ((mOf B.l).choose (bOf B.l) : ℝ) :=
    mod_cast Nat.choose_pos (by exact_mod_cast hbm.le)
  have hfactlower := fact_D1_73_lower hσ0 hσ1 hble hbm
  rw [neg_div, ← mbinomial_eq_descPochhammer_div (by linarith)] at hfactlower
  have hkey : σ ^ (bOf B.l) * Real.exp (-((bOf B.l : ℝ) ^ 2 / (σ * mOf B.l))) ≤
      mbinomial (σ * mOf B.l) (bOf B.l) / ((mOf B.l).choose (bOf B.l) : ℝ) := by
    rw [le_div_iff₀ hchoosepos]
    linarith
  calc B.μ ^ (bOf B.l) / 2 * (X.card : ℝ)
      ≤ _ := hmult
    _ ≤ _ := mul_le_mul_of_nonneg_right hkey (Nat.cast_nonneg _)
    _ ≤ _ := by rw [div_mul_eq_mul_div]; gcongr

end Book

end CGMS

end Blue41Eq11

/-!
### `Blue_4_1`, part 9: the double-counting identity `sum_card_NB`

Lean counterpart of the double-counting step inside Isabelle's `Blue_4_1`
(`Big_Blue_Steps.thy` lines 613–635): with `Ω := nsets U b` (the
`b`-element subsets of `U`) and `Int_NB A := ⋂_{v∈A} (Neighbours Blue v ∩
(X∖U))`, `∑_{A∈Ω} card(Int_NB A) = Φ`.
-/

section Blue41IntNB

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Int_NB A`**: the set of `v ∈ X∖U` Blue-adjacent to every member of
`A`. Lean counterpart of Isabelle's `Int_NB` (`Big_Blue_Steps.thy` line
~608, inside `Blue_4_1`'s proof), valid (i.e. matching the literal
`⋂_{x∈A} (Neighbours Blue x ∩ (X∖U))` reading) whenever `A ⊆ U`. -/
@[expose] def blue41IntNB (X U A : Finset B.V) : Finset B.V :=
  (X \ U).filter (fun v => A ⊆ U.filter (B.Blue.Adj v))

/-- **The double-counting identity.** `∑_{A ∈ nsets U b} card(Int_NB A) =
Φ`. Lean counterpart of Isabelle's `sum_card_NB`
(`Big_Blue_Steps.thy` lines 613–626), specialized at `Y := X∖U` and
proved here by swapping the order of summation rather than by
induction — see the section docstring. -/
theorem blue41_sum_card_intNB (X U : Finset B.V) :
    ∑ A ∈ Finset.powersetCard (bOf B.l) U, (B.blue41IntNB X U A).card = (B.blue41Phi X U : ℕ) := by
  unfold blue41IntNB blue41Phi
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.card_filter]
  have hWU : U.filter (B.Blue.Adj v) ⊆ U := Finset.filter_subset _ _
  have heqfilter : (Finset.powersetCard (bOf B.l) U).filter (fun A => A ⊆ U.filter (B.Blue.Adj v)) =
      Finset.powersetCard (bOf B.l) (U.filter (B.Blue.Adj v)) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hcard⟩, hsub⟩
      exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨hsub.trans hWU, hcard⟩, hsub⟩
  rw [heqfilter, Finset.card_powersetCard, Finset.card_filter]

end Book

end CGMS

end Blue41IntNB

/-!
### `Blue_4_1`, part 10: the averaging extraction

Lean counterpart of the final averaging-argument step inside Isabelle's `Blue_4_1`
(`Big_Blue_Steps.thy` lines 627–635): among the `b`-element subsets `A` of `U`, at least one has
`card(Int_NB A) ≥ Φ/(m choose b)`.
-/

section Blue41Existence

namespace CGMS

namespace Book

variable (B : Book)

/-- **The averaging extraction.** Some `A ∈ nsets U b` has `Φ/(m choose
b) ≤ card(Int_NB A)`. Lean counterpart of Isabelle's unnamed existence
fact inside `Blue_4_1` (`Big_Blue_Steps.thy` lines 627–630). -/
theorem blue41_exists_intNB_ge {X U : Finset B.V} (hUcard : U.card = mOf B.l)
    (hbm_nat : bOf B.l ≤ mOf B.l) :
    ∃ A ∈ Finset.powersetCard (bOf B.l) U,
      (B.blue41Phi X U : ℝ) / ((mOf B.l).choose (bOf B.l) : ℝ) ≤
        ((B.blue41IntNB X U A).card : ℝ) := by
  have hΩcard : (Finset.powersetCard (bOf B.l) U).card = (mOf B.l).choose (bOf B.l) := by
    rw [Finset.card_powersetCard, hUcard]
  have hchoosepos : 0 < (mOf B.l).choose (bOf B.l) := Nat.choose_pos hbm_nat
  have hΩne : (Finset.powersetCard (bOf B.l) U).Nonempty :=
    Finset.card_pos.mp (by rw [hΩcard]; exact hchoosepos)
  have hchoseposR : (0 : ℝ) < ((mOf B.l).choose (bOf B.l) : ℝ) := by exact_mod_cast hchoosepos
  have hsumR : ∑ A ∈ Finset.powersetCard (bOf B.l) U, ((B.blue41IntNB X U A).card : ℝ) =
      (B.blue41Phi X U : ℝ) := by
    have := B.blue41_sum_card_intNB X U
    exact_mod_cast this
  have hconst : ∑ _A ∈ Finset.powersetCard (bOf B.l) U,
      ((B.blue41Phi X U : ℝ) / ((mOf B.l).choose (bOf B.l) : ℝ)) = (B.blue41Phi X U : ℝ) := by
    rw [Finset.sum_const, hΩcard, nsmul_eq_mul]
    field_simp
  have hle : ∑ _A ∈ Finset.powersetCard (bOf B.l) U,
      ((B.blue41Phi X U : ℝ) / ((mOf B.l).choose (bOf B.l) : ℝ)) ≤
      ∑ A ∈ Finset.powersetCard (bOf B.l) U, ((B.blue41IntNB X U A).card : ℝ) := by
    rw [hconst, hsumR]
  exact Finset.exists_le_of_sum_le hΩne hle

end Book

end CGMS

end Blue41Existence

/-!
### `Blue_4_1`, part 11: assembling the good blue book

Lean counterpart of the final assembly step inside Isabelle's `Blue_4_1`
(`Big_Blue_Steps.thy` lines 630–692): given a witness `A ∈ nsets U b`
with `Φ/(m choose b) ≤ card(Int_NB A)` (`blue41_exists_intNB_ge`) and
inequality `(11)` in arXiv v1 (`blue41_eq11`), `(A, Int_NB A)` is a good blue book
for `X`.
-/

section Blue41GoodBook

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **Assembling a good blue book from an averaging witness.** Given `A ⊆
U` of size `b` with `card(Int_NB A)` above the bound in inequality `(11)` of arXiv v1,
`(A, Int_NB A)` is a good blue book for `X`. Lean counterpart of the
final assembly inside Isabelle's `Blue_4_1` (`Big_Blue_Steps.thy` lines
630–670). -/
theorem blue41_goodBlueBook_of_intNB_ge {X U A : Finset B.V}
    (hUclique : B.Blue.IsClique (U : Set B.V)) (hUX : U ⊆ X)
    (hA : A ∈ Finset.powersetCard (bOf B.l) U)
    (hle : B.μ ^ (bOf B.l) / 2 * (X.card : ℝ) ≤ ((B.blue41IntNB X U A).card : ℝ)) :
    B.goodBlueBook X (A, B.blue41IntNB X U A) := by
  obtain ⟨hAU, hAcard⟩ := Finset.mem_powersetCard.mp hA
  have hAclique : B.Blue.IsClique (A : Set B.V) := hUclique.subset (by exact_mod_cast hAU)
  have hTsub : B.blue41IntNB X U A ⊆ X \ U := Finset.filter_subset _ _
  have hdisj : Disjoint A (B.blue41IntNB X U A) := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxT
    exact (Finset.mem_sdiff.mp (hTsub hxT)).2 (hAU hxA)
  have hcross : ∀ x ∈ A, ∀ y ∈ B.blue41IntNB X U A, x ≠ y → B.Blue.Adj x y := by
    intro x hx y hy _
    unfold blue41IntNB at hy
    obtain ⟨_, hysub⟩ := Finset.mem_filter.mp hy
    exact (Finset.mem_filter.mp (hysub hx)).2.symm
  have hAllEdges : AllEdgesBetween B.Blue (↑A : Set B.V)
      ((↑A : Set B.V) ∪ ↑(B.blue41IntNB X U A)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx
    rcases hy with hy | hy
    · exact hAclique hx (Finset.mem_coe.mp hy) hxy
    · exact hcross x hx y (Finset.mem_coe.mp hy) hxy
  refine ⟨⟨Finset.disjoint_coe.mpr hdisj, hAllEdges⟩, hAU.trans hUX,
    hTsub.trans Finset.sdiff_subset, ?_⟩
  rw [hAcard]
  linarith [hle]

end Book

end CGMS

end Blue41GoodBook

/-!
### `Blue_4_1`: the top-level theorem

Lean counterpart of Isabelle's `Blue_4_1` itself (`Big_Blue_Steps.thy`
lines 372–692): given `many_bluish X` and `Big_Blue_4_1 μ l`, there is a
good blue book `(S,T)` for `X` with `card S ≥ l^(1/4)`.
-/

section Blue41Main

namespace CGMS

namespace Book

variable (B : Book)

/-- **`b_of l ≤ m_of l`.** A `σ`/`X`/`U`-independent consequence of `l ≥
15` (`Big_Blue_4_1`'s third conjunct), needed to seed `blue41_exists_
intNB_ge`'s nonemptiness side condition ahead of `blue41_eq11`, which
otherwise only supplies the *strict* version internally. -/
theorem bOf_le_mOf_of_bigBlue41 (hbig : BigBlue41 B.μ B.l) : bOf B.l ≤ mOf B.l := by
  have hl15 := hbig.2.2.1
  have hlR : (1 : ℝ) ≤ (B.l : ℝ) := by exact_mod_cast (by omega : 1 ≤ B.l)
  have hrpow := Real.rpow_le_rpow_of_exponent_le hlR (by norm_num : (1 : ℝ) / 4 ≤ (2 : ℝ) / 3)
  exact Nat.ceil_le_ceil hrpow

/-- **`Blue_4_1`.** Given `many_bluish X` and `Big_Blue_4_1 μ l`, there is
a good blue book `(S,T)` for `X` with `card S ≥ l^(1/4)`. Lean
counterpart of Isabelle's `Blue_4_1` (`Big_Blue_Steps.thy` lines
372–692), assembling the earlier parts of the proof — see the section
docstring. -/
theorem exists_goodBlueBook_card_ge {X : Finset B.V} (hmanyb : B.manyBluish X) (hbig : BigBlue41
    B.μ B.l) :
    ∃ S T : Finset B.V, B.goodBlueBook X (S, T) ∧ (B.l : ℝ) ^ ((1 : ℝ) / 4) ≤
        (S.card : ℝ) := by
  have hm12 := hbig.1
  obtain ⟨U, hUW, hUclique, -, hUssX⟩ := B.exists_blueClique_of_manyBluish hmanyb hm12
  have hUcard : U.card = mOf B.l := hUclique.card_eq
  have hUX : U ⊆ X := hUssX.subset
  have hmk : mOf B.l ≤ B.k := (mOf_le B.l).trans B.l_le_k
  have hedgeCard := B.blue41_edgeCard_bound hUW hUclique hUX
  have h5m := B.blue41_five_m_lt_card hmanyb hm12 hmk
  have hXUne : (X \ U).Nonempty := by
    have hcardlt : U.card < X.card := Finset.card_lt_card hUssX
    have hpos : 0 < (X \ U).card := by
      rw [Finset.card_sdiff_of_subset hUX]; omega
    exact Finset.card_pos.mp hpos
  have heq11 :=
      B.blue41_eq11 hbig hmanyb hUX hUcard hm12 hmk B.mu_pos B.mu_lt_one hedgeCard h5m hXUne
  have hbm_nat := B.bOf_le_mOf_of_bigBlue41 hbig
  obtain ⟨A, hA, hge⟩ := B.blue41_exists_intNB_ge hUcard hbm_nat
  have hchain : B.μ ^ (bOf B.l) / 2 * (X.card : ℝ) ≤ ((B.blue41IntNB X U A).card : ℝ) :=
    heq11.trans hge
  have hgood := B.blue41_goodBlueBook_of_intNB_ge hUclique.isClique hUX hA hchain
  obtain ⟨-, hAcard⟩ := Finset.mem_powersetCard.mp hA
  refine ⟨A, B.blue41IntNB X U A, hgood, ?_⟩
  rw [hAcard]
  exact Nat.le_ceil _

end Book

end CGMS

end Blue41Main
