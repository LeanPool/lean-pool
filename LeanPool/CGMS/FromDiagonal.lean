/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.Zigzag.Lemma
import LeanPool.CGMS.BoundingY.Lemma
import LeanPool.CGMS.FarFromDiagonal.RedStepCount
import LeanPool.CGMS.Ramsey.Bounds
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Lemma

/-!
# Lemma 11.1: the bounds from the diagonal

Lemma 11.1 of the paper (`From_11_1` in Isabelle) bounds the Ramsey number `R(k,k)` along the
diagonal by comparing the number of vertices `n` of a `Book` (with `l = k`) with the Ramsey bound
`RN k (k-t)` and the counts `t := card(Step_class{red_step})`, `s := card(Step_class{dboost_step})`
of red and density-boost steps. This file proves the two ingredients `From_11_2` and `From_11_3`
(two upper bounds on `log₂ (n+1)`, the first by a case split on `s` against `k^(39/40)` using
`ZZ_8_6`, the second by Ramsey-clique extraction), together with the comparison functions `FF`
and `GG` and their basic algebraic properties.

This file translates part of the Isabelle theory `From_Diagonal.thy` (lines 10–427) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.logb_card_succ_le`: Lemma 11.2, an upper bound on `log₂ (n+1)` from the step counts.
* `CGMS.Book.logb_card_succ_le_logb_ramseyNumber`: Lemma 11.3, `log 2 nV' ≤ log 2 (RN k (k-t)) + s
  + t + 2 - ok_fun_61 k`.
* `CGMS.Book.from_11_2_fact59`: the main chain of the proof of `From_11_2` (fact `59`).
* `CGMS.okFun112`: the correction function `ok_fun_11_2`.
* `CGMS.bigF`, `CGMS.bigG`, `CGMS.bigFBound`: the comparison functions for the Ramsey bound.
* `CGMS.bigF_bigG_bound`: `min (bigF k x y) (bigG μ x y) + η ≤ bigF_bound k (μ/(1-μ)+η) + η`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `From_11_2`, part A: fact `59`

Lean counterpart of `From_Diagonal.thy` lines 84–136, inside the `Book`-context lemma `From_11_2`
(`l:=k`): the setup and main chain leading to fact `59`,
`nV' ≤ 2^(g712 k)·(1/μ)^k·(1/(1-μ))^t·(μ/bigbeta)^s`, where `t := card(Step_class{red_step})`,
`s := card(Step_class{dboost_step})`, `nV' := n+1`.
-/

section FromDiagonal112PartA

namespace CGMS

open SimpleGraph

/-- **`g112`**: `⌈k^(3/4)⌉·log₂ k`. Lean counterpart of Isabelle's
locally-defined `g` inside `From_11_2` (`From_Diagonal.thy` line 96). -/
@[expose] noncomputable def g112 (k : ℕ) : ℝ := (⌈(k : ℝ) ^ ((3 : ℝ) / 4)⌉₊ : ℝ) * Real.logb 2 k

/-- **`g712`**: `2 - ok_fun_71 μ k + g112 k`. Lean counterpart of
Isabelle's locally-defined `g712` (`From_Diagonal.thy` line 110). -/
noncomputable def g712 (μ : ℝ) (k : ℕ) : ℝ := 2 - okFun71 μ k + g112 k

namespace Book

variable (B : Book)

private theorem card_X0_add_card_Y0_le : B.X0.card + B.Y0.card ≤ B.n := by
  have h := Finset.card_le_univ (B.X0 ∪ B.Y0)
  rwa [Finset.card_union_of_disjoint B.disjoint_X0Y0] at h

/-- **`From_11_2` fact `59`**. Lean counterpart of `From_Diagonal.thy`
lines 84–136. -/
theorem from_11_2_fact59 (hlk : B.l = B.k)
    (bigX71 : BigX71 B.μ B.k) (big53 : BigRed53 B.μ B.l) (big41 : BigBlue41 B.μ B.l)
    (bigY65B : BigY65Bblue B.l) (hk16 : 16 ≤ B.k)
    (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (hX0card : B.n / 2 ≤ B.X0.card) (hεbound : 1 / (B.k : ℝ) < B.p0 - 3 * eps B.k) :
    ((B.n : ℝ) + 1) ≤ (2 : ℝ) ^ g712 B.μ B.k * (1 / B.μ) ^ B.k * (1 / (1 - B.μ)) ^
      (B.redSteps B.haltedPoint).card *
        (B.μ / B.bigbeta) ^ B.stepClass_dboostStep_finite.toFinset.card := by
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  set S := B.stepClass_dboostStep_finite.toFinset with hSdef
  have hμ0 : 0 < B.μ := B.mu_pos
  have hμ1 : B.μ < 1 := B.mu_lt_one
  have hbb_gt0 : 0 < B.bigbeta := B.bigbeta_gt0 big53
  have h1mμpos : 0 < 1 - B.μ := by linarith
  -- `n + 1 ≤ 4 · card X0`
  have h4 : ((B.n : ℝ) + 1) ≤ 4 * (B.X0.card : ℝ) := by
    have := B.card_X0_add_card_Y0_le
    have := B.card_X0_pos
    have := B.card_Y0_pos
    have : B.n + 1 ≤ 4 * B.X0.card := by omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < B.μ ^ B.k * (1 - B.μ) ^ t * (B.bigbeta / B.μ) ^ S.card := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (okFun71 B.μ B.k - 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h4eq : (2 : ℝ) ^ (okFun71 B.μ B.k - 2) * 4 = (2 : ℝ) ^ okFun71 B.μ B.k := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_two]; field_simp; norm_num
  -- `card (xSeq halted_point) ≥ 2^ok71 · μ^k · (1-μ)^t · (bigbeta/μ)^s · card X0`, via `X_7_1`
  have hx71 := B.card_xSeq_halted_ge (hlk ▸ bigX71)
  rw [hlk] at hx71
  -- `card (xSeq halted_point) ≤ 2^(g112 k)`, via termination, `Y_6_2_halted`, `rn34_le_2powr_ok`
  have hy62 := B.y_6_2_halted big53 big41 bigY65B hk16 big1 big2
  have hterm : B.TerminationCondition (B.xSeq B.haltedPoint) (B.ySeq B.haltedPoint) :=
    (B.stepperKind_eq_halted_iff B.haltedPoint).mp
      ((B.mem_stepClass_singleton_iff .halted B.haltedPoint).mp B.haltedPoint_halted)
  have hcardX := hterm.resolve_right (not_le.2 (hεbound.trans_le hy62))
  rw [hlk] at hcardX
  have hrn34 := rn34_le_2powr_ok (l := B.k) (k := B.k) B.k_pos le_rfl B.k_pos
  have hC : ((B.xSeq B.haltedPoint).card : ℝ) ≤ (2 : ℝ) ^ g112 B.k := by
    have : ((B.xSeq B.haltedPoint).card : ℝ) ≤
        (ramseyNumber ![B.k, ⌈(B.k : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ) := by exact_mod_cast hcardX
    unfold g112
    linarith
  -- fact `58`
  have h58 : (2 : ℝ) ^ (okFun71 B.μ B.k - 2) *
      ((B.μ ^ B.k * (1 - B.μ) ^ t * (B.bigbeta / B.μ) ^ S.card) * ((B.n : ℝ) + 1)) ≤
      (2 : ℝ) ^ g112 B.k := by
    calc _ ≤ (2 : ℝ) ^ (okFun71 B.μ B.k - 2) *
          ((B.μ ^ B.k * (1 - B.μ) ^ t * (B.bigbeta / B.μ) ^ S.card) * (4 * B.X0.card)) := by
          gcongr
      _ = (2 : ℝ) ^ okFun71 B.μ B.k * B.μ ^ B.k * (1 - B.μ) ^ t *
            (B.bigbeta / B.μ) ^ S.card * (B.X0.card : ℝ) := by rw [← h4eq]; ring
      _ ≤ _ := hx71.trans hC
  -- fact `59`, using `(ok71 - 2) + g712 = g112`
  have hpoweq : (2 : ℝ) ^ (okFun71 B.μ B.k - 2) * (2 : ℝ) ^ g712 B.μ B.k = (2 : ℝ) ^ g112 B.k := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    unfold g712; ring_nf
  rw [← hpoweq] at h58
  have h59 := le_of_mul_le_mul_left h58 h2pos
  have hinv : (1 / B.μ) ^ B.k * (1 / (1 - B.μ)) ^ t * (B.μ / B.bigbeta) ^ S.card =
      (B.μ ^ B.k * (1 - B.μ) ^ t * (B.bigbeta / B.μ) ^ S.card)⁻¹ := by
    rw [mul_inv, mul_inv, ← inv_pow, ← inv_pow, ← inv_pow, one_div, one_div, inv_div]
  rw [show (2 : ℝ) ^ g712 B.μ B.k * (1 / B.μ) ^ B.k * (1 / (1 - B.μ)) ^ t *
      (B.μ / B.bigbeta) ^ S.card = (2 : ℝ) ^ g712 B.μ B.k *
      (B.μ ^ B.k * (1 - B.μ) ^ t * (B.bigbeta / B.μ) ^ S.card)⁻¹ by rw [← hinv]; ring,
    ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

end Book

end CGMS

end FromDiagonal112PartA

/-!
### `ok_fun_11_2`, `ratio`

Lean counterpart of `From_Diagonal.thy` lines 10–17 and 72: the correction function `ok_fun_11_2`
(needed by both branches of the `ZZ_8_6` case split in `From_11_2`) and the `ratio`
abbreviation. Isabelle's facts `ok_fun_11_2a`/`ok_fun_11_2b`/`ok_fun_11_2c`/`ok_fun_11_2 ∈ o(real)`
(`From_Diagonal.thy` lines 19–37) are not stated separately: the bound the proof needs is
`CGMS.eventually_hok111` (`CGMS/Main/Numerics.lean`).
-/

section FromDiagonal112Defs

namespace CGMS

/-- **`ratio`**: `μ·(s+t)/s`. Lean counterpart of Isabelle's `ratio`
abbreviation (`From_Diagonal.thy` line 72). -/
@[expose] noncomputable def ratio112 (μ : ℝ) (s t : ℕ) : ℝ := μ * ((s : ℝ) + t) / s

/-- **`ok_fun_11_2b`**: `k^(39/40)·(log₂ μ + 3·log₂ k)`. Lean
counterpart of Isabelle's `ok_fun_11_2b` (`From_Diagonal.thy` line
12). -/
@[expose] noncomputable def okFun112b (μ : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ ((39 : ℝ) / 40) * (Real.logb 2 μ + 3 * Real.logb 2 k)

/-- **`ok_fun_11_2c`**: `-k·log₂(1-(2/(1-μ))·k^(-1/40))`. Lean
counterpart of Isabelle's `ok_fun_11_2c` (`From_Diagonal.thy` line
14). -/
@[expose] noncomputable def okFun112c (μ : ℝ) (k : ℕ) : ℝ :=
  -(k : ℝ) * Real.logb 2 (1 - (2 / (1 - μ)) * (k : ℝ) ^ ((-1 : ℝ) / 40))

/-- **`ok_fun_11_2`**: `2 - ok_fun_71 μ k + g112 k + max(ok_fun_11_2b μ k)(ok_fun_11_2c μ k)`.
Lean counterpart of Isabelle's `ok_fun_11_2` (`From_Diagonal.thy` lines
16–17). -/
@[expose] noncomputable def okFun112 (μ : ℝ) (k : ℕ) : ℝ :=
  2 - okFun71 μ k + g112 k + max (okFun112b μ k) (okFun112c μ k)

end CGMS

end FromDiagonal112Defs

/-!
### `From_11_2`, `le_h`

Lean counterpart of `From_Diagonal.thy` lines 146–202, inside the case `s < k^(39/40)` of
`From_11_2` (the first branch of `ZZ_8_6`): `|s·log₂(ratio μ s t)| ≤ h 1 k`, where
`h c k := k^(39/40)·(log₂μ + c·log₂k)`.
-/

section FromDiagonal112LeH

namespace CGMS

/-- **`h`**: `k^(39/40)·(log₂μ + c·log₂k)`. Lean counterpart of
Isabelle's locally-defined `h` inside `From_11_2`'s case `s<k^(39/40)`
(`From_Diagonal.thy` line 146). -/
noncomputable def h112 (μ c : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ ((39 : ℝ) / 40) * (Real.logb 2 μ + c * Real.logb 2 k)

private lemma logb_add_logb_nonneg {μ k : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hk : 0 < k)
    (h : 1 ≤ μ ^ 2 * k) : 0 ≤ Real.logb 2 μ + Real.logb 2 k := by
  rw [← Real.logb_mul hμ0.ne' hk.ne']
  refine Real.logb_nonneg (by norm_num) ?_
  by_contra h'
  nlinarith [mul_lt_mul_of_pos_left (not_le.1 h') hμ0]

/-- **`le_h`**: `|s·log₂(ratio μ s t)| ≤ h 1 k`. Lean counterpart of
`From_Diagonal.thy` lines 150–202. -/
private theorem from_11_2_le_h {μ : ℝ} {k s t : ℕ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hbigμ : 1 ≤ μ ^ 2 * (k : ℝ)) (htk : t < k) (hslt : (s : ℝ) < (k : ℝ) ^ ((39 : ℝ) / 40)) :
    |(s : ℝ) * Real.logb 2 (ratio112 μ s t)| ≤ h112 μ 1 k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog := logb_add_logb_nonneg hμ0 hμ1 hkR hbigμ
  have hkpow : (0 : ℝ) ≤ (k : ℝ) ^ ((39 : ℝ) / 40) := by positivity
  unfold h112
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · simpa using mul_nonneg hkpow hlog
  have hsR : (0 : ℝ) < s := by exact_mod_cast hspos
  have hμeq : ratio112 μ s t = μ * (1 + (t : ℝ) / s) := by
    unfold ratio112
    field_simp
  rw [hμeq]
  have h1t : (0 : ℝ) < 1 + (t : ℝ) / s := by positivity
  -- `|log₂ (μ (1 + t/s))| ≤ log₂ μ + log₂ k`
  have hx : |Real.logb 2 (μ * (1 + (t : ℝ) / s))| ≤ Real.logb 2 μ + Real.logb 2 k := by
    rcases le_total (Real.logb 2 (μ * (1 + (t : ℝ) / s))) 0 with h | h
    · rw [abs_of_nonpos h, ← Real.logb_inv, ← Real.logb_mul hμ0.ne' hkR.ne']
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      calc (μ * (1 + (t : ℝ) / s))⁻¹ ≤ μ⁻¹ :=
            inv_anti₀ hμ0 (by nlinarith [show (0 : ℝ) ≤ (t : ℝ) / s by positivity])
        _ ≤ μ * k := by
            rw [inv_le_iff_one_le_mul₀ hμ0]
            nlinarith
    · have hlek : 1 + (t : ℝ) / s ≤ k := by
        have : (t : ℝ) + 1 ≤ k := by exact_mod_cast htk
        have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hspos
        have := div_le_self (Nat.cast_nonneg t) hs1
        linarith
      rw [abs_of_nonneg h, Real.logb_mul hμ0.ne' h1t.ne']
      linarith [Real.logb_le_logb_of_le (b := 2) (by norm_num) h1t hlek]
  calc |(s : ℝ) * Real.logb 2 (μ * (1 + (t : ℝ) / s))|
      = s * |Real.logb 2 (μ * (1 + (t : ℝ) / s))| := by rw [abs_mul, abs_of_pos hsR]
    _ ≤ (k : ℝ) ^ ((39 : ℝ) / 40) * |Real.logb 2 (μ * (1 + (t : ℝ) / s))| := by gcongr
    _ ≤ (k : ℝ) ^ ((39 : ℝ) / 40) * (Real.logb 2 μ + 1 * Real.logb 2 k) := by
        rw [one_mul]; gcongr

end CGMS

end FromDiagonal112LeH

/-!
### `From_11_2`, branch `s < k^(39/40)`

Lean counterpart of `From_Diagonal.thy` lines 145–235, the first branch of the `ZZ_8_6` case
split of `From_11_2` (`s := card(Step_class{dboost_step}) < k^(39/40)`): it assembles fact `59`
(`from_11_2_fact59`), `bigbeta_ge_square` (`Book.bigbeta_ge_square`) and `le_h`
(`from_11_2_le_h`) to close the target inequality of `From_11_2` directly.
-/

section FromDiagonal112Branch1

namespace CGMS

namespace Book

variable (B : Book)

/-- **`From_11_2`, branch `s < k^(39/40)`**. Lean counterpart of
`From_Diagonal.thy` lines 145–235. -/
theorem from_11_2_branch1 (hlk : B.l = B.k)
    (bigX71 : BigX71 B.μ B.k) (big53 : BigRed53 B.μ B.l) (big41 : BigBlue41 B.μ B.l)
    (bigY65B : BigY65Bblue B.l) (hk16 : 16 ≤ B.k)
    (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (hX0card : B.n / 2 ≤ B.X0.card) (hεbound : 1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)
    (hbigμ : 1 ≤ B.μ ^ 2 * (B.k : ℝ))
    (hslt : (B.stepClass_dboostStep_finite.toFinset.card : ℝ) < (B.k : ℝ) ^ ((39 : ℝ) / 40)) :
    Real.logb 2 ((B.n : ℝ) + 1) ≤
      (B.k : ℝ) * Real.logb 2 (1 / B.μ) +
        ((B.redSteps B.haltedPoint).card : ℝ) * Real.logb 2 (1 / (1 - B.μ)) +
        (B.stepClass_dboostStep_finite.toFinset.card : ℝ) *
          Real.logb 2 (ratio112 B.μ B.stepClass_dboostStep_finite.toFinset.card
            (B.redSteps B.haltedPoint).card) +
        okFun112 B.μ B.k := by
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  set S := B.stepClass_dboostStep_finite.toFinset with hSdef
  have h59 := B.from_11_2_fact59 hlk bigX71 big53 big41 bigY65B hk16 big1 big2 hX0card hεbound
  have hμ0 : 0 < B.μ := B.mu_pos
  have hμ1 : B.μ < 1 := B.mu_lt_one
  have h1mμpos : (0 : ℝ) < 1 - B.μ := by linarith
  have hbb_gt0 : 0 < B.bigbeta := B.bigbeta_gt0 big53
  have hkR : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.k_pos
  have htk : t < B.k := by
    have h := B.red_step_limit
    rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
    omega
  -- `le_h`: `|s·log₂(ratio μ s t)| ≤ h 1 k`
  have hleh := (abs_le.mp (from_11_2_le_h hμ0 hμ1 hbigμ htk hslt)).1
  -- `s·log₂(μ/bigbeta) ≤ h 2 k`
  have hlog2 := logb_add_logb_nonneg hμ0 hμ1 hkR hbigμ
  have hlogk : 0 ≤ Real.logb 2 (B.k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast B.k_pos)
  have hratiole : B.μ / B.bigbeta ≤ B.μ * (B.k : ℝ) ^ 2 := by
    have h := B.bigbeta_ge_square big53
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ hbb_gt0]
    nlinarith [mul_le_mul_of_nonneg_left h hμ0.le]
  have h2eq : (S.card : ℝ) * Real.logb 2 (B.μ / B.bigbeta) ≤ h112 B.μ 2 B.k := by
    have hlog : Real.logb 2 (B.μ / B.bigbeta) ≤ Real.logb 2 B.μ + 2 * Real.logb 2 (B.k : ℝ) :=
      calc _ ≤ Real.logb 2 (B.μ * (B.k : ℝ) ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hratiole
        _ = _ := by
            rw [Real.logb_mul hμ0.ne' (by positivity), Real.logb_pow]
            push_cast; ring
    unfold h112
    calc (S.card : ℝ) * Real.logb 2 (B.μ / B.bigbeta)
        ≤ (S.card : ℝ) * (Real.logb 2 B.μ + 2 * Real.logb 2 (B.k : ℝ)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hslt.le (by linarith)
  -- take `log₂` of fact `59`
  have hlog59 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h59
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_pow, Real.logb_pow, Real.logb_pow] at hlog59
  -- combine with `h 2 k`, `le_h` and the `max` in `ok_fun_11_2`
  have hokb : okFun112b B.μ B.k + (B.k : ℝ) ^ ((39 : ℝ) / 40) * Real.logb 2 B.μ =
      h112 B.μ 1 B.k + h112 B.μ 2 B.k := by unfold okFun112b h112; ring
  have hleokfun : g712 B.μ B.k + okFun112b B.μ B.k ≤ okFun112 B.μ B.k := by
    unfold okFun112 g712
    linarith [le_max_left (okFun112b B.μ B.k) (okFun112c B.μ B.k)]
  have hprod : (B.k : ℝ) ^ ((39 : ℝ) / 40) * Real.logb 2 B.μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.logb_neg (by norm_num) hμ0 hμ1).le
  linarith

end Book

end CGMS

end FromDiagonal112Branch1

/-!
### `From_11_2`, branch `s ≥ k^(39/40)`

Lean counterpart of `From_Diagonal.thy` lines 237–269, the second branch of the `ZZ_8_6` case
split of `From_11_2` (`s := card(Step_class{dboost_step}) ≥ k^(39/40)`): it assembles fact `59`
(`from_11_2_fact59`) with the `bigbeta` lower bound of `bigbeta_ge_of_many_dboostSteps`
(`Book.bigbeta_ge_of_many_dboostSteps`) to close the target
inequality of `From_11_2` directly.
-/

section FromDiagonal112Branch2

namespace CGMS

namespace Book

variable (B : Book)

/-- **`From_11_2`, branch `s ≥ k^(39/40)`**. Lean counterpart of
`From_Diagonal.thy` lines 237–269. -/
theorem from_11_2_branch2 (hlk : B.l = B.k)
    (bigX71 : BigX71 B.μ B.k) (big53 : BigRed53 B.μ B.l) (big41 : BigBlue41 B.μ B.l)
    (bigY65B : BigY65Bblue B.l) (hk16 : 16 ≤ B.k)
    (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (hX0card : B.n / 2 ≤ B.X0.card) (hεbound : 1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)
    (hbig_le1 : (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((-1 : ℝ) / 40) < 1)
    (bigX75 : BigX75 B.μ B.l) (ineq85 : Inequality85 B.k) (bigzz81 : BigZZ81 B.μ B.l)
    (hub : BigHeightUpperBound B.k) (big39 : Big39 B.k) (big42a : Big42a B.k) (big42b : Big42b B.k)
    (ineq86 : Inequality86 B.μ B.k)
    (hs_ge : (B.k : ℝ) ^ ((39 : ℝ) / 40) ≤
      (B.stepClass_dboostStep_finite.toFinset.card : ℝ)) :
    Real.logb 2 ((B.n : ℝ) + 1) ≤
      (B.k : ℝ) * Real.logb 2 (1 / B.μ) +
        ((B.redSteps B.haltedPoint).card : ℝ) * Real.logb 2 (1 / (1 - B.μ)) +
        (B.stepClass_dboostStep_finite.toFinset.card : ℝ) *
          Real.logb 2 (ratio112 B.μ B.stepClass_dboostStep_finite.toFinset.card
            (B.redSteps B.haltedPoint).card) +
        okFun112 B.μ B.k := by
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  set S := B.stepClass_dboostStep_finite.toFinset with hSdef
  have h59 := B.from_11_2_fact59 hlk bigX71 big53 big41 bigY65B hk16 big1 big2 hX0card hεbound
  have hμ0 : 0 < B.μ := B.mu_pos
  have hμ1 : B.μ < 1 := B.mu_lt_one
  have h1mμpos : (0 : ℝ) < 1 - B.μ := by linarith
  have hzz86 := B.bigbeta_ge_of_many_dboostSteps bigX75 big53 ineq85 big41 bigzz81 hub hk16 big39
      bigY65B big42a big42b
    ineq86 hs_ge
  have hbb_gt0 : 0 < B.bigbeta := B.bigbeta_gt0 big53
  have hkR : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.k_pos
  have hspos : (0 : ℝ) < S.card := (Real.rpow_pos_of_pos hkR _).trans_le hs_ge
  have hsk : (S.card : ℝ) < B.k := by
    have h := B.bblue_dboost_step_limit
    have hs' : (B.StepClass {StepKind.dboostStep}).ncard = S.card := by
      rw [Set.ncard_eq_toFinset_card _ B.stepClass_dboostStep_finite, ← hSdef]
    exact_mod_cast (by omega : S.card < B.k)
  set L : ℝ := 1 - (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((-1 : ℝ) / 40) with hLdef
  have hL0 : 0 < L := by rw [hLdef]; linarith
  have hL1 : L < 1 := by
    have : (0 : ℝ) < (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((-1 : ℝ) / 40) := by positivity
    rw [hLdef]; linarith
  have hratiopos : (0 : ℝ) < (S.card : ℝ) / ((S.card : ℝ) + t) := by positivity
  -- `†`: `s·log₂(μ/bigbeta) ≤ s·log₂(ratio) - k·log₂ L`
  have hlogbb : Real.logb 2 (L * ((S.card : ℝ) / ((S.card : ℝ) + t))) ≤ Real.logb 2 B.bigbeta :=
    Real.logb_le_logb_of_le (by norm_num) (mul_pos hL0 hratiopos) hzz86
  rw [Real.logb_mul hL0.ne' hratiopos.ne'] at hlogbb
  have hratio : ratio112 B.μ S.card t = B.μ / ((S.card : ℝ) / ((S.card : ℝ) + t)) := by
    unfold ratio112
    rw [div_div_eq_mul_div]
  have hd : Real.logb 2 (B.μ / B.bigbeta) ≤
      Real.logb 2 (ratio112 B.μ S.card t) - Real.logb 2 L := by
    rw [hratio, Real.logb_div hμ0.ne' hratiopos.ne', Real.logb_div hμ0.ne' hbb_gt0.ne']
    linarith
  have hlogneg : Real.logb 2 L < 0 := Real.logb_neg (by norm_num) hL0 hL1
  have hdagger : (S.card : ℝ) * Real.logb 2 (B.μ / B.bigbeta) ≤
      (S.card : ℝ) * Real.logb 2 (ratio112 B.μ S.card t) - (B.k : ℝ) * Real.logb 2 L := by
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg S.card),
      mul_nonneg (sub_nonneg.2 hsk.le) (neg_nonneg.2 hlogneg.le)]
  -- take `log₂` of fact `59`
  have hlog59 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h59
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_pow, Real.logb_pow, Real.logb_pow] at hlog59
  unfold okFun112
  unfold g712 at hlog59
  have hc : okFun112c B.μ B.k = -(B.k : ℝ) * Real.logb 2 L := rfl
  linarith [le_max_right (okFun112b B.μ B.k) (okFun112c B.μ B.k)]

end Book

end CGMS

end FromDiagonal112Branch2

/-!
### `From_11_2`, top-level assembly

Lean counterpart of `From_Diagonal.thy` lines 76–271 (the full `From_11_2` lemma, in the `l:=k`
context): it dispatches on `S.card < k^(39/40)` (Isabelle's `consider ... | ...` case split,
driven by `ZZ_8_6`) between `from_11_2_branch1` and `from_11_2_branch2`, each of which already
proves the full target inequality in its own case, in the style of the top-level assembly
`ramseyNumber_le_exp_mul_choose_closer`.
-/

section FromDiagonal112

namespace CGMS

namespace Book

variable (B : Book)

/-- **`From_11_2`**. Lean counterpart of `From_Diagonal.thy` lines
76–271. -/
theorem logb_card_succ_le (hlk : B.l = B.k)
    (bigX71 : BigX71 B.μ B.k) (big53 : BigRed53 B.μ B.l) (big41 : BigBlue41 B.μ B.l)
    (bigY65B : BigY65Bblue B.l) (hk16 : 16 ≤ B.k)
    (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (hX0card : B.n / 2 ≤ B.X0.card) (hεbound : 1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)
    (hbigμ : 1 ≤ B.μ ^ 2 * (B.k : ℝ))
    (hbig_le1 : (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((-1 : ℝ) / 40) < 1)
    (bigX75 : BigX75 B.μ B.l) (ineq85 : Inequality85 B.k) (bigzz81 : BigZZ81 B.μ B.l)
    (hub : BigHeightUpperBound B.k) (big39 : Big39 B.k) (big42a : Big42a B.k) (big42b : Big42b B.k)
    (ineq86 : Inequality86 B.μ B.k) :
    Real.logb 2 ((B.n : ℝ) + 1) ≤
      (B.k : ℝ) * Real.logb 2 (1 / B.μ) +
        ((B.redSteps B.haltedPoint).card : ℝ) * Real.logb 2 (1 / (1 - B.μ)) +
        (B.stepClass_dboostStep_finite.toFinset.card : ℝ) *
          Real.logb 2 (ratio112 B.μ B.stepClass_dboostStep_finite.toFinset.card
            (B.redSteps B.haltedPoint).card) +
        okFun112 B.μ B.k := by
  by_cases hcase : (B.stepClass_dboostStep_finite.toFinset.card : ℝ) < (B.k : ℝ) ^ ((39 : ℝ) / 40)
  · exact B.from_11_2_branch1 hlk bigX71 big53 big41 bigY65B hk16 big1 big2 hX0card hεbound hbigμ
      hcase
  · push Not at hcase
    exact B.from_11_2_branch2 hlk bigX71 big53 big41 bigY65B hk16 big1 big2 hX0card hεbound
      hbig_le1 bigX75 ineq85 bigzz81 hub big39 big42a big42b ineq86 hcase

end Book

end CGMS

end FromDiagonal112

/-!
### `From_11_3`

Lean counterpart of Isabelle's `From_11_3` (`From_Diagonal.thy` lines 276–358, in locale `Book`,
with `l:=k`): `log 2 nV' ≤ log 2 (RN k (k-t)) + s + t + 2 - ok_fun_61 k`, where
`t := card(Step_class{red_step})`, `s := card(Step_class{dboost_step})`, `nV' := n+1`.
-/

section FromDiagonal113

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`From_11_3`**. Lean counterpart of Isabelle's `From_Diagonal.thy`
lines 276–358. -/
theorem logb_card_succ_le_logb_ramseyNumber (hlk : B.l = B.k)
    (big53 : BigRed53 B.μ B.l) (bigblue : BigBlue41 B.μ B.l) (bigY65B : BigY65Bblue B.l)
    (hk16 : 16 ≤ B.k) (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (big13 : eps B.k ^ ((1 : ℝ) / 2) ≤ 1 / 3) (hp0Min : 2 * eps B.k ^ ((1 : ℝ) / 2) < B.basis.p0Min)
    (hY0card : B.n / 2 ≤ B.Y0.card) (hp0half : 1 / 2 ≤ B.p0) :
    Real.logb 2 ((B.n : ℝ) + 1) ≤
      Real.logb 2 (ramseyNumber ![B.k, (B.k - (B.redSteps B.haltedPoint).card)] : ℝ) +
        (B.stepClass_dboostStep_finite.toFinset.card : ℝ) +
        ((B.redSteps B.haltedPoint).card : ℝ) + 2 - okFun61 B.basis.p0Min B.k := by
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  set S := B.stepClass_dboostStep_finite.toFinset with hSdef
  -- `card ST = t + card S`, as in `card_ySeq_halted_ge_far`
  have hdisj : Disjoint (B.StepClass {StepKind.redStep}) (B.StepClass {StepKind.dboostStep}) := by
    rw [Set.disjoint_left]
    intro m h₁ h₂
    exact absurd (((B.mem_stepClass_singleton_iff .redStep m).1 h₁).symm.trans
      ((B.mem_stepClass_singleton_iff .dboostStep m).1 h₂)) (by decide)
  have hSTeq : (B.redDboostSteps B.haltedPoint).card = t + S.card := by
    have hunion : B.StepClass {StepKind.redStep, .dboostStep} =
        B.StepClass {StepKind.redStep} ∪ B.StepClass {StepKind.dboostStep} := by
      ext m
      simp only [mem_stepClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    have ht' : (B.StepClass {StepKind.redStep}).ncard = t := by
      rw [B.stepClass_redStep_eq, Set.ncard_coe_finset, ← htdef]
    have hs' : (B.StepClass {StepKind.dboostStep}).ncard = S.card := by
      rw [Set.ncard_eq_toFinset_card _ B.stepClass_dboostStep_finite, ← hSdef]
    rw [← Set.ncard_coe_finset, B.st_haltedPoint_coe_eq, hunion,
      Set.ncard_union_eq hdisj (by rw [B.stepClass_redStep_eq]; exact (B.redSteps _).finite_toSet)
        B.stepClass_dboostStep_finite, ht', hs']
  -- `n + 1 ≤ 4 · card Y0`
  have h4 : ((B.n : ℝ) + 1) / 4 ≤ B.Y0.card := by
    have := B.card_X0_add_card_Y0_le
    have := B.card_Y0_pos
    have : B.n + 1 ≤ 4 * B.Y0.card := by omega
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast this.trans_eq (mul_comm _ _)
  -- first bound: `2^(-s-t+ok_fun_61-2) * (n+1) ≤ card (ySeq halted_point)`
  have hy61 := B.card_ySeq_halted_div_ge big53 bigblue bigY65B hk16 big1 big2 big13 hp0Min
  rw [hSTeq] at hy61
  have hstep0 := (le_div_iff₀ (by exact_mod_cast B.card_Y0_pos : (0 : ℝ) < B.Y0.card)).mp hy61
  have hp0 : 0 ≤ B.p0 := by linarith
  have h2 : (2 : ℝ) ^ (-(S.card : ℝ) - t + okFun61 B.basis.p0Min B.k - 2) =
      (2 : ℝ) ^ okFun61 B.basis.p0Min B.k * (1 / 2 : ℝ) ^ (t + S.card) / 4 := by
    have : -(S.card : ℝ) - t + okFun61 B.basis.p0Min B.k - 2 =
        okFun61 B.basis.p0Min B.k - ((t + S.card : ℕ) : ℝ) - 2 := by push_cast; ring
    rw [this, Real.rpow_sub two_pos, Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_two,
      one_div, inv_pow]
    field_simp
    norm_num
  have hchain : (2 : ℝ) ^ (-(S.card : ℝ) - t + okFun61 B.basis.p0Min B.k - 2) * ((B.n : ℝ) + 1) ≤
      (B.ySeq B.haltedPoint).card :=
    calc _ = (2 : ℝ) ^ okFun61 B.basis.p0Min B.k * (1 / 2 : ℝ) ^ (t + S.card) *
          (((B.n : ℝ) + 1) / 4) := by rw [h2]; ring
      _ ≤ (2 : ℝ) ^ okFun61 B.basis.p0Min B.k * B.p0 ^ (t + S.card) * (((B.n : ℝ) + 1) / 4) := by
          gcongr
      _ ≤ (2 : ℝ) ^ okFun61 B.basis.p0Min B.k * B.p0 ^ (t + S.card) * B.Y0.card := by gcongr
      _ ≤ _ := hstep0
  -- second bound: a Red `(k-t)`-clique in `ySeq halted_point` extends `aSeq halted_point`
  have hYlt : (B.ySeq B.haltedPoint).card < ramseyNumber ![B.k, (B.k - t)] := by
    by_contra hge
    obtain ⟨K, hKsub, hKred | hKblue⟩ := B.toNoCliques.red_blue_ramsey
      (by rw [ramseyNumber_comm]; exact not_lt.1 hge)
    · have hvalid := B.validState_stepper B.haltedPoint
      have hcross : AllEdgesBetween B.Red (↑(B.aSeq B.haltedPoint) : Set B.V)
          ((↑(B.xSeq B.haltedPoint) : Set B.V) ∪ ↑(B.ySeq B.haltedPoint)) := hvalid.2.2.1
      have hKcrossA : AllEdgesBetween B.Red (↑K : Set B.V)
          (↑(B.aSeq B.haltedPoint) : Set B.V) := fun x hx y hy hne =>
        B.Red.adj_symm (hcross y hy x (Or.inr (hKsub hx)) hne.symm)
      have htk : t < B.k := by
        have h := B.red_step_limit
        rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
        omega
      have hcardA : (B.aSeq B.haltedPoint).card = t := by
        have := B.red_step_eq_aSeq
        rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at this
        omega
      refine B.noRedClique ⟨K ∪ B.aSeq B.haltedPoint, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact isClique_union hKred.isClique (B.aRedClique hvalid) hKcrossA
      · have hdisjKA : Disjoint K (B.aSeq B.haltedPoint) := hvalid.1.2.2.2.1.mono_left hKsub
        rw [Finset.card_union_of_disjoint hdisjKA, hcardA, hKred.card_eq]
        omega
    · rw [← hlk] at hKblue
      exact B.noBlueClique ⟨K, hKblue⟩
  -- take `log₂` of both sides
  have hlt : ((B.ySeq B.haltedPoint).card : ℝ) < ramseyNumber ![B.k, B.k - t] := by
    exact_mod_cast hYlt
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    (hchain.trans_lt hlt).le
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
    at hlog
  linarith

end Book

end CGMS

end FromDiagonal113

/-!
### `FF`, `GG`, `bigF_bound`

Lean counterpart of `From_Diagonal.thy` lines 364–427: the two comparison functions `FF`/`GG` (an
actual-Ramsey-number bound vs. a closed-form estimate) and the basic algebraic facts about them
(`log2_RN_ge0`, `le_bigF_bound`, `bigF_mono_right`, `bigF_bigG_bound`). These are finite,
self-contained
real-number algebra with no `Book`/graph content and no `∀^∞`/asymptotic-existence component,
unlike most of the rest of `From_Diagonal.thy` (`From_11_2`/`From_11_3`, both substantial
`Book`-context arguments, and `ok_fun_11_2* ∈ o(real)`, asymptotic facts that are not
formalised).
-/

section FromDiagonalFF

namespace CGMS

open SimpleGraph

/-- **`FF`**: `log 2 (RN k ⌊k-xk⌋) / k + x + y`. Lean counterpart of
Isabelle's `FF` (`From_Diagonal.thy` line 364). -/
@[expose] noncomputable def bigF (k : ℕ) (x y : ℝ) : ℝ :=
  Real.logb 2 (ramseyNumber ![k, ⌊(k : ℝ) - x * k⌋₊]) / k + x + y

/-- **`GG`**: a closed-form estimate. Lean counterpart of Isabelle's
`GG` (`From_Diagonal.thy` line 367). -/
@[expose] noncomputable def bigG (μ x y : ℝ) : ℝ :=
  Real.logb 2 (1 / μ) + x * Real.logb 2 (1 / (1 - μ)) + y * Real.logb 2 (μ * (x + y) / y)

/-- **`bigF_bound`**: `FF k 0 u + 1`. Lean counterpart of Isabelle's
`bigF_bound` (`From_Diagonal.thy` line 370). -/
noncomputable def bigFBound (k : ℕ) (u : ℝ) : ℝ := bigF k 0 u + 1

/-- `ramseyNumber ![k, 0] = 0` (an empty blue clique always exists). -/
theorem ramseyNumber_right_zero (k : ℕ) : ramseyNumber ![k, 0] = 0 := by
  have hprop : RamseyProperty 0 k 0 := by
    intro C
    right
    exact ⟨∅, by simp⟩
  exact Nat.le_zero.mp (ramseyNumber_le_of_ramseyProperty hprop)

/-- **`log2_RN_ge0`**: `0 ≤ log 2 (RN k k) / k`. Lean counterpart of
Isabelle's `log2_RN_ge0` (`From_Diagonal.thy` line 373). -/
private theorem log2_RN_ge0 (k : ℕ) : 0 ≤ Real.logb 2 (ramseyNumber ![k, k]) / k := by
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp [hk0]
  · have hRN : 1 ≤ ramseyNumber ![k, k] := ramseyNumber_pos hkpos hkpos
    have hRNR : (1 : ℝ) ≤ (ramseyNumber ![k, k] : ℝ) := by exact_mod_cast hRN
    have hlog : 0 ≤ Real.logb 2 (ramseyNumber ![k, k] : ℝ) := Real.logb_nonneg (by norm_num) hRNR
    exact div_nonneg hlog (Nat.cast_nonneg k)

/-- **`le_bigF_bound`**: `bigF k x y ≤ bigF_bound k u`, given `x∈[0,1]`,
`y∈[0,u]`. Lean counterpart of Isabelle's `le_bigF_bound`
(`From_Diagonal.thy` lines 383–406). -/
private theorem le_bigF_bound {k : ℕ} {x y u : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) u) : bigF k x y ≤ bigFBound k u := by
  have hFF0u : bigF k 0 u = Real.logb 2 (ramseyNumber ![k, k] : ℝ) / k + u := by
    unfold bigF; simp only [zero_mul, sub_zero, Nat.floor_natCast]; ring
  unfold bigFBound
  rw [hFF0u]
  unfold bigF
  by_cases hfloor : ⌊(k : ℝ) - x * k⌋₊ = 0
  · rw [hfloor, ramseyNumber_right_zero]
    simp only [Nat.cast_zero, Real.logb_zero, zero_div]
    linarith [log2_RN_ge0 k, hx.2, hy.2]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero fun h => hfloor (by subst h; simp)
    have hle : ⌊(k : ℝ) - x * k⌋₊ ≤ k :=
      (Nat.floor_le_floor (by nlinarith [hx.1])).trans_eq (Nat.floor_natCast k)
    have hRNpos := ramseyNumber_pos hkpos (Nat.pos_of_ne_zero hfloor)
    have hlog : Real.logb 2 (ramseyNumber ![k, ⌊(k : ℝ) - x * k⌋₊] : ℝ) ≤
        Real.logb 2 (ramseyNumber ![k, k] : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hRNpos)
        (by exact_mod_cast ramseyNumber_mono_right hle)
    linarith [div_le_div_of_nonneg_right hlog (Nat.cast_nonneg k), hx.2, hy.2]

/-- **`FF2`**: `FF` is monotone in `y`. Lean counterpart of Isabelle's
`FF2` (`From_Diagonal.thy` line 408). -/
private theorem bigF_mono_right {k : ℕ} {x y y' : ℝ} (h : y' ≤ y) : bigF k x y' ≤ bigF k x y := by
  unfold bigF; linarith

/-- **`bigF_bigG_bound`**: `min (bigF k x y) (bigG μ x y) + η ≤ bigF_bound k (μ/(1-μ)+η) + η`.
Lean counterpart of Isabelle's `bigF_bigG_bound` (`From_Diagonal.thy`
lines 411–427). -/
private theorem bigF_bigG_bound {k : ℕ} {μ x y η : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) (μ * x / (1 - μ) + η)) :
    min (bigF k x y) (bigG μ x y) + η ≤ bigFBound k (μ / (1 - μ) + η) + η := by
  have hyle : y ≤ μ / (1 - μ) + η := by
    have h1 : (0 : ℝ) < 1 - μ := by linarith
    have : μ * x / (1 - μ) ≤ μ / (1 - μ) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hμ0.le hx.2) h1.le
    linarith [hy.2]
  have hFFub : bigF k x y ≤ bigFBound k (μ / (1 - μ) + η) :=
    (le_bigF_bound hx ⟨hy.1, le_rfl⟩).trans <| by
      unfold bigFBound; linarith [bigF_mono_right (k := k) (x := 0) hyle]
  linarith [min_le_left (bigF k x y) (bigG μ x y)]

end CGMS

end FromDiagonalFF
