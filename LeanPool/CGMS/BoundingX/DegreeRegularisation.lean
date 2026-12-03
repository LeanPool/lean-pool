/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.BoundingX.RedBlueSteps
import LeanPool.CGMS.BigBlueSteps.StepLimit
import LeanPool.CGMS.BoundingX.DensityBoost
import LeanPool.CGMS.RedSteps.Neighbourhoods
import LeanPool.CGMS.RedSteps.Lemma
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Lemma

/-!
# Bounding the size of `X`: Lemmas 7.7, 7.9 and 7.11

This file contains the last part of the estimates on the size of `Xseq i` along the step sequence
of a book `B`. Observation 7.7 and Lemma 7.9 concern a degree-regularisation step `i`: the density
gain `pseq (i+1) - pseq i` is at least the proportion of removed vertices times a constant, and
hence `Xseq` loses at most a factor `1 - 2ε^(1/4)` of its size unless the height jumps.
Lemma 7.11 bounds the number of red and density-boost steps at which the density jumps by at
least `ε^(-1/4)·alpha 1`, by a telescoping argument for the truncated density
`pstar i := min (pseq i) qstar`, with separate bounds for the red/density-boost steps and for the
big-blue steps.

This file translates part of the Isabelle theory `Bounding_X.thy` (lines 777–1322) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.pseq_succ_sub_ge_of_dregStep`: Observation 7.7, the density gain at a
  degree-regularisation step.
* `CGMS.Book.card_xSeq_succ_ge_of_dregStep`: Lemma 7.9, the bound on the loss in the size of `Xseq`
  at such a step.
* `CGMS.Book.card_steps_inter_pseqJump_le`: Lemma 7.11, the bound on the number of density jumps in
  `C`.
* `CGMS.Book.qstar`, `CGMS.Book.pstar`, `CGMS.Book.CProp711`: the truncation level, truncated
  density and jump condition used in Lemma 7.11.
* `CGMS.Book.x711_B_bound`, `CGMS.Book.x711_RS_half`, `CGMS.Book.x711_C_sum`: the three sum bounds
  combined in the proof of Lemma 7.11.
* `CGMS.BigX711`, `CGMS.BigX79`: the size thresholds for Lemmas 7.11 and 7.9.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `X_7_11`'s definitions, size hypothesis, and `hgt qstar` bound

Lean counterpart of the opening block of Isabelle's `X_7_11` (`Bounding_X.thy` lines 1097–1158):
the local definitions `qstar`, `pstar` and `C` and the size hypothesis `Big_X_7_11`, plus the
bound `hgt qstar ≤ 2·ε^(-1/4)` and a small `min`-Lipschitz helper reused by both the red-step and
big-blue-step pointwise bounds later in the proof.
-/

section X711Setup

namespace CGMS

/-- **`Big_X_7_11_inequalities k`**: the four `real_asymp`-derived
numeric inequalities `X_7_11` needs. Lean counterpart of Isabelle's
`Big_X_7_11_inequalities` (`Bounding_X.thy` lines 1097–1101). -/
@[expose] def BigX711Ineq (k : ℕ) : Prop :=
  eps k * eps k ^ ((-1 : ℝ) / 4) ≤ (1 + eps k) ^ (2 * ⌊eps k ^ ((-1 : ℝ) / 4)⌋₊) - 1 ∧
    2 * eps k ^ ((-1 : ℝ) / 2) * (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) ∧
    (1 + eps k) * (1 + eps k) ^ ((2 : ℝ) * eps k ^ ((-1 : ℝ) / 4)) ≤ 2 ∧
    (1 + eps k) ^ (⌊2 * eps k ^ ((-1 : ℝ) / 4)⌋₊ + ⌊2 * eps k ^ ((-1 : ℝ) / 2)⌋₊ - 1) ≤ 2

/-- **`Big_X_7_11 μ l`**: the combined size threshold `X_7_11` needs.
Lean counterpart of Isabelle's `Big_X_7_11` (`Bounding_X.thy` lines
1103–1105). -/
@[expose] def BigX711 (μ : ℝ) (l : ℕ) : Prop :=
  BigX75 μ l ∧ BigRed53 μ l ∧ BigY65Bblue l ∧ ∀ k : ℕ, l ≤ k → BigX711Ineq k

namespace Book

variable (B : Book)

/-- **`qstar`**: `p0 + ε^(-1/4)·alpha 1`. Lean counterpart of
Isabelle's local `define "qstar ≡ p0 + ε powr (-1/4) * alpha 1"`
(`Bounding_X.thy` line 1124). -/
noncomputable def qstar : ℝ := B.p0 + eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1

/-- **`pstar i`**: `min (pseq i) qstar`. Lean counterpart of Isabelle's
local `define "pstar ≡ λi. min (pseq i) qstar"` (`Bounding_X.thy` line
1125). -/
noncomputable def pstar (i : ℕ) : ℝ := min (B.pseq i) B.qstar

/-- **`C` (`X_7_11`'s height-jump condition)**: `pseq i ≥ pseq(i-1) +
ε^(-1/4)·alpha 1 ∧ pseq(i-1) ≤ p0`. Lean counterpart of Isabelle's
local `defines "C ≡ {i. pseq i ≥ pseq (i-1) + ε powr (-1/4) * alpha 1
∧ pseq (i-1) ≤ p0}"` (`Bounding_X.thy` line 1120). -/
@[expose] def CProp711 (B : Book) (i : ℕ) : Prop :=
  B.pseq (i - 1) + eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 ≤ B.pseq i ∧ B.pseq (i - 1) ≤ B.p0

/-- **`min`-Lipschitz helper**: if `b - K ≤ a` with `0 ≤ K`, then
`-K ≤ min a c - min b c`. Used for both the red-step and big-blue-step
pointwise bounds inside `X_7_11`. -/
private theorem min_sub_min_ge_neg {a b c K : ℝ} (hK : 0 ≤ K) (h : b - K ≤ a) :
    -K ≤ min a c - min b c := by
  rcases le_total a c with hac | hac <;> rcases le_total b c with hbc | hbc <;>
    simp only [min_eq_left, min_eq_right, hac, hbc] <;> linarith

/-- `alpha 1 = ε / k`. -/
private lemma alpha_one_eq : B.alpha 1 = eps B.k / B.k := by
  simpa using B.alpha_eq (h := 1) (by norm_num)

/-- **`hgt qstar ≤ 2·ε^(-1/4)`**. Lean counterpart of Isabelle's local
fact `hgt_qstar_le` (`Bounding_X.thy` lines 1151–1158). -/
theorem hgt_qstar_le (big : BigX711Ineq B.k) :
    (B.hgt B.qstar : ℝ) ≤ 2 * eps B.k ^ ((-1 : ℝ) / 4) := by
  obtain ⟨h711, -, -, -⟩ := big
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  -- `1 ≤ ε^(-1/4)`, hence `0 < 2·⌊ε^(-1/4)⌋₊`.
  have heps_inv_ge1 : (1 : ℝ) ≤ eps B.k ^ ((-1 : ℝ) / 4) := by
    have := Real.rpow_le_rpow_of_exponent_ge hepspos (eps_le_one B.toNoCliques.k_pos)
      (show (-1 : ℝ) / 4 ≤ 0 by norm_num)
    rwa [Real.rpow_zero] at this
  have hfloor_ge1 : 1 ≤ ⌊eps B.k ^ ((-1 : ℝ) / 4)⌋₊ := (Nat.one_le_floor_iff _).mpr heps_inv_ge1
  set m := 2 * ⌊eps B.k ^ ((-1 : ℝ) / 4)⌋₊ with hmdef
  -- `qstar ≤ qfun m`.
  have hqle : B.qstar ≤ B.qfun m := by
    rw [Book.qstar, B.alpha_one_eq, Book.qfun, qfunBase]
    have hstep : eps B.k ^ ((-1 : ℝ) / 4) * (eps B.k / B.k) ≤
        ((1 + eps B.k) ^ m - 1) / B.k := by
      rw [le_div_iff₀ hkpos, show eps B.k ^ ((-1 : ℝ) / 4) * (eps B.k / B.k) * B.k =
        eps B.k ^ ((-1 : ℝ) / 4) * eps B.k by field_simp]
      linarith [h711]
    linarith [hstep]
  have hhgtmR : (B.hgt B.qstar : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast B.hgt_le_of_qfun_le (by omega) hqle
  have : (⌊eps B.k ^ ((-1 : ℝ) / 4)⌋₊ : ℝ) ≤ eps B.k ^ ((-1 : ℝ) / 4) :=
    Nat.floor_le (by positivity)
  rw [hmdef] at hhgtmR
  push_cast at hhgtmR
  linarith

end Book

end CGMS

end X711Setup

/-!
### `X_7_11`'s big-blue-step sum bound (`B`)

Lean counterpart of the big-blue-step block inside Isabelle's `X_7_11` (`Bounding_X.thy`
lines 1200–1261): `-alpha 1·k ≤ ∑i∈Step_class{bblue_step}, pstar(Suc i) - pstar(i-1)`.
-/

section X711BblueBound

namespace CGMS

namespace Book

variable (B : Book)

/-- **`h'`**: `hgt qstar + ⌊2·ε^(-1/2)⌋₊`. Lean counterpart of
Isabelle's local `define "h' ≡ hgt qstar + nat⌊2·ε powr (-1/2)⌋"`
(`Bounding_X.thy` line 1201). -/
noncomputable def hprime711 (B : Book) : ℕ := B.hgt B.qstar + ⌊2 * eps B.k ^ ((-1 : ℝ) / 2)⌋₊

/-- **`alpha h' ≤ 2·alpha 1`**. Lean counterpart of Isabelle's local
fact at `Bounding_X.thy` lines 1212–1227. -/
theorem alpha_hprime711_le (big711 : BigX711Ineq B.k) : B.alpha B.hprime711 ≤ 2 * B.alpha 1
    := by
  have hle2 := big711.2.2.2
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hqstarle := B.hgt_qstar_le ⟨big711.1, big711.2.1, big711.2.2.1, big711.2.2.2⟩
  have hhgtqstar_le : B.hgt B.qstar ≤ ⌊2 * eps B.k ^ ((-1 : ℝ) / 4)⌋₊ := Nat.le_floor hqstarle
  set n1 := ⌊2 * eps B.k ^ ((-1 : ℝ) / 4)⌋₊ with hn1def
  set n2 := ⌊2 * eps B.k ^ ((-1 : ℝ) / 2)⌋₊ with hn2def
  have hh'le : B.hprime711 ≤ n1 + n2 := by
    rw [Book.hprime711, ← hn2def]
    omega
  have hh'pos : 0 < B.hprime711 := by
    rw [Book.hprime711]
    have := B.hgt_pos B.qstar
    omega
  have hmono : B.alpha B.hprime711 ≤ B.alpha (n1 + n2) := B.alpha_mono hh'le hh'pos
  have hsumpos : 0 < n1 + n2 := lt_of_lt_of_le hh'pos hh'le
  have halpha_sum_eq : B.alpha (n1 + n2) = eps B.k * (1 + eps B.k) ^ (n1 + n2 - 1) / B.k :=
    B.alpha_eq hsumpos
  have hbound : eps B.k * (1 + eps B.k) ^ (n1 + n2 - 1) / (B.k : ℝ) ≤ 2 * (eps B.k / B.k) := by
    rw [div_le_iff₀ hkpos]
    have heq : 2 * (eps B.k / (B.k : ℝ)) * (B.k : ℝ) = 2 * eps B.k := by field_simp
    rw [heq]
    nlinarith [hle2, hepspos.le]
  linarith [hmono, hbound, halpha_sum_eq, B.alpha_one_eq]

/-- **Pointwise bound at `i ∈ Step_class{bblue_step}`**: `-ε^(-1/2)·
alpha h' ≤ pstar(i+1) - pstar(i-1)`. Lean counterpart of the inner
`sum_mono` case block inside Isabelle's `X_7_11` (`Bounding_X.thy`
lines 1233–1256). -/
theorem x711_pointwise_B {i : ℕ} (hiB : i ∈ B.StepClass {StepKind.bblueStep})
    (bigY65B : BigY65Bblue B.l) (_big711 : BigX711Ineq B.k) :
    -(eps B.k ^ ((-1 : ℝ) / 2) * B.alpha B.hprime711) ≤ B.pstar (i + 1) - B.pstar (i - 1) := by
  simp only [Book.pstar]
  have hepsinvhalf_nn : (0 : ℝ) ≤ eps B.k ^ ((-1 : ℝ) / 2) := Real.rpow_nonneg (eps_nonneg B.k) _
  by_cases hcase : (B.hgt B.qstar : ℝ) + 2 * eps B.k ^ ((-1 : ℝ) / 2) < (B.hgt (B.pseq (i - 1)) : ℝ)
  · have hy65b := B.hgt_succ_ge_of_bblueStep hiB bigY65B
    have hgt_gt_suc : (B.hgt B.qstar : ℝ) < (B.hgt (B.pseq (i + 1)) : ℝ) := by
      linarith [hy65b, hcase]
    have hgt_gt_pred : (B.hgt B.qstar : ℝ) < (B.hgt (B.pseq (i - 1)) : ℝ) := by linarith [hcase]
    have hgt_gt_suc' : B.hgt B.qstar < B.hgt (B.pseq (i + 1)) := by exact_mod_cast hgt_gt_suc
    have hgt_gt_pred' : B.hgt B.qstar < B.hgt (B.pseq (i - 1)) := by exact_mod_cast hgt_gt_pred
    have h1 : B.qstar < B.pseq (i + 1) := B.lt_of_hgt_lt_hgt hgt_gt_suc'
    have h2 : B.qstar < B.pseq (i - 1) := B.lt_of_hgt_lt_hgt hgt_gt_pred'
    rw [min_eq_right h1.le, min_eq_right h2.le]
    have hnn : (0 : ℝ) ≤ eps B.k ^ ((-1 : ℝ) / 2) * B.alpha B.hprime711 :=
      mul_nonneg hepsinvhalf_nn (B.alpha_nonneg _)
    simp
    linarith [hnn]
  · push Not at hcase
    -- `hgt(pseq(i-1)) ≤ h'`.
    have hh'le : B.hgt (B.pseq (i - 1)) ≤ B.hprime711 := by
      rw [Book.hprime711]
      have hfl : 2 * eps B.k ^ ((-1 : ℝ) / 2) < (⌊2 * eps B.k ^ ((-1 : ℝ) / 2)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have : (B.hgt (B.pseq (i - 1)) : ℝ) < (B.hgt B.qstar : ℝ) +
          (⌊2 * eps B.k ^ ((-1 : ℝ) / 2)⌋₊ : ℝ) + 1 := by linarith [hcase, hfl]
      have hlt : B.hgt (B.pseq (i - 1)) < B.hgt B.qstar + ⌊2 * eps B.k ^ ((-1 : ℝ) / 2)⌋₊ + 1 := by
        exact_mod_cast this
      omega
    have halpha_mono : B.alpha (B.hgt (B.pseq (i - 1))) ≤ B.alpha B.hprime711 :=
      B.alpha_mono hh'le (B.hgt_pos _)
    have hy64b := B.pseq_succ_ge_of_bblueStep hiB
    have hb : B.pseq (i - 1) - eps B.k ^ ((-1 : ℝ) / 2) * B.alpha B.hprime711 ≤ B.pseq (i + 1) := by
      have hmul : eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt (B.pseq (i - 1))) ≤
          eps B.k ^ ((-1 : ℝ) / 2) * B.alpha B.hprime711 :=
        mul_le_mul_of_nonneg_left halpha_mono hepsinvhalf_nn
      linarith [hy64b, hmul]
    exact min_sub_min_ge_neg (mul_nonneg hepsinvhalf_nn (B.alpha_nonneg _)) hb

/-- **`B`-sum bound**: `-eps^(-1/2)·alpha h'·card B ≤ ∑i∈B, pstar
(i+1) - pstar(i-1)`. -/
theorem x711_B_sum (bigY65B : BigY65Bblue B.l) (big711 : BigX711Ineq B.k) :
    -(eps B.k ^ ((-1 : ℝ) / 2) * B.alpha B.hprime711) * B.stepClass_bblueStep_finite.toFinset.card ≤
      ∑ i ∈ B.stepClass_bblueStep_finite.toFinset, (B.pstar (i + 1) - B.pstar (i - 1)) := by
  have hpt : ∀ i ∈ B.stepClass_bblueStep_finite.toFinset,
      -(eps B.k ^ ((-1 : ℝ) / 2) * B.alpha B.hprime711) ≤ B.pstar (i + 1) - B.pstar (i - 1) := by
    intro i hi
    rw [Set.Finite.mem_toFinset] at hi
    exact B.x711_pointwise_B hi bigY65B big711
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum
  exact hsum

/-- **`B`**: `-alpha 1·k ≤ ∑i∈Step_class{bblue_step}, pstar(Suc i) -
pstar(i-1)`. Lean counterpart of Isabelle's local fact `B`
(`Bounding_X.thy` lines 1202–1261). -/
theorem x711_B_bound (hbig41 : BigBlue41 B.μ B.l)
    (big34 : 2 * eps B.k ^ ((-1 : ℝ) / 2) * (B.k : ℝ) ^ ((3 : ℝ) / 4) ≤ (B.k : ℝ))
    (bigY65B : BigY65Bblue B.l) (big711 : BigX711Ineq B.k) :
    -B.alpha 1 * B.k ≤
      ∑ i ∈ B.stepClass_bblueStep_finite.toFinset, (B.pstar (i + 1) - B.pstar (i - 1)) := by
  have halpha1nn : 0 ≤ B.alpha 1 := B.alpha_nonneg 1
  have hstep1 : -B.alpha 1 * B.k ≤ -2 * eps B.k ^ ((-1 : ℝ) / 2) * B.alpha 1 *
      (B.k : ℝ) ^ ((3 : ℝ) / 4) := by
    nlinarith [big34, halpha1nn]
  have hcardB_le_l34 : ((B.stepClass_bblueStep_finite.toFinset.card : ℝ)) ≤
      (B.l : ℝ) ^ ((3 : ℝ) / 4) := by
    have h := B.bblue_step_limit hbig41
    have hcardeq : (B.StepClass {StepKind.bblueStep}).ncard =
        B.stepClass_bblueStep_finite.toFinset.card :=
      Set.ncard_eq_toFinset_card _ B.stepClass_bblueStep_finite
    rwa [hcardeq] at h
  have hlk : (B.l : ℝ) ≤ B.k := by exact_mod_cast B.l_le_k
  have hcardB_le_k34 : ((B.stepClass_bblueStep_finite.toFinset.card : ℝ)) ≤
      (B.k : ℝ) ^ ((3 : ℝ) / 4) := by
    refine le_trans hcardB_le_l34 ?_
    exact Real.rpow_le_rpow (by exact_mod_cast Nat.zero_le B.l) hlk (by norm_num)
  have halphah'_le := B.alpha_hprime711_le big711
  have halphah'nn : 0 ≤ B.alpha B.hprime711 := B.alpha_nonneg _
  have hcardBnn : (0 : ℝ) ≤ (B.stepClass_bblueStep_finite.toFinset.card : ℝ) := Nat.cast_nonneg _
  have hepsinvhalf_nn : (0 : ℝ) ≤ eps B.k ^ ((-1 : ℝ) / 2) := Real.rpow_nonneg (eps_nonneg B.k) _
  have hprod : B.alpha B.hprime711 * (B.stepClass_bblueStep_finite.toFinset.card : ℝ) ≤
      2 * B.alpha 1 * (B.k : ℝ) ^ ((3 : ℝ) / 4) :=
    mul_le_mul halphah'_le hcardB_le_k34 hcardBnn (by nlinarith [halpha1nn])
  have hstep2 : -2 * eps B.k ^ ((-1 : ℝ) / 2) * B.alpha 1 * (B.k : ℝ) ^ ((3 : ℝ) / 4) ≤
      -(eps B.k ^ ((-1 : ℝ) / 2) * B.alpha B.hprime711) *
          (B.stepClass_bblueStep_finite.toFinset.card : ℝ) := by
    nlinarith [hprod, hepsinvhalf_nn]
  have hstep3 := B.x711_B_sum bigY65B big711
  linarith [hstep1, hstep2, hstep3]

end Book

end CGMS

end X711BblueBound

/-!
### `X_7_11`'s `C`-refined pointwise bound (`§`)

Lean counterpart of the `sum_mono` block inside Isabelle's `X_7_11` (`Bounding_X.thy`
lines 1263–1278): `ε^(-1/4)·alpha 1·card((R∪S)∩C) ≤ ∑i∈R∪S, pstar i - pstar(i-1)`.
-/

section X711Pointwise

namespace CGMS

namespace Book

variable (B : Book)

/-- **`pstar` is monotone across a `dreg` step**: `pstar(i-1) ≤ pstar
i` whenever `i` is a red/big-blue/density-boost step. -/
theorem x711_pstar_mono {i : ℕ}
    (hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep}) :
    B.pstar (i - 1) ≤ B.pstar i := by
  have hiodd : ¬ Even i := B.step_odd hiRBS
  have hipos : 0 < i := by
    rcases i with _ | n
    · exact absurd (by decide : Even 0) hiodd
    · exact Nat.succ_pos n
  have hieq : i - 1 + 1 = i := by omega
  have him1RBS : (i - 1 + 1) ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := by
    rw [hieq]; exact hiRBS
  have him1 : (i - 1) ∈ B.StepClass {StepKind.dregStep} := B.dreg_before_step him1RBS
  have hmono := B.y_6_4_degreeReg him1
  rw [hieq] at hmono
  simp only [Book.pstar]
  exact min_le_min hmono (le_refl B.qstar)

/-- **Pointwise bound at `i ∈ C`**: `ε^(-1/4)·alpha 1 ≤ pstar i -
pstar(i-1)`. Lean counterpart of the inner case of Isabelle's local
`sum_mono` block (`Bounding_X.thy` lines 1275–1276). -/
theorem x711_pointwise_C {i : ℕ} (hiC : B.CProp711 i) :
    eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 ≤ B.pstar i - B.pstar (i - 1) := by
  obtain ⟨hC1, hC2⟩ := hiC
  have hqstar_ge : B.pseq (i - 1) + eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 ≤ B.qstar := by
    rw [Book.qstar]; linarith [hC2]
  simp only [Book.pstar]
  rcases le_total (B.pseq i) B.qstar with h | h <;> rcases le_total (B.pseq (i - 1)) B.qstar with h'
      | h' <;>
    simp only [min_eq_left, min_eq_right, h, h'] <;> linarith [hC1, hqstar_ge]

open Classical in
/-- **`if`-form pointwise bound**: `(if i∈C then ε^(-1/4)·alpha 1 else
0) ≤ pstar i - pstar(i-1)`, for `i` a red/big-blue/density-boost step.
-/
theorem x711_pointwise_ite {i : ℕ}
    (hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep}) :
    (if B.CProp711 i then eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 else 0) ≤ B.pstar i -
        B.pstar (i - 1) := by
  by_cases hC : B.CProp711 i
  · rw [ite_eq_left hC]; exact B.x711_pointwise_C hC
  · rw [ite_eq_right hC]; linarith [B.x711_pstar_mono hiRBS]

open Classical in
/-- **`§`**: `ε^(-1/4)·alpha 1·card((R∪S)∩C) ≤ ∑i∈R∪S, pstar i -
pstar(i-1)`. Lean counterpart of Isabelle's local fact `§`
(`Bounding_X.thy` lines 1263–1278). -/
theorem x711_C_sum :
    eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 *
        (((B.redSteps B.haltedPoint ∪ B.stepClass_dboostStep_finite.toFinset).filter
          (fun i => B.CProp711 i)).card : ℝ) ≤
      ∑ i ∈ B.redSteps B.haltedPoint ∪ B.stepClass_dboostStep_finite.toFinset,
        (B.pstar i - B.pstar (i - 1)) := by
  set Rfs := B.redSteps B.haltedPoint with hRfsdef
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  have hRmem : ∀ i, i ∈ Rfs ↔ i ∈ B.StepClass {StepKind.redStep} := by
    intro i; rw [hRfsdef, B.stepClass_redStep_eq, Finset.mem_coe]
  have hSmem : ∀ i, i ∈ Sfs ↔ i ∈ B.StepClass {StepKind.dboostStep} := by
    intro i; rw [hSfsdef, Set.Finite.mem_toFinset]
  have hpt : ∀ i ∈ Rfs ∪ Sfs,
      (if B.CProp711 i then eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 else 0) ≤
        B.pstar i - B.pstar (i - 1) := by
    intro i hi
    rw [Finset.mem_union] at hi
    have hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := by
      rcases hi with hi | hi
      · exact B.mem_stepClass_iff.mpr (Or.inl (B.mem_stepClass_iff.mp ((hRmem i).mp hi)))
      · exact B.mem_stepClass_iff.mpr (Or.inr (Or.inr (B.mem_stepClass_iff.mp ((hSmem i).mp hi))))
    exact B.x711_pointwise_ite hiRBS
  have hsum := Finset.sum_le_sum hpt
  have heq : ∑ i ∈ Rfs ∪ Sfs, (if B.CProp711 i then eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 else 0) =
      eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 * ((Rfs ∪ Sfs).filter (fun i => B.CProp711 i)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [heq] at hsum
  exact hsum

end Book

end CGMS

end X711Pointwise

/-!
### `X_7_11`'s `R∪S` sum bound (`RS_half`)

Lean counterpart of the `R`/`S` block inside Isabelle's `X_7_11` (`Bounding_X.thy`
lines 1164–1198): `-2·alpha 1·k ≤ ∑i∈Step_class{red_step}∪Step_class{dboost_step},
pstar(Suc i) - pstar i`.
-/

section X711RSBound

namespace CGMS

namespace Book

variable (B : Book)

/-- **Pointwise bound at `i ∈ Step_class{red_step}`**: `-alpha(hgt
qstar + 2) ≤ pstar(i+1) - pstar i`. Lean counterpart of the inner
`sum_mono` case block inside Isabelle's `X_7_11` (`Bounding_X.thy`
lines 1173–1190). -/
theorem x711_pointwise_R {i : ℕ} (hiR : i ∈ B.StepClass {StepKind.redStep}) (hk16 : 16 ≤
    B.k) :
    -B.alpha (B.hgt B.qstar + 2) ≤ B.pstar (i + 1) - B.pstar i := by
  simp only [Book.pstar]
  by_cases hcase : B.hgt B.qstar + 2 < B.hgt (B.pseq i)
  · have hred := B.hgt_succ_ge_of_redStep hiR hk16
    have hgt_gt : B.hgt B.qstar < B.hgt (B.pseq (i + 1)) := by omega
    have hgt_gt2 : B.hgt B.qstar < B.hgt (B.pseq i) := by omega
    have h1 : B.qstar < B.pseq (i + 1) := B.lt_of_hgt_lt_hgt hgt_gt
    have h2 : B.qstar < B.pseq i := B.lt_of_hgt_lt_hgt hgt_gt2
    rw [min_eq_right h1.le, min_eq_right h2.le]
    simp [B.alpha_nonneg]
  · push Not at hcase
    have hy64 := B.pseq_succ_ge_of_redStep hiR
    have halpha_mono : B.alpha (B.hgt (B.pseq i)) ≤ B.alpha (B.hgt B.qstar + 2) :=
      B.alpha_mono hcase (B.hgt_pos _)
    have hb : B.pseq i - B.alpha (B.hgt B.qstar + 2) ≤ B.pseq (i + 1) := by
      linarith [hy64, halpha_mono]
    exact min_sub_min_ge_neg (B.alpha_nonneg _) hb

/-- **`R`-sum bound**: `-alpha(hgt qstar+2)·card R ≤ ∑i∈R, pstar
(i+1) - pstar i`. -/
theorem x711_R_sum (hk16 : 16 ≤ B.k) :
    -B.alpha (B.hgt B.qstar + 2) * (B.redSteps B.haltedPoint).card ≤
      ∑ i ∈ B.redSteps B.haltedPoint, (B.pstar (i + 1) - B.pstar i) := by
  have hRmem : ∀ i, i ∈ B.redSteps B.haltedPoint ↔ i ∈ B.StepClass {StepKind.redStep} := by
    intro i; rw [B.stepClass_redStep_eq, Finset.mem_coe]
  have hpt : ∀ i ∈ B.redSteps B.haltedPoint, -B.alpha (B.hgt B.qstar + 2) ≤
      B.pstar (i + 1) - B.pstar i := by
    intro i hi
    exact B.x711_pointwise_R ((hRmem i).mp hi) hk16
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum
  exact hsum

/-- **`S`-sum bound**: `0 ≤ ∑i∈S, pstar(i+1) - pstar i`. Lean
counterpart of the `R53`-based argument at `Bounding_X.thy` line 1195.
-/
theorem x711_S_sum (big : BigRed53 B.μ B.l) :
    (0 : ℝ) ≤ ∑ i ∈ B.stepClass_dboostStep_finite.toFinset, (B.pstar (i + 1) - B.pstar i) := by
  apply Finset.sum_nonneg
  intro i hi
  rw [Set.Finite.mem_toFinset] at hi
  have hmono := (B.pseq_le_succ_and_beta_ge_of_dboostStep hi big).1
  simp only [Book.pstar]
  have := min_le_min hmono (le_refl B.qstar)
  linarith [this]

/-- **`RS_half`**: `-2·alpha 1·k ≤ ∑i∈R∪S, pstar(i+1) - pstar i`. Lean
counterpart of Isabelle's local fact `RS_half` (`Bounding_X.thy` lines
1166–1198). -/
theorem x711_RS_half (hk16 : 16 ≤ B.k) (big : BigRed53 B.μ B.l) (big711 : BigX711Ineq B.k) :
    -2 * B.alpha 1 * B.k ≤
      ∑ i ∈ B.redSteps B.haltedPoint ∪ B.stepClass_dboostStep_finite.toFinset,
        (B.pstar (i + 1) - B.pstar i) := by
  have h2alpha := big711.2.2.1
  have hRS_sum := Finset.sum_union (f := fun i => B.pstar (i + 1) - B.pstar i) B.x75_disjoint_R_S
  have hR := B.x711_R_sum hk16
  have hS := B.x711_S_sum big
  -- `(1+ε)·(1+ε)^hgt qstar ≤ 2`, hence `-2·alpha 1·k ≤ -alpha(hgt qstar+2)·card R`.
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hcombined : (1 + eps B.k) * (1 + eps B.k) ^ B.hgt B.qstar ≤ 2 := by
    have hpow : (1 + eps B.k) ^ (B.hgt B.qstar : ℝ) ≤
        (1 + eps B.k) ^ ((2 : ℝ) * eps B.k ^ ((-1 : ℝ) / 4)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (B.hgt_qstar_le big711)
    rw [Real.rpow_natCast] at hpow
    have := mul_le_mul_of_nonneg_left hpow (by linarith : (0 : ℝ) ≤ 1 + eps B.k)
    linarith
  have hRcardR : ((B.redSteps B.haltedPoint).card : ℝ) ≤ (B.k : ℝ) := by
    have h := B.red_step_limit
    rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
    exact_mod_cast h.le
  have halpha_eq : B.alpha (B.hgt B.qstar + 2) =
      eps B.k * (1 + eps B.k) ^ (B.hgt B.qstar + 1) / B.k := by
    simpa using B.alpha_eq (h := B.hgt B.qstar + 2) (by omega)
  have hkey : eps B.k * (1 + eps B.k) ^ (B.hgt B.qstar + 1) / (B.k : ℝ) *
      (B.redSteps B.haltedPoint).card ≤ 2 * eps B.k := by
    rw [pow_succ', div_mul_eq_mul_div, div_le_iff₀ hkpos]
    have h1 := mul_le_mul hcombined hRcardR (Nat.cast_nonneg _) (by norm_num)
    nlinarith [h1, hepspos.le]
  have hchain : -2 * B.alpha 1 * B.k ≤
      -B.alpha (B.hgt B.qstar + 2) * (B.redSteps B.haltedPoint).card := by
    rw [halpha_eq, B.alpha_one_eq, show -2 * (eps B.k / (B.k : ℝ)) * (B.k : ℝ) = -2 * eps B.k by
      field_simp]
    linarith [hkey]
  linarith [hRS_sum, hR, hS, hchain]

end Book

end CGMS

end X711RSBound

/-!
### `X_7_11` (Lemma 7.11)

Lean counterpart of Isabelle's `X_7_11` (`Bounding_X.thy` lines 1117–1322), Lemma 7.11:
`card((Step_class{red_step}∪Step_class{dboost_step}) ∩ C) ≤ 4·ε^(1/4)·k`, where
`C := {i | pseq i ≥ pseq(i-1) + ε^(-1/4)·alpha 1 ∧ pseq(i-1) ≤ p0}`. The proof combines
`x711_C_sum` (the `C`-refined pointwise bound), `x711_RS_half` (the `R∪S` sum bound) and
`x711_B_bound` (the big-blue-step sum bound) via the `psplit` telescoping identity and the
odd-index partition `x75_partition_union`, then telescopes the resulting full sum via
`sum_odds_even`/`sum_odds_odd` down to `pstar halted_point - pstar 0`.
-/

section X711

namespace CGMS

namespace Book

variable (B : Book)

open Classical in
/-- **`X_7_11`**: `card((Step_class{red_step}∪Step_class{dboost_step}) ∩ C) ≤ 4·ε^(1/4)·k`,
where `C := {i | pseq i ≥ pseq(i-1) + ε^(-1/4)·alpha 1 ∧ pseq(i-1) ≤ p0}`. Lean counterpart of
Isabelle's `X_7_11` (`Bounding_X.thy` lines 1117–1322), Lemma 7.11. -/
theorem card_steps_inter_pseqJump_le (big : BigX711 B.μ B.l) :
    (((B.redSteps B.haltedPoint ∪ B.stepClass_dboostStep_finite.toFinset).filter
        (fun i => B.CProp711 i)).card : ℝ) ≤ 4 * eps B.k ^ ((1 : ℝ) / 4) * B.k := by
  classical
  obtain ⟨big75, bigR53, bigY65B, bigineqs⟩ := big
  have big711k : BigX711Ineq B.k := bigineqs B.k B.l_le_k
  have hbig41 : BigBlue41 B.μ B.l := big75.1
  have hk16 : 16 ≤ B.k := (big75.2.2.2 B.k B.l_le_k).2.1
  have big34 := big711k.2.1
  set Rfs := B.redSteps B.haltedPoint with hRfsdef
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set Bfs := B.stepClass_bblueStep_finite.toFinset with hBfsdef
  set Cfs := (Rfs ∪ Sfs).filter (fun i => B.CProp711 i) with hCfsdef
  -- `psplit`: `pstar(Suc i) - pstar(i-1) = (pstar(Suc i)-pstar i) + (pstar i-pstar(i-1))`.
  have hRS_C := B.x711_C_sum
  have hRS_half := B.x711_RS_half hk16 bigR53 big711k
  have hRS_split : ∑ i ∈ Rfs ∪ Sfs, (B.pstar (i + 1) - B.pstar (i - 1)) =
      (∑ i ∈ Rfs ∪ Sfs, (B.pstar (i + 1) - B.pstar i)) +
        ∑ i ∈ Rfs ∪ Sfs, (B.pstar i - B.pstar (i - 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hRS : eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 * Cfs.card + (-2 * B.alpha 1 * B.k) ≤
      ∑ i ∈ Rfs ∪ Sfs, (B.pstar (i + 1) - B.pstar (i - 1)) := by
    rw [hRS_split]
    rw [← hRfsdef, ← hSfsdef] at hRS_C hRS_half
    rw [← hCfsdef] at hRS_C
    linarith [hRS_C, hRS_half]
  -- Combine with the big-blue-step bound `B`.
  have hB := B.x711_B_bound hbig41 big34 bigY65B big711k
  rw [← hBfsdef] at hB
  have hmeq : Bfs ∪ (Rfs ∪ Sfs) = (Finset.range B.haltedPoint).filter (fun i => ¬ Even i) := by
    rw [hBfsdef, hRfsdef, hSfsdef]; exact B.x75_partition_union
  have hdisjBRS : Disjoint Bfs (Rfs ∪ Sfs) := by
    rw [hBfsdef, hRfsdef, hSfsdef]; exact B.x75_disjoint_B_RS
  have hOdd_split : ∑ i ∈ (Finset.range B.haltedPoint).filter (fun i => ¬ Even i),
      (B.pstar (i + 1) - B.pstar (i - 1)) =
      (∑ i ∈ Bfs, (B.pstar (i + 1) - B.pstar (i - 1))) +
        ∑ i ∈ Rfs ∪ Sfs, (B.pstar (i + 1) - B.pstar (i - 1)) := by
    rw [← hmeq]; exact Finset.sum_union hdisjBRS
  have hfull : eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 * Cfs.card + (-2 * B.alpha 1 * B.k) +
      (-B.alpha 1 * B.k) ≤
      ∑ i ∈ (Finset.range B.haltedPoint).filter (fun i => ¬ Even i),
        (B.pstar (i + 1) - B.pstar (i - 1)) := by
    rw [hOdd_split]; linarith [hRS, hB]
  -- Telescope the full odd-index sum down to `pstar halted_point - pstar 0`.
  have htel : ∑ i ∈ (Finset.range B.haltedPoint).filter (fun i => ¬ Even i),
      (B.pstar (i + 1) - B.pstar (i - 1)) ≤ B.pstar B.haltedPoint - B.pstar 0 := by
    rcases Nat.even_or_odd B.haltedPoint with heven | hodd
    · rw [sum_odds_even B.pstar heven]
    · have hpos := hodd.pos
      have hnotH : B.haltedPoint - 1 ∉ B.StepClass {StepKind.halted} := by
        rw [B.haltedPoint_minimal]; omega
      have hnt : ¬ B.TerminationCondition (B.xSeq (B.haltedPoint - 1)) (B.ySeq (B.haltedPoint - 1))
          := by
        rw [← B.stepperKind_eq_halted_iff]
        exact (B.mem_stepClass_singleton_iff .halted _).not.mp hnotH
      have heven' : Even (B.haltedPoint - 1) := by
        rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
      have hmono := B.y_6_4_degreeReg ((B.mem_stepClass_singleton_iff .dregStep _).mpr
        ((B.stepperKind_eq_dregStep_iff _).mpr ⟨hnt, heven'⟩))
      rw [show B.haltedPoint - 1 + 1 = B.haltedPoint by omega] at hmono
      have hmono' : B.pstar (B.haltedPoint - 1) ≤ B.pstar B.haltedPoint := by
        simp only [Book.pstar]; exact min_le_min hmono (le_refl B.qstar)
      rw [sum_odds_odd B.pstar hodd]
      linarith
  -- `pstar halted_point - pstar 0 ≤ alpha 1 · ε^(-1/4) ≤ alpha 1 · k`.
  have halpha1nn : 0 ≤ B.alpha 1 := B.alpha_nonneg 1
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hepsinv_pos : 0 < eps B.k ^ ((-1 : ℝ) / 4) := Real.rpow_pos_of_pos hepspos _
  have hp0eq : B.pstar 0 = B.p0 := by
    simp only [Book.pstar, B.pseq_zero]
    rw [min_eq_left]
    rw [Book.qstar]
    nlinarith [mul_nonneg hepsinv_pos.le halpha1nn]
  have hdiff_le : B.pstar B.haltedPoint - B.pstar 0 ≤ eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 := by
    have := min_le_right (B.pseq B.haltedPoint) B.qstar
    rw [hp0eq, show eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 = B.qstar - B.p0 by rw [Book.qstar]; ring]
    simpa only [Book.pstar] using sub_le_sub_right this B.p0
  have hepsinv_le_k : eps B.k ^ ((-1 : ℝ) / 4) ≤ (B.k : ℝ) := by
    have hepseq : eps B.k ^ ((-1 : ℝ) / 4) = (B.k : ℝ) ^ ((1 : ℝ) / 16) := by
      unfold eps
      rw [← Real.rpow_mul (by exact_mod_cast Nat.zero_le B.k)]
      norm_num
    rw [hepseq]
    calc (B.k : ℝ) ^ ((1 : ℝ) / 16) ≤ (B.k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr B.toNoCliques.k_pos.ne')
            (by norm_num)
      _ = (B.k : ℝ) := Real.rpow_one _
  have hqstar_diff_le_k : B.pstar B.haltedPoint - B.pstar 0 ≤ B.alpha 1 * B.k := by
    nlinarith [hdiff_le, mul_le_mul_of_nonneg_left hepsinv_le_k halpha1nn]
  -- Final algebra: cancel `alpha 1`, then multiply by `ε^(1/4)`.
  have hchain : (eps B.k ^ ((-1 : ℝ) / 4) * Cfs.card) * B.alpha 1 ≤ (4 * B.k) * B.alpha 1 := by
    linarith [hfull, htel, hqstar_diff_le_k]
  have hchain2 := le_of_mul_le_mul_right hchain (B.alpha_pos (by norm_num))
  have hepsinv : eps B.k ^ ((-1 : ℝ) / 4) * eps B.k ^ ((1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add hepspos]; norm_num
  have hstep2 := mul_le_mul_of_nonneg_left hchain2 (Real.rpow_nonneg hepspos.le ((1 : ℝ) / 4))
  rw [← mul_assoc, mul_comm (eps B.k ^ ((1 : ℝ) / 4)), hepsinv, one_mul] at hstep2
  rw [hCfsdef] at hstep2
  linarith

end Book

end CGMS

end X711

/-!
### `X_7_7` (Observation 7.7)

Lean counterpart of Isabelle's `X_7_7` (`Bounding_X.thy` lines 777–836): at a degree-regularisation
step `i`, `pseq(i+1) - pseq i ≥ card(Xseq i\Xseq(i+1))/card(Xseq(i+1)) · q` and
`card(Xseq(i+1)) > 0`, where `q := ε^(-1/2)·alpha(hgt(pseq i))`.
-/

section X77

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`X_7_7`**: at a degree-regularisation step `i`, `pseq(i+1) -
pseq i ≥ card(Xseq i\Xseq(i+1))/card(Xseq(i+1)) · q` and `card(Xseq
(i+1)) > 0`, where `q := ε^(-1/2)·alpha(hgt(pseq i))`. Lean
counterpart of Isabelle's `X_7_7` (`Bounding_X.thy` lines 777–836). -/
theorem pseq_succ_sub_ge_of_dregStep {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dregStep}) :
    B.pseq (i + 1) - B.pseq i ≥
        ((B.xSeq i \ B.xSeq (i + 1)).card : ℝ) / (B.xSeq (i + 1)).card *
          (eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt (B.pseq i))) ∧
      0 < (B.xSeq (i + 1)).card := by
  classical
  obtain ⟨hnt, heven⟩ := (B.stepperKind_eq_dregStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .dregStep i).mp hi)
  set X := B.xSeq i with hXdef
  set Y := B.ySeq i with hYdef
  set p := B.pseq i with hpdef
  set q := eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt p) with hqdef
  -- `xSeq(i+1) = X_degree_reg X Y`, `Yseq(i+1) = Y`.
  have hXsucc : B.xSeq (i + 1) = B.xDegreeReg X Y := by
    change (B.stepper (i + 1)).1 = B.xDegreeReg (B.stepper i).1 (B.stepper i).2.1
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · unfold degreeReg
      rfl
  have hYsucc : B.ySeq (i + 1) = Y := by
    change (B.stepper (i + 1)).2.1 = (B.stepper i).2.1
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · unfold degreeReg
      rfl
  have hpeq : p = genDensity B.Red X Y := rfl
  have hXDReq : B.xSeq (i + 1) = X.filter (fun x => B.RedDense Y p x) := by
    rw [hXsucc]; unfold xDegreeReg; rw [← hpeq]
  have hXdiff_eq : X \ B.xSeq (i + 1) = X.filter (fun x => ¬ B.RedDense Y p x) := by
    rw [hXDReq]; exact (Finset.filter_not _ _).symm
  have hXn1sub : B.xSeq (i + 1) ⊆ X := by rw [hXDReq]; exact Finset.filter_subset _ X
  -- Positivity facts.
  have hnotHalted : i ∉ B.StepClass {StepKind.halted} :=
    (B.mem_stepClass_singleton_iff .halted i).not.mpr (by
      rw [(B.stepperKind_eq_halted_iff i)]; exact hnt)
  have hXpos : 0 < X.card := by
    rw [TerminationCondition, not_or, not_le] at hnt
    exact lt_of_le_of_lt (Nat.zero_le _) hnt.1
  have hYpos : 0 < Y.card := B.ySeq_pos_of_not_halted hnotHalted
  have hXcardR : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast hXpos
  have hYcardR : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYpos
  have hqpos : 0 < q := by
    rw [hqdef]
    exact mul_pos (Real.rpow_pos_of_pos (eps_pos B.toNoCliques.k_pos) _) (B.alpha_pos (B.hgt_pos p))
  have hedgeXY : p * ((X.card : ℝ) * (Y.card : ℝ)) = (edgeCard B.Red X Y : ℝ) := by
    rw [hpeq]; unfold genDensity; exact div_mul_cancel₀ _ (by positivity)
  -- Case split on whether degree regularisation actually removed any vertex.
  rcases (X \ B.xSeq (i + 1)).eq_empty_or_nonempty with hDe | hDne
  · have hXeq : B.xSeq (i + 1) = X :=
      Finset.Subset.antisymm hXn1sub (Finset.sdiff_eq_empty_iff_subset.mp hDe)
    refine ⟨?_, hXeq ▸ hXpos⟩
    rw [hDe, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
    linarith [B.y_6_4_degreeReg hi]
  · -- `D := X \ Xseq(i+1)` is nonempty: apply the sharp edge-count bound.
    have hDnred : ∀ x ∈ X \ B.xSeq (i + 1), ¬ B.RedDense Y p x := fun x hx => by
      rw [hXdiff_eq, Finset.mem_filter] at hx
      exact hx.2
    have hA := B.edgeCard_lt_sharp_of_forall_not_redDense p hDne hDnred
    rw [← hqdef] at hA
    have hXn1pos : 0 < (B.xSeq (i + 1)).card := by
      refine Nat.pos_of_ne_zero fun hc => ?_
      have hDeqX : X \ B.xSeq (i + 1) = X := by rw [Finset.card_eq_zero.mp hc]; simp
      rw [hDeqX] at hA
      nlinarith [hA, hedgeXY, mul_pos (mul_pos hqpos hXcardR) hYcardR]
    have hXn1cardR : (0 : ℝ) < (B.xSeq (i + 1)).card := by exact_mod_cast hXn1pos
    -- `edgeCard Red D Y = edgeCard Red X Y - edgeCard Red Xseq(i+1) Y`.
    have hEsubR : (edgeCard B.Red (X \ B.xSeq (i + 1)) Y : ℝ) =
        (edgeCard B.Red X Y : ℝ) - (edgeCard B.Red (B.xSeq (i + 1)) Y : ℝ) := by
      rw [edgeCard_sdiff_left B.Red hXn1sub Y]
      exact Nat.cast_sub (edgeCard_mono_left B.Red hXn1sub Y)
    have hcardsum : (X.card : ℝ) = (B.xSeq (i + 1)).card + (X \ B.xSeq (i + 1)).card := by
      have := Finset.card_sdiff_add_card_eq_card hXn1sub
      exact_mod_cast this.symm.trans (add_comm _ _)
    -- The main bound: `edgeCard Red Xseq(i+1) Y ≥ p·|Xseq(i+1)|·|Y| + |D|·q·|Y|`.
    have hmainbound : (edgeCard B.Red (B.xSeq (i + 1)) Y : ℝ) ≥
        p * (B.xSeq (i + 1)).card * Y.card + (X \ B.xSeq (i + 1)).card * q * Y.card := by
      have hDcardR : (0 : ℝ) ≤ ((X \ B.xSeq (i + 1)).card : ℝ) := Nat.cast_nonneg _
      nlinarith [hA, hEsubR, hedgeXY, hcardsum]
    have hedgeXn1 : B.pseq (i + 1) * ((B.xSeq (i + 1)).card * (Y.card : ℝ)) =
        (edgeCard B.Red (B.xSeq (i + 1)) Y : ℝ) := by
      change genDensity B.Red (B.xSeq (i + 1)) (B.ySeq (i + 1)) * _ = _
      rw [hYsucc]; unfold genDensity; exact div_mul_cancel₀ _ (by positivity)
    have hfinal_cancel : (B.pseq (i + 1) - p) * (B.xSeq (i + 1)).card ≥
        (X \ B.xSeq (i + 1)).card * q := by
      refine le_of_mul_le_mul_right (a := (Y.card : ℝ)) ?_ hYcardR
      nlinarith [hedgeXn1, hmainbound]
    refine ⟨?_, hXn1pos⟩
    rw [ge_iff_le, div_mul_eq_mul_div, div_le_iff₀ hXn1cardR]
    nlinarith [hfinal_cancel]

end Book

end CGMS

end X77

/-!
### `Big_X_7_9`, `X_7_9`

Lean counterpart of Isabelle's `Big_X_7_9`/`X_7_9` (`Bounding_X.thy` lines 894–971): at a
degree-regularisation step `i` with `pseq i ≥ p0` and `hgt(pseq(i+1)) ≤ hgt(pseq i) + ε^(-1/4)`,
`card(Xseq(i+1)) ≥ (1-2ε^(1/4))·card(Xseq i)`. The size condition is a
hypothesis here; Isabelle's `Big_X_7_9` (that it holds eventually) is `CGMS.eventually_x79` in
`CGMS/Main/SizeConditions.lean`. Isabelle's `one_plus_powr_le` is not needed by this proof.
-/

section X79

namespace CGMS

open SimpleGraph

/-- **`Big_X_7_9 k`**: the size threshold `X_7_9` needs. Lean
counterpart of Isabelle's `Big_X_7_9` (`Bounding_X.thy` lines
895–896). -/
@[expose] def BigX79 (k : ℕ) : Prop :=
  ((1 + eps k) ^ (eps k ^ ((-1 : ℝ) / 4) + 1) - 1) / eps k ≤ 2 * eps k ^ ((-1 : ℝ) / 4) ∧
    2 ≤ k ∧ 2 / (k : ℝ) ^ 2 ≤ eps k ^ ((1 : ℝ) / 2) / k

namespace Book

variable (B : Book)

/-- **`X_7_9`**: at a degree-regularisation step `i` with `pseq i ≥
p0` and `hgt(pseq(i+1)) ≤ hgt(pseq i) + ε^(-1/4)`, `card(Xseq(i+1)) ≥
(1-2ε^(1/4))·card(Xseq i)`. Lean counterpart of Isabelle's `X_7_9`
(`Bounding_X.thy` lines 923–971). -/
theorem card_xSeq_succ_ge_of_dregStep (big : BigX79 B.k) {i : ℕ} (hi : i ∈ B.StepClass
    {StepKind.dregStep})
    (hp0 : B.pseq i ≥ B.p0)
    (hgt : (B.hgt (B.pseq (i + 1)) : ℝ) ≤ (B.hgt (B.pseq i) : ℝ) + eps B.k ^ ((-1 : ℝ) / 4)) :
    ((B.xSeq (i + 1)).card : ℝ) ≥ (1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) * (B.xSeq i).card := by
  obtain ⟨hbig1, hk2, hqge0⟩ := big
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  set X := B.xSeq i with hXdef
  set n0 := B.hgt (B.pseq i) with hn0def
  set n1 := B.hgt (B.pseq (i + 1)) with hn1def
  set q := eps B.k ^ ((-1 : ℝ) / 2) * B.alpha n0 with hqdef
  have hn0pos : 0 < n0 := B.hgt_pos (B.pseq i)
  have hXsub : B.xSeq (i + 1) ⊆ X := B.xSeq_subset_succ i
  have hXcard_le : (B.xSeq (i + 1)).card ≤ X.card := Finset.card_le_card hXsub
  have h77 := B.pseq_succ_sub_ge_of_dregStep hi
  rw [← hXdef, ← hn0def] at h77
  obtain ⟨h77bound, hXn1pos⟩ := h77
  have hXn1cardR : (0 : ℝ) < (B.xSeq (i + 1)).card := by exact_mod_cast hXn1pos
  -- `hp i ≤ hp(i+1)`.
  have hn0len1 : n0 ≤ n1 := B.y_6_5_degreeReg hi
  -- `pseq(i+1) ≤ qfun(n1)` and `qfun(n0-1) ≤ pseq i`.
  have hA : B.pseq (i + 1) ≤ B.qfun n1 := B.hgt_le_qfun_hgt (B.pseq (i + 1))
  have hBfact : B.qfun (n0 - 1) ≤ B.pseq i := by
    by_cases hn0eq1 : n0 = 1
    · rw [hn0eq1]; simpa using hp0
    · have hn0ge2 : 2 ≤ n0 := by omega
      have hlt : n0 - 1 < n0 := by omega
      exact (B.qfun_lt_of_lt_hgt (by omega) (hn0def ▸ hlt)).le
  -- `pseq(i+1) - pseq i ≤ qfun n1 - qfun(n0-1)`.
  have hdiff_le : B.pseq (i + 1) - B.pseq i ≤ B.qfun n1 - B.qfun (n0 - 1) := by
    linarith [hA, hBfact]
  -- Rewrite `qfun n1 - qfun(n0-1)` algebraically, and bound the resulting `(1+ε)`-power.
  set m := 1 + n1 - n0 with hmdef
  have hm_eq : n1 = (n0 - 1) + m := by omega
  have hqfun_diff : B.qfun n1 - B.qfun (n0 - 1) =
      (1 + eps B.k) ^ (n0 - 1) * ((1 + eps B.k) ^ m - 1) / B.k := by
    unfold qfun qfunBase
    conv_lhs => rw [hm_eq]
    rw [pow_add]
    ring
  have e34 : eps B.k ^ ((-1 : ℝ) / 4) * eps B.k = eps B.k ^ ((3 : ℝ) / 4) := by
    nth_rewrite 2 [← Real.rpow_one (eps B.k)]
    rw [← Real.rpow_add hepspos]
    norm_num
  have hpow_bound : (1 + eps B.k) ^ m ≤ 1 + 2 * eps B.k ^ ((3 : ℝ) / 4) := by
    have hcastexp : (m : ℝ) ≤ eps B.k ^ ((-1 : ℝ) / 4) + 1 := by
      have hmnat : (m : ℝ) = 1 + n1 - n0 := by
        rw [hmdef]; exact_mod_cast Nat.cast_sub (by omega : n0 ≤ 1 + n1)
      linarith
    calc (1 + eps B.k) ^ m = (1 + eps B.k) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (1 + eps B.k) ^ (eps B.k ^ ((-1 : ℝ) / 4) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [eps_nonneg B.k]) hcastexp
      _ ≤ 1 + 2 * eps B.k ^ ((3 : ℝ) / 4) := by
          have h := (div_le_iff₀ hepspos).mp hbig1
          nlinarith [h, e34]
  -- `alpha n0 = ε·(1+ε)^(n0-1)/k`, so the bound below is `2ε^(-1/4)·alpha n0`.
  have h29 : ((X \ B.xSeq (i + 1)).card : ℝ) / (B.xSeq (i + 1)).card * q ≤
      2 * eps B.k ^ ((-1 : ℝ) / 4) * B.alpha n0 :=
    calc _ ≤ B.pseq (i + 1) - B.pseq i := h77bound
      _ ≤ B.qfun n1 - B.qfun (n0 - 1) := by linarith
      _ = (1 + eps B.k) ^ (n0 - 1) * ((1 + eps B.k) ^ m - 1) / B.k := hqfun_diff
      _ ≤ (1 + eps B.k) ^ (n0 - 1) * (2 * eps B.k ^ ((3 : ℝ) / 4)) / B.k := by
          gcongr; linarith
      _ = 2 * eps B.k ^ ((-1 : ℝ) / 4) * B.alpha n0 := by
          rw [B.alpha_eq hn0pos, ← e34]; ring
  -- Cancel `alpha n0 > 0` and simplify.
  have h30 : ((X \ B.xSeq (i + 1)).card : ℝ) / (B.xSeq (i + 1)).card * eps B.k ^ ((-1 : ℝ) / 2) ≤
      2 * eps B.k ^ ((-1 : ℝ) / 4) := by
    rw [hqdef, ← mul_assoc] at h29
    exact le_of_mul_le_mul_right h29 (B.alpha_pos hn0pos)
  have hepsinv2 : eps B.k ^ ((-1 : ℝ) / 2) * eps B.k ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hepspos]; norm_num
  have h31 : ((X \ B.xSeq (i + 1)).card : ℝ) / (B.xSeq (i + 1)).card ≤
      2 * eps B.k ^ ((1 : ℝ) / 4) :=
    calc _ = ((X \ B.xSeq (i + 1)).card : ℝ) / (B.xSeq (i + 1)).card *
          eps B.k ^ ((-1 : ℝ) / 2) * eps B.k ^ ((1 : ℝ) / 2) := by rw [mul_assoc, hepsinv2, mul_one]
      _ ≤ 2 * eps B.k ^ ((-1 : ℝ) / 4) * eps B.k ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h30 (Real.rpow_nonneg (eps_nonneg B.k) _)
      _ = 2 * eps B.k ^ ((1 : ℝ) / 4) := by
          rw [mul_assoc, ← Real.rpow_add hepspos]; norm_num
  have h32 := (div_le_iff₀ hXn1cardR).mp h31
  have h33 : ((X \ B.xSeq (i + 1)).card : ℝ) ≤ 2 * eps B.k ^ ((1 : ℝ) / 4) * X.card :=
    h32.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hXcard_le) (by positivity))
  have hDcard_eq : ((X \ B.xSeq (i + 1)).card : ℝ) = (X.card : ℝ) - (B.xSeq (i + 1)).card := by
    rw [Finset.card_sdiff_of_subset hXsub]
    exact Nat.cast_sub hXcard_le
  linarith

end Book

end CGMS

end X79
