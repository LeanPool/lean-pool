/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.BoundingX.DegreeRegularisation
public import LeanPool.CGMS.BoundingX.DensityBoost
import LeanPool.CGMS.BigBlueSteps.StepLimit
import LeanPool.CGMS.RedSteps.Neighbourhoods
import LeanPool.CGMS.ForMathlib.Combinatorics

/-!
# Bounding the size of `X`: Lemmas 7.1, 7.6, 7.8 and 7.12

This file completes the estimates on the size of `Xseq i` along the step sequence of a book `B`
and proves the main result of this part of the argument, Lemma 7.1. Lemma 7.12 bounds the number
of red and density-boost steps at which the size of `Xseq` drops by more than a factor
`1 - 2ε^(1/4)`, by combining Lemmas 7.10, 7.11 and 7.9. Lemma 7.8 gives a crude lower bound on
the size of `Xseq` after a degree-regularisation step, and Lemma 7.6 bounds the product of the
ratios `card (Xseq (i+1)) / card (Xseq i)` over the degree-regularisation steps. Finally,
Lemma 7.1 assembles the product bounds of Lemmas 7.2, 7.3, 7.4 and 7.6 (over the red, big-blue,
density-boost and degree-regularisation steps) into a lower bound for `card (xSeq halted_point)`.

This file translates part of the Isabelle theory `Bounding_X.thy` (lines 838–1637) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.card_xSeq_halted_ge`: Lemma 7.1, the lower bound on `card (xSeq halted_point)`.
* `CGMS.Book.prod_card_xSeq_ratio_dregSteps_ge`: Lemma 7.6, the product bound over
  degree-regularisation steps.
* `CGMS.Book.card_xSeq_succ_ge_div_sq_of_dregStep`: Lemma 7.8, the crude lower bound on `card (Xseq
  (i+1))`.
* `CGMS.Book.card_steps_inter_xShrink_le`: Lemma 7.12, the bound on the number of steps where
  `Xseq` shrinks a lot.
* `CGMS.Book.x76_card_D_le`, `CGMS.Book.x76_card_DC'_le`: the cardinality bounds used in the
  proof of Lemma 7.6.
* `CGMS.BigX71`, `CGMS.okFun71`: the size threshold and error term of Lemma 7.1.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `X_7_12` (Lemma 7.12)

Lean counterpart of Isabelle's `X_7_12` (`Bounding_X.thy` lines 1325–1432), Lemma 7.12:
`card((Step_class{red_step}∪Step_class{dboost_step}) ∩ C) ≤ 7·ε^(1/4)·k`, where
`C := {i | card(Xseq i) < (1-2ε^(1/4))·card(Xseq(i-1))}`. Unlike `X_7_10` and `X_7_11`, this lemma
is *not* a fresh `sum_mono` argument: it combines those two lemmas (and `X_7_9`) via
set-inclusion. Splitting `C` on whether `pseq(i-1) ≤ p0`, the `≤ p0` piece embeds into
`X_7_11`'s `C` (via a fresh `X_7_7`-based pointwise derivation), and the `> p0` piece embeds into
`X_7_10`'s `C` (via the contrapositive of `X_7_9`).
-/

section X712

namespace CGMS

/-- **`Big_X_7_12 μ l`**: the combined size threshold `X_7_12` needs.
Lean counterpart of Isabelle's `Big_X_7_12` (`Bounding_X.thy` lines
1327–1328). -/
@[expose] def BigX712 (μ : ℝ) (l : ℕ) : Prop :=
  BigX711 μ l ∧ BigX710 μ l ∧ ∀ k : ℕ, l ≤ k → BigX79 k

namespace Book

variable (B : Book)

/-- **`C` (`X_7_12`'s density-drop condition)**: `card(Xseq i) <
(1-2ε^(1/4))·card(Xseq(i-1))`. Lean counterpart of Isabelle's local
`defines "C ≡ {i. card (Xseq i) < (1 - 2 * ε powr (1/4)) * card
(Xseq (i-1))}"` (`Bounding_X.thy` line 1342). -/
def CProp712 (B : Book) (i : ℕ) : Prop :=
  ((B.xSeq i).card : ℝ) < (1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) * (B.xSeq (i - 1)).card

/-- **`C ∩ {pseq(i-1)≤p0} ⟹ C_7_11`**: at a red/big-blue/density-boost
step `i`, `C_7_12 i ∧ pseq(i-1)≤p0 ⟹ C_7_11 i`. Lean counterpart of
Isabelle's local subset proof (`Bounding_X.thy` lines 1354–1393). -/
theorem x712_pointwise_C_p0_to_C11 {i : ℕ}
    (hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep})
    (hiC : B.CProp712 i) (hp0 : B.pseq (i - 1) ≤ B.p0) : B.CProp711 i := by
  have hiodd : ¬ Even i := B.step_odd hiRBS
  have hipos : 0 < i := by
    rcases i with _ | n
    · exact absurd (by decide : Even 0) hiodd
    · exact Nat.succ_pos n
  have hieq : i - 1 + 1 = i := by omega
  have him1RBS : (i - 1 + 1) ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := by
    rw [hieq]; exact hiRBS
  have him1 : (i - 1) ∈ B.StepClass {StepKind.dregStep} := B.dreg_before_step him1RBS
  have h77 := B.pseq_succ_sub_ge_of_dregStep him1
  rw [hieq] at h77
  obtain ⟨h77bound, hXipos⟩ := h77
  have hXipos' : (0 : ℝ) < (B.xSeq i).card := by exact_mod_cast hXipos
  -- `card(Xseq(i-1)) > 0`.
  have hXim1pos : 0 < (B.xSeq (i - 1)).card := by
    by_contra hcon
    have h0 : (B.xSeq (i - 1)).card = 0 := by omega
    rw [Book.CProp712, h0] at hiC
    simp only [one_div, CharP.cast_eq_zero, mul_zero] at hiC
    exact absurd hiC (not_lt.mpr (Nat.cast_nonneg _))
  have hXim1pos' : (0 : ℝ) < (B.xSeq (i - 1)).card := by exact_mod_cast hXim1pos
  -- `card(Xseq(i-1)) = card(Xseq i) + card(Xseq(i-1)\Xseq i)`.
  have hXn1sub : B.xSeq i ⊆ B.xSeq (i - 1) := by
    have := B.xSeq_subset_succ (i - 1); rw [hieq] at this; exact this
  have hcard_split : (B.xSeq (i - 1)).card = (B.xSeq (i - 1) \ B.xSeq i).card + (B.xSeq i).card :=
    (Finset.card_sdiff_add_card_eq_card hXn1sub).symm
  have hDnn : (0 : ℝ) ≤ ((B.xSeq (i - 1) \ B.xSeq i).card : ℝ) := Nat.cast_nonneg _
  have hcard_splitR : ((B.xSeq (i - 1)).card : ℝ) =
      ((B.xSeq (i - 1) \ B.xSeq i).card : ℝ) + ((B.xSeq i).card : ℝ) := by
        exact_mod_cast hcard_split
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  -- `2·card(Xseq(i-1))·ε^(1/4) < card(Xseq(i-1)\Xseq i)` and `card(Xseq i) ≤ card(Xseq(i-1))`.
  have h1 : 2 * ((B.xSeq (i - 1)).card : ℝ) * eps B.k ^ ((1 : ℝ) / 4) <
      ((B.xSeq (i - 1) \ B.xSeq i).card : ℝ) := by
    have hiC' := hiC
    rw [Book.CProp712] at hiC'
    nlinarith [hiC', hcard_splitR]
  have h4 : ((B.xSeq i).card : ℝ) ≤ ((B.xSeq (i - 1)).card : ℝ) := by linarith [hcard_splitR, hDnn]
  -- `ε^(1/4) ≤ card(Xseq(i-1)\Xseq i) / card(Xseq(i-1))`, then `/card(Xseq i)`.
  have h3 : eps B.k ^ ((1 : ℝ) / 4) ≤
      ((B.xSeq (i - 1) \ B.xSeq i).card : ℝ) / (B.xSeq (i - 1)).card := by
    rw [le_div_iff₀ hXim1pos']
    linarith [h1]
  have h5 : eps B.k ^ ((1 : ℝ) / 4) ≤
      ((B.xSeq (i - 1) \ B.xSeq i).card : ℝ) / (B.xSeq i).card :=
    le_trans h3 (div_le_div_of_nonneg_left hDnn hXipos' h4)
  -- Clear to `ε^(-1/4)·alpha1 ≤ ratio·(ε^(-1/2)·alpha1)`, then via `alpha_mono` to
  -- `alpha(hgt(pseq(i-1)))`.
  have halpha1nn : (0 : ℝ) ≤ B.alpha 1 := B.alpha_nonneg 1
  have hepsinvhalf_nn : (0 : ℝ) ≤ eps B.k ^ ((-1 : ℝ) / 2) := Real.rpow_nonneg (eps_nonneg B.k) _
  have h6 : eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 ≤
      ((B.xSeq (i - 1) \ B.xSeq i).card : ℝ) / (B.xSeq i).card *
        (eps B.k ^ ((-1 : ℝ) / 2) * B.alpha 1) := by
    have hmul := mul_le_mul_of_nonneg_right h5 (mul_nonneg hepsinvhalf_nn halpha1nn)
    have heq : eps B.k ^ ((1 : ℝ) / 4) * (eps B.k ^ ((-1 : ℝ) / 2) * B.alpha 1) =
        eps B.k ^ ((-1 : ℝ) / 4) * B.alpha 1 := by
      have : eps B.k ^ ((1 : ℝ) / 4) * eps B.k ^ ((-1 : ℝ) / 2) = eps B.k ^ ((-1 : ℝ) / 4) := by
        rw [← Real.rpow_add hepspos]; norm_num
      rw [← mul_assoc, this]
    linarith [hmul, heq.symm ▸ hmul]
  have halpha_mono : B.alpha 1 ≤ B.alpha (B.hgt (B.pseq (i - 1))) :=
      B.alpha_mono (B.hgt_pos _) (by norm_num)
  have hratio_nn : (0 : ℝ) ≤ ((B.xSeq (i - 1) \ B.xSeq i).card : ℝ) / (B.xSeq i).card :=
    div_nonneg hDnn hXipos'.le
  have h7 : ((B.xSeq (i - 1) \ B.xSeq i).card : ℝ) / (B.xSeq i).card *
        (eps B.k ^ ((-1 : ℝ) / 2) * B.alpha 1) ≤
      ((B.xSeq (i - 1) \ B.xSeq i).card : ℝ) / (B.xSeq i).card *
        (eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt (B.pseq (i - 1)))) := by
    apply mul_le_mul_of_nonneg_left _ hratio_nn
    exact mul_le_mul_of_nonneg_left halpha_mono hepsinvhalf_nn
  refine ⟨?_, hp0⟩
  linarith [h6, h7, h77bound]

/-- **`C\{pseq(i-1)≤p0} ⟹ C_7_10`**: at a red/big-blue/density-boost
step `i`, `C_7_12 i ∧ ¬(pseq(i-1)≤p0) ⟹ C_7_10 i`. Lean counterpart of
Isabelle's local subset proof (`Bounding_X.thy` lines 1408–1419), via
`X_7_9`'s contrapositive. -/
theorem x712_pointwise_notp0_to_C10 {i : ℕ}
    (hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep})
    (hiC : B.CProp712 i) (hnp0 : ¬ B.pseq (i - 1) ≤ B.p0) (big79 : BigX79 B.k) :
    B.CProp710 i := by
  have hiodd : ¬ Even i := B.step_odd hiRBS
  have hipos : 0 < i := by
    rcases i with _ | n
    · exact absurd (by decide : Even 0) hiodd
    · exact Nat.succ_pos n
  have hieq : i - 1 + 1 = i := by omega
  have him1RBS : (i - 1 + 1) ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := by
    rw [hieq]; exact hiRBS
  have him1 : (i - 1) ∈ B.StepClass {StepKind.dregStep} := B.dreg_before_step him1RBS
  by_contra hcon
  rw [Book.CProp710, not_le] at hcon
  have hp0ge : B.p0 ≤ B.pseq (i - 1) := (not_le.mp hnp0).le
  have hgtcond : (B.hgt (B.pseq (i - 1 + 1)) : ℝ) ≤ (B.hgt (B.pseq (i - 1)) : ℝ) +
      eps B.k ^ ((-1 : ℝ) / 4) := by
    rw [hieq]; linarith [hcon]
  have h79 := B.card_xSeq_succ_ge_of_dregStep big79 him1 hp0ge hgtcond
  rw [hieq] at h79
  rw [Book.CProp712] at hiC
  linarith [h79, hiC]

open Classical in
/-- **`X_7_12`**: `card((Step_class{red_step}∪Step_class{dboost_step}) ∩ C) ≤ 7·ε^(1/4)·k`,
where `C := {i | card(Xseq i) < (1-2ε^(1/4))·card(Xseq(i-1))}`. Lean counterpart of Isabelle's
`X_7_12` (`Bounding_X.thy` lines 1339–1432), Lemma 7.12. -/
theorem card_steps_inter_xShrink_le (big : BigX712 B.μ B.l) :
    (((B.redSteps B.haltedPoint ∪ B.stepClass_dboostStep_finite.toFinset).filter
        (fun i => B.CProp712 i)).card : ℝ) ≤ 7 * eps B.k ^ ((1 : ℝ) / 4) * B.k := by
  classical
  obtain ⟨big711, big710, big79all⟩ := big
  have big79 : BigX79 B.k := big79all B.k B.l_le_k
  set Rfs := B.redSteps B.haltedPoint with hRfsdef
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  have hRBS : ∀ i ∈ Rfs ∪ Sfs, i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · rw [hRfsdef, ← Finset.mem_coe, ← B.stepClass_redStep_eq] at hi
      exact B.mem_stepClass_iff.mpr (Or.inl (B.mem_stepClass_iff.mp hi))
    · rw [hSfsdef, Set.Finite.mem_toFinset] at hi
      exact B.mem_stepClass_iff.mpr (Or.inr (Or.inr (B.mem_stepClass_iff.mp hi)))
  set Cfs := (Rfs ∪ Sfs).filter (fun i => B.CProp712 i) with hCfsdef
  set Cfs_p0 := Cfs.filter (fun i => B.pseq (i - 1) ≤ B.p0) with hCfs_p0def
  set Cfs_notp0 := Cfs.filter (fun i => ¬ B.pseq (i - 1) ≤ B.p0) with hCfs_notp0def
  -- `Cfs_p0 ⊆ (Rfs∪Sfs).filter C_7_11`.
  have hC11fs_sub : Cfs_p0 ⊆ (Rfs ∪ Sfs).filter (fun i => B.CProp711 i) := by
    intro i hi
    rw [hCfs_p0def, Finset.mem_filter, hCfsdef, Finset.mem_filter] at hi
    obtain ⟨⟨hiRS, hiC⟩, hip0⟩ := hi
    exact Finset.mem_filter.mpr ⟨hiRS, B.x712_pointwise_C_p0_to_C11 (hRBS i hiRS) hiC hip0⟩
  have hCfs_p0_card_le : (Cfs_p0.card : ℝ) ≤ 4 * eps B.k ^ ((1 : ℝ) / 4) * B.k :=
    (Nat.cast_le.mpr (Finset.card_le_card hC11fs_sub)).trans (B.card_steps_inter_pseqJump_le big711)
  -- `Cfs_notp0 ⊆ (Rfs∪Sfs).filter C_7_10`.
  have hC10fs_sub : Cfs_notp0 ⊆ (Rfs ∪ Sfs).filter (fun i => B.CProp710 i) := by
    intro i hi
    rw [hCfs_notp0def, Finset.mem_filter, hCfsdef, Finset.mem_filter] at hi
    obtain ⟨⟨hiRS, hiC⟩, hinp0⟩ := hi
    exact Finset.mem_filter.mpr
      ⟨hiRS, B.x712_pointwise_notp0_to_C10 (hRBS i hiRS) hiC hinp0 big79⟩
  have hCfs_notp0_card_le : (Cfs_notp0.card : ℝ) ≤ 3 * eps B.k ^ ((1 : ℝ) / 4) * B.k :=
    (Nat.cast_le.mpr (Finset.card_le_card hC10fs_sub)).trans (B.card_steps_inter_hgtJump_le big710)
  -- `Cfs.card = Cfs_p0.card + Cfs_notp0.card`.
  have hCfs_card : (Cfs.card : ℝ) = (Cfs_p0.card : ℝ) + (Cfs_notp0.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Cfs)
      (fun i => B.pseq (i - 1) ≤ B.p0)).symm
  rw [hCfsdef]
  linarith [hCfs_card, hCfs_p0_card_le, hCfs_notp0_card_le]

end Book

end CGMS

end X712

/-!
### `Big_X_7_8`, `X_7_8`

Lean counterpart of Isabelle's `Big_X_7_8`/`X_7_8` (`Bounding_X.thy` lines 838–892): at a
degree-regularisation step, `card(Xseq(Suc i)) ≥ card(Xseq i)/k²`. The size condition is a
hypothesis here; Isabelle's `Big_X_7_8` (that it holds eventually) is
`CGMS.eventually_x78_core` in `CGMS/Main/SizeConditions.lean`.
-/

section X78

namespace CGMS

open SimpleGraph

/-- **`Big_X_7_8 k`**: the size threshold `X_7_8` needs. Lean
counterpart of Isabelle's `Big_X_7_8` (`Bounding_X.thy` line 840). -/
@[expose] def BigX78 (k : ℕ) : Prop := 2 ≤ k ∧ 2 / (k : ℝ) ^ 2 ≤ eps k ^ ((1 : ℝ) / 2) / k

namespace Book

variable (B : Book)

/-- **`X_7_8`**: at a degree-regularisation step `i`, `card(Xseq(i+1))
≥ card(Xseq i)/k²`. Lean counterpart of Isabelle's `X_7_8`
(`Bounding_X.thy` lines 846–892). -/
theorem card_xSeq_succ_ge_div_sq_of_dregStep (big : BigX78 B.k) {i : ℕ} (hi : i ∈
    B.StepClass
    {StepKind.dregStep}) :
    ((B.xSeq (i + 1)).card : ℝ) ≥ (B.xSeq i).card / (B.k : ℝ) ^ 2 := by
  obtain ⟨hk2, hqge0⟩ := big
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hk2R : (2 : ℝ) ≤ (B.k : ℝ) := by exact_mod_cast hk2
  have hk2sq : (2 : ℝ) ≤ (B.k : ℝ) ^ 2 := by nlinarith [hk2R]
  have hk2pos : (0 : ℝ) < (B.k : ℝ) ^ 2 := by positivity
  set X := B.xSeq i with hXdef
  set p := B.pseq i with hpdef
  set q := eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt p) with hqdef
  -- `q ≥ 2/k²`.
  have hr57a := B.eps_div_le_alpha_hgt p
  have hepsinv : eps B.k ^ ((-1 : ℝ) / 2) * eps B.k = eps B.k ^ ((1 : ℝ) / 2) := by
    have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
    nth_rewrite 2 [← Real.rpow_one (eps B.k)]
    rw [← Real.rpow_add hepspos]
    norm_num
  have hq_ge_eps : eps B.k ^ ((1 : ℝ) / 2) / B.k ≤ q := by
    rw [hqdef, ← hepsinv]
    have hepsinvpos : 0 < eps B.k ^ ((-1 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (eps_pos B.toNoCliques.k_pos) _
    rw [div_le_iff₀ hkpos] at hr57a ⊢
    nlinarith [hr57a, hepsinvpos]
  have hq_ge : 2 / (B.k : ℝ) ^ 2 ≤ q := le_trans hqge0 hq_ge_eps
  have hq_ge' : (2 : ℝ) ≤ q * (B.k : ℝ) ^ 2 := (div_le_iff₀ hk2pos).mp hq_ge
  -- `X_7_7`'s bound, plus `pseq(i+1)-pseq i ≤ 1`.
  have h77 := B.pseq_succ_sub_ge_of_dregStep hi
  rw [← hXdef, ← hpdef, ← hqdef] at h77
  obtain ⟨h77bound, hXn1pos⟩ := h77
  have hXn1cardR : (0 : ℝ) < (B.xSeq (i + 1)).card := by exact_mod_cast hXn1pos
  have hp0 : (0 : ℝ) ≤ p := genDensity_nonneg _ _ _
  have hp1 : B.pseq (i + 1) ≤ 1 := genDensity_le_one _ _ _
  -- `D·q ≤ card(Xseq(i+1))`.
  have hstep2 : ((X \ B.xSeq (i + 1)).card : ℝ) * q ≤ (B.xSeq (i + 1)).card :=
    (div_le_one hXn1cardR).mp (by
      rw [← div_mul_eq_mul_div]; exact h77bound.trans (by linarith))
  -- Clear the `q ≥ 2/k²` division: `2·D ≤ Xn1·k²`.
  have hDnn : (0 : ℝ) ≤ ((X \ B.xSeq (i + 1)).card : ℝ) := Nat.cast_nonneg _
  have hXn1sub : B.xSeq (i + 1) ⊆ X := B.xSeq_subset_succ i
  have hDcard : ((X \ B.xSeq (i + 1)).card : ℝ) = (X.card : ℝ) - (B.xSeq (i + 1)).card := by
    rw [Finset.card_sdiff_of_subset hXn1sub]
    exact Nat.cast_sub (Finset.card_le_card hXn1sub)
  have hchain2 : 2 * ((X \ B.xSeq (i + 1)).card : ℝ) ≤ (B.xSeq (i + 1)).card * (B.k : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hstep2 (le_of_lt hk2pos), hq_ge',
      mul_le_mul_of_nonneg_left hq_ge' hDnn]
  have hchain3 : 2 * (X.card : ℝ) ≤ (B.xSeq (i + 1)).card * ((B.k : ℝ) ^ 2 + 2) := by
    nlinarith [hchain2, hDcard]
  have hextra : (0 : ℝ) ≤ (B.xSeq (i + 1)).card * ((B.k : ℝ) ^ 2 - 2) :=
    mul_nonneg hXn1cardR.le (by linarith [hk2sq])
  rw [ge_iff_le, div_le_iff₀ hk2pos]
  nlinarith [hchain3, hextra]

end Book

end CGMS

end X78

/-!
### `X_7_6`'s definitions and `card D` bound

Lean counterpart of the opening block of Isabelle's `X_7_6` (`Bounding_X.thy` lines 1436–1532):
the local definitions `ok_fun_76` and `Big_X_7_6`, the `Dfs` (`Step_class{dreg_step}`) `Finset`
representation (worked directly as the even-index `Finset` below `halted_point`, as
`x75_partition_union` does for odd indices, rather than via a fresh `Set.Finite` instance), and
the bound `card D ≤ k+l+1` (`Bounding_X.thy` lines 1511–1532).
-/

section X76Setup

namespace CGMS

/-- **`DC_76 k`**: `k^(3/4) + 7·ε^(1/4)·k + 1`, the cardinality bound
`X_7_6` needs on `D∩C'`. Lean counterpart of Isabelle's local
`?DC` (`Bounding_X.thy` line 1493). -/
@[expose]
noncomputable def dc76 (k : ℕ) : ℝ := (k : ℝ) ^ ((3 : ℝ) / 4) + 7 * eps k ^ ((1 : ℝ) / 4) * k + 1

/-- **`ok_fun_76 k`**: the `o(k)` correction term in `X_7_6`'s product
bound. Lean counterpart of Isabelle's `ok_fun_76` (`Bounding_X.thy`
lines 1448–1450). -/
@[expose] noncomputable def okFun76 (k : ℕ) : ℝ :=
  ((1 + 2 * (k : ℝ)) * Real.log (1 - 2 * eps k ^ ((1 : ℝ) / 4)) -
      dc76 k * (2 * Real.log k)) / Real.log 2

/-- **`Big_X_7_6 μ l`**: the combined size threshold `X_7_6` needs.
Lean counterpart of Isabelle's `Big_X_7_6` (`Bounding_X.thy` lines
1436–1437). -/
@[expose] def BigX76 (μ : ℝ) (l : ℕ) : Prop :=
  BigBlue41 μ l ∧ BigX712 μ l ∧ ∀ k : ℕ, l ≤ k → BigX78 k ∧ 0 < 1 - 2 * eps k ^ ((1 : ℝ) / 4)

namespace Book

variable (B : Book)

/-- **`Dfs`**: `Step_class{dreg_step}`, as the even-index `Finset`
below `halted_point`. -/
@[expose]
noncomputable def dregSteps (B : Book) : Finset ℕ := (Finset.range B.haltedPoint).filter (fun i =>
    Even i)

/-- **`Dfs` characterizes `Step_class{dreg_step}`.** -/
theorem mem_dregSteps_iff (i : ℕ) : i ∈ B.dregSteps ↔ i ∈ B.StepClass {StepKind.dregStep} := by
  rw [Book.dregSteps, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, heven⟩
    have hnt : ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) :=
      (B.stepperKind_eq_halted_iff i).not.mp ((B.haltedPoint_minimal' i).mpr hlt)
    exact (B.mem_stepClass_singleton_iff .dregStep i).mpr
      ((B.stepperKind_eq_dregStep_iff i).mpr ⟨hnt, heven⟩)
  · intro hi
    have heven := B.step_even hi
    have hne : B.stepperKind i ≠ .halted := by
      rw [(B.mem_stepClass_singleton_iff .dregStep i).mp hi]; decide
    exact ⟨(B.haltedPoint_minimal' i).mp hne, heven⟩

/-- **Every `i ∈ Dfs` has `i+1` in `Step_class{bblue_step}∪(Step_class
{red_step}∪Step_class{dboost_step})∪{halted_point}`.** Lean counterpart
of Isabelle's local `ifD` fact (`Bounding_X.thy` lines 1511–1525). -/
theorem x76_succ_mem {i : ℕ} (hi : i ∈ B.dregSteps) :
    (i + 1) ∈ B.stepClass_bblueStep_finite.toFinset ∪
        (B.redSteps B.haltedPoint ∪ B.stepClass_dboostStep_finite.toFinset) ∪ {B.haltedPoint} := by
  have hiDfs := hi
  rw [Book.dregSteps, Finset.mem_filter, Finset.mem_range] at hiDfs
  obtain ⟨hilt, heven⟩ := hiDfs
  by_contra hcon
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_singleton] at hcon
  push Not at hcon
  obtain ⟨⟨hnB, hnR, hnS⟩, hne⟩ := hcon
  have hRmem : (i + 1) ∈ B.redSteps B.haltedPoint ↔ (i + 1) ∈ B.StepClass {StepKind.redStep} := by
    rw [B.stepClass_redStep_eq, Finset.mem_coe]
  have hlt : i + 1 < B.haltedPoint := by omega
  have hnt : ¬ B.TerminationCondition (B.xSeq (i + 1)) (B.ySeq (i + 1)) :=
    (B.stepperKind_eq_halted_iff (i + 1)).not.mp ((B.haltedPoint_minimal' (i + 1)).mpr hlt)
  have hoddSucc : ¬ Even (i + 1) := by simp [Nat.even_add_one, heven]
  have hiRBS : (i + 1) ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} :=
    B.mem_stepClass_iff.mpr ((B.stepperKind_mem_RBS_iff (i + 1)).mpr ⟨hnt, hoddSucc⟩)
  rw [mem_stepClass_iff] at hiRBS
  rcases hiRBS with hr | hb | hd
  · exact hnR (hRmem.mpr hr)
  · exact hnB hb
  · exact hnS hd

/-- **`card D ≤ k+l+1`**. Lean counterpart of Isabelle's local fact
`card_D` (`Bounding_X.thy` lines 1526–1532). -/
theorem x76_card_D_le : B.dregSteps.card ≤ B.k + B.l + 1 := by
  set Rfs := B.redSteps B.haltedPoint with hRfsdef
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set Bfs := B.stepClass_bblueStep_finite.toFinset with hBfsdef
  have hmaps : Set.MapsTo (fun i => i + 1) (↑B.dregSteps) (↑(Bfs ∪ (Rfs ∪ Sfs) ∪ {B.haltedPoint}))
      := by
    intro i hi
    rw [Finset.mem_coe] at hi ⊢
    exact B.x76_succ_mem hi
  have hinj : Set.InjOn (fun i => i + 1) (↑B.dregSteps : Set ℕ) := fun a _ b _ h => by
    dsimp only at h; omega
  have hle := Finset.card_le_card_of_injOn (fun i => i + 1) hmaps hinj
  have hRlt : Rfs.card < B.k := by
    have h := B.red_step_limit
    rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
    rw [hRfsdef]; exact h
  have hBSlt : Bfs.card + Sfs.card < B.l := by
    have h := B.bblue_dboost_step_limit
    have hBeq : (B.StepClass {StepKind.bblueStep}).ncard = Bfs.card :=
      Set.ncard_eq_toFinset_card _ B.stepClass_bblueStep_finite
    have hSeq : (B.StepClass {StepKind.dboostStep}).ncard = Sfs.card :=
      Set.ncard_eq_toFinset_card _ B.stepClass_dboostStep_finite
    rw [hBeq, hSeq] at h; exact h
  have hRSdisj : Disjoint Rfs Sfs := B.x75_disjoint_R_S
  have hBRSdisj : Disjoint Bfs (Rfs ∪ Sfs) := B.x75_disjoint_B_RS
  have hcardRS : (Rfs ∪ Sfs).card = Rfs.card + Sfs.card := Finset.card_union_of_disjoint hRSdisj
  have hcardBRS : (Bfs ∪ (Rfs ∪ Sfs)).card = Bfs.card + (Rfs ∪ Sfs).card :=
    Finset.card_union_of_disjoint hBRSdisj
  have hcardfull : (Bfs ∪ (Rfs ∪ Sfs) ∪ {B.haltedPoint}).card ≤ (Bfs ∪ (Rfs ∪ Sfs)).card + 1 := by
    have := Finset.card_union_le (Bfs ∪ (Rfs ∪ Sfs)) ({B.haltedPoint} : Finset ℕ)
    simpa using this
  omega

end Book

end CGMS

end X76Setup

/-!
### `X_7_6`'s `card(D∩C')` bound

Lean counterpart of the `card_D∩C'`-bound block inside Isabelle's `X_7_6` (`Bounding_X.thy`
lines 1536–1547): `card(D∩C') ≤ DC_76 k`, where `C' i ↔ C_7_12(i+1)`. This reuses the
`Suc`-injection argument of `x76_succ_mem` (restricted to the `C'`-filtered subset) together with
the bound `X_7_12`.
-/

section X76CardBound

namespace CGMS

namespace Book

variable (B : Book)

open Classical in
/-- **`card(D∩C') ≤ DC_76 k`**, where `C' i ↔ CProp712(i+1)`. Lean
counterpart of Isabelle's local fact (`Bounding_X.thy` lines
1536–1547). -/
theorem x76_card_DC'_le (hbig41 : BigBlue41 B.μ B.l) (big712 : BigX712 B.μ B.l) :
    ((B.dregSteps.filter (fun i => B.CProp712 (i + 1))).card : ℝ) ≤ dc76 B.k := by
  classical
  set Rfs := B.redSteps B.haltedPoint with hRfsdef
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set Bfs := B.stepClass_bblueStep_finite.toFinset with hBfsdef
  set Ufs := Bfs ∪ (Rfs ∪ Sfs) ∪ {B.haltedPoint} with hUfsdef
  have hmaps : Set.MapsTo (fun i => i + 1) (↑(B.dregSteps.filter (fun i => B.CProp712 (i + 1))))
      (↑(Ufs.filter (fun j => B.CProp712 j))) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨B.x76_succ_mem hi.1, hi.2⟩
  have hinj : Set.InjOn (fun i => i + 1) (↑(B.dregSteps.filter (fun i => B.CProp712 (i + 1))) : Set
      ℕ) :=
    fun a _ b _ h => by dsimp only at h; omega
  have hle := Finset.card_le_card_of_injOn (fun i => i + 1) hmaps hinj
  -- Split `Ufs = Bfs ∪ (Rfs ∪ Sfs) ∪ {halted_point}` and bound each piece.
  have hcardfull : (Ufs.filter (fun j => B.CProp712 j)).card ≤
      (Bfs.filter (fun j => B.CProp712 j)).card +
          ((Rfs ∪ Sfs).filter (fun j => B.CProp712 j)).card + 1 := by
    rw [hUfsdef, Finset.filter_union, Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _)
      ((Finset.card_filter_le _ _).trans (Finset.card_singleton _).le))
  -- `card(Bfs.filter C712) ≤ k^(3/4)`.
  have hcardB_le_k34 : ((Bfs.filter (fun j => B.CProp712 j)).card : ℝ) ≤
      (B.k : ℝ) ^ ((3 : ℝ) / 4) := by
    have h := B.bblue_step_limit hbig41
    rw [Set.ncard_eq_toFinset_card _ B.stepClass_bblueStep_finite] at h
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (h.trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast B.l_le_k) (by norm_num)))
  -- `card((Rfs∪Sfs).filter C712) ≤ 7·ε^(1/4)·k` (`X_7_12`).
  have hcardRS_le : (((Rfs ∪ Sfs).filter (fun j => B.CProp712 j)).card : ℝ) ≤ 7 *
      eps B.k ^ ((1 : ℝ) / 4) * B.k := B.card_steps_inter_xShrink_le big712
  have hleR : ((B.dregSteps.filter (fun i => B.CProp712 (i + 1))).card : ℝ) ≤
      (Bfs.filter (fun j => B.CProp712 j)).card +
          ((Rfs ∪ Sfs).filter (fun j => B.CProp712 j)).card + 1 := by
    exact_mod_cast hle.trans hcardfull
  rw [dc76]
  linarith [hleR, hcardB_le_k34, hcardRS_le]

end Book

end CGMS

end X76CardBound

/-!
### `X_7_6`'s pointwise product bound

Lean counterpart of the final `prod_mono` block inside Isabelle's `X_7_6` (`Bounding_X.thy`
lines 1553–1557): `∏i∈D, (if C_7_12(i+1) then 1/k² else 1-2ε^(1/4)) ≤
∏i∈D, card(Xseq(i+1))/card(Xseq i)`.
-/

section X76Pointwise

namespace CGMS

namespace Book

variable (B : Book)

open Classical in
/-- **Pointwise bound at `i ∈ D`**: `(if C_7_12(i+1) then 1/k² else
1-2ε^(1/4)) ≤ card(Xseq(i+1))/card(Xseq i)`. Lean counterpart of the
inner case-split inside Isabelle's `X_7_6` (`Bounding_X.thy` lines
1490–1502, 1555–1556). -/
theorem x76_pointwise {i : ℕ} (hi : i ∈ B.dregSteps) (big78 : BigX78 B.k) :
    (if B.CProp712 (i + 1) then 1 / (B.k : ℝ) ^ 2 else 1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) ≤
      ((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card := by
  have hiSC : i ∈ B.StepClass {StepKind.dregStep} := (B.mem_dregSteps_iff i).mp hi
  have hXn1sub : B.xSeq (i + 1) ⊆ B.xSeq i := B.xSeq_subset_succ i
  have h77 := B.pseq_succ_sub_ge_of_dregStep hiSC
  have hXn1pos : 0 < (B.xSeq (i + 1)).card := h77.2
  have hXipos : 0 < (B.xSeq i).card := lt_of_lt_of_le hXn1pos (Finset.card_le_card hXn1sub)
  have hXiposR : (0 : ℝ) < (B.xSeq i).card := by exact_mod_cast hXipos
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hkposR : (0 : ℝ) < (B.k : ℝ) ^ 2 := by positivity
  by_cases hC : B.CProp712 (i + 1)
  · rw [ite_eq_left hC]
    have h78 := B.card_xSeq_succ_ge_div_sq_of_dregStep big78 hiSC
    rw [ge_iff_le, div_le_iff₀ hkposR] at h78
    rw [div_le_div_iff₀ hkposR hXiposR]
    linarith [h78]
  · rw [ite_eq_right hC]
    rw [Book.CProp712, not_lt] at hC
    have heq : i + 1 - 1 = i := by omega
    rw [heq] at hC
    rw [le_div_iff₀ hXiposR]
    linarith [hC]

open Classical in
/-- **`X_7_6`'s pointwise product bound**: `∏i∈D, (if C_7_12(i+1) then
1/k² else 1-2ε^(1/4)) ≤ ∏i∈D, card(Xseq(i+1))/card(Xseq i)`. -/
theorem x76_prod_mono (big78 : BigX78 B.k) (hpos : 0 < 1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) :
    ∏ i ∈ B.dregSteps, (if B.CProp712 (i + 1) then 1 / (B.k : ℝ) ^ 2 else 1 - 2 * eps B.k ^ ((1 :
        ℝ) / 4))
        ≤
      ∏ i ∈ B.dregSteps, (((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card) := by
  classical
  apply Finset.prod_le_prod₀
  · intro i _
    by_cases hC : B.CProp712 (i + 1)
    · rw [ite_eq_left hC]; positivity
    · rw [ite_eq_right hC]; exact hpos.le
  · intro i hi
    exact B.x76_pointwise hi big78

end Book

end CGMS

end X76Pointwise

/-!
### `X_7_6` (Lemma 7.6)

Lean counterpart of Isabelle's `X_7_6` (`Bounding_X.thy` lines 1436–1558), Lemma 7.6:
`∏i∈Step_class{dreg_step}, card(xSeq(Suc i))/card(xSeq i) ≥ 2^(ok_fun_76 k)`. The proof combines
the bounds `card D ≤ k+l+1` and `card(D∩C') ≤ DC_76 k` (`x76_card_D_le` and `x76_card_DC'_le`)
via a `ln`/`rpow` chain (mirroring the asymptotic-exponentiation idiom of `X_7_2`) into a
two-factor product bound, then chains against the pointwise product bound `x76_prod_mono`.
-/

section X76

namespace CGMS

namespace Book

variable (B : Book)

open Classical in
/-- **`X_7_6`**: `∏i∈Step_class{dreg_step}, card(xSeq(Suc i))/card(xSeq i) ≥ 2^(ok_fun_76 k)`.
Lean counterpart of Isabelle's `X_7_6` (`Bounding_X.thy` lines 1436–1558), Lemma 7.6. -/
theorem prod_card_xSeq_ratio_dregSteps_ge (big : BigX76 B.μ B.l) :
    ∏ i ∈ B.dregSteps, (((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card) ≥ (2 : ℝ) ^ (okFun76 B.k) :=
        by
  classical
  obtain ⟨hbig41, big712, bigrest⟩ := big
  obtain ⟨big78, hone_minus_pos⟩ := bigrest B.k B.l_le_k
  set Cfs' := B.dregSteps.filter (fun i => B.CProp712 (i + 1)) with hCfs'def
  set NCfs' := B.dregSteps.filter (fun i => ¬ B.CProp712 (i + 1)) with hNCfs'def
  have hDC' : (Cfs'.card : ℝ) ≤ dc76 B.k := B.x76_card_DC'_le hbig41 big712
  have hNCleR : (NCfs'.card : ℝ) ≤ (B.k : ℝ) + B.l + 1 :=
    by exact_mod_cast (Finset.card_filter_le _ _).trans (B.x76_card_D_le)
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hlk : (B.l : ℝ) ≤ (B.k : ℝ) := by exact_mod_cast B.l_le_k
  have hlnk_nonneg : 0 ≤ Real.log B.k :=
    Real.log_nonneg (by exact_mod_cast B.toNoCliques.k_pos)
  have hln_nonpos : Real.log (1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) ≤ 0 :=
    Real.log_nonpos hone_minus_pos.le
      (by linarith [Real.rpow_nonneg (eps_nonneg B.k) ((1 : ℝ) / 4)])
  -- `ok_fun_76 k * ln2 = (1+2k)*ln(1-2e) - dc76(k)*2*lnk`.
  have hokdef : okFun76 B.k * Real.log 2 =
      (1 + 2 * (B.k : ℝ)) * Real.log (1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) - dc76 B.k *
          (2 * Real.log B.k) := by
    unfold okFun76; rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  -- Loosen `(1+2k)` down to `card NCfs'` and tighten `DC76(k)` down to `card Cfs'`.
  have h1 := mul_le_mul_of_nonpos_right
    (show (NCfs'.card : ℝ) ≤ 1 + 2 * (B.k : ℝ) by linarith) hln_nonpos
  have h2 := mul_le_mul_of_nonneg_right hDC' (by positivity : 0 ≤ 2 * Real.log B.k)
  have hchain : okFun76 B.k * Real.log 2 ≤
      (NCfs'.card : ℝ) * Real.log (1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) - (Cfs'.card : ℝ) *
          (2 * Real.log B.k) := by
    rw [hokdef]; linarith
  -- Convert the RHS to a log of the two-factor product, and exponentiate.
  have hxpos : (0 : ℝ) < (1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) ^ NCfs'.card :=
    pow_pos hone_minus_pos _
  have hypos : (0 : ℝ) < (1 / (B.k : ℝ) ^ 2) ^ Cfs'.card := pow_pos (by positivity) _
  have hlog : Real.log ((1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) ^ NCfs'.card *
      (1 / (B.k : ℝ) ^ 2) ^ Cfs'.card) = (NCfs'.card : ℝ) *
        Real.log (1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) - (Cfs'.card : ℝ) * (2 * Real.log B.k) := by
    have hk2 : Real.log (1 / (B.k : ℝ) ^ 2) = -(2 * Real.log B.k) := by
      rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [Real.log_mul hxpos.ne' hypos.ne', Real.log_pow, Real.log_pow, hk2]
    ring
  have hfinal : (2 : ℝ) ^ (okFun76 B.k) ≤
      (1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) ^ NCfs'.card * (1 / (B.k : ℝ) ^ 2) ^ Cfs'.card := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos hxpos hypos),
      Real.log_rpow (by norm_num), hlog]
    exact hchain
  -- Rewrite the product as the `if`-form pointwise product.
  have hprod_eq : (1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) ^ NCfs'.card * (1 / (B.k : ℝ) ^ 2) ^ Cfs'.card =
      ∏ i ∈ B.dregSteps,
          (if B.CProp712 (i + 1) then 1 / (B.k : ℝ) ^ 2 else 1 - 2 * eps B.k ^ ((1 : ℝ) / 4)) := by
    rw [Finset.prod_ite (fun _ => 1 / (B.k : ℝ) ^ 2) (fun _ => 1 - 2 * eps B.k ^ ((1 : ℝ) / 4)),
      Finset.prod_const, Finset.prod_const, ← hCfs'def, ← hNCfs'def]
    ring
  rw [hprod_eq] at hfinal
  exact hfinal.trans (B.x76_prod_mono big78 hone_minus_pos)

end Book

end CGMS

end X76

/-!
### `X_7_1` (Lemma 7.1)

Lean counterpart of Isabelle's `X_7_1` (`Bounding_X.thy` lines 1560–1637), Lemma 7.1, which
concludes `Bounding_X.thy`: `card(Xseq halted_point) ≥ 2^(ok_fun_71 μ k)·μ^l·(1-μ)^card R·
(bigbeta/μ)^card S · card X0`. This assembles the four product bounds of `X_7_2`, `X_7_3`, `X_7_4`
and `X_7_6` (over `R`, `B`, `S`, `D` respectively) into one via a 4-way disjoint-union partition
of `{i<halted_point}` and the telescoping identity `prod_range_ratio_telescope`.
-/

section X71

namespace CGMS

/-- **`Big_X_7_1 μ l`**: the combined size threshold `X_7_1` needs.
Lean counterpart of Isabelle's `Big_X_7_1` (`Bounding_X.thy` lines
1562–1563). -/
@[expose] def BigX71 (μ : ℝ) (l : ℕ) : Prop :=
  BigBlue41 μ l ∧ Book.BigX72 μ l ∧ BigX74 μ l ∧ BigX76 μ l

/-- **`ok_fun_71 μ k`**: the `o(k)` correction term in `X_7_1`'s final
bound. Lean counterpart of Isabelle's `ok_fun_71` (`Bounding_X.thy`
line 1573). -/
@[expose] noncomputable def okFun71 (μ : ℝ) (k : ℕ) : ℝ :=
  Book.okFun72 μ k + okFun73 k + okFun74 k + okFun76 k

namespace Book

variable (B : Book)

/-- **`card(Xseq i) ≠ 0` for `i < halted_point`.** Lean counterpart of
Isabelle's local fact `X_nz` (`Bounding_X.thy` lines 1609–1610). -/
theorem x71_xSeq_card_pos {i : ℕ} (hi : i < B.haltedPoint) : 0 < (B.xSeq i).card := by
  have hnt : ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) :=
    (B.stepperKind_eq_halted_iff i).not.mp ((B.haltedPoint_minimal' i).mpr hi)
  rw [Book.TerminationCondition, not_or, not_le] at hnt
  omega

open Classical in
/-- **`X_7_1`**: `card(Xseq halted_point) ≥ 2^(ok_fun_71 μ k)·μ^l·(1-μ)^card R·
(bigbeta/μ)^card S·card X0`. Lean counterpart of Isabelle's `X_7_1` (`Bounding_X.thy`
lines 1581–1635), Lemma 7.1. -/
theorem card_xSeq_halted_ge (big : BigX71 B.μ B.l) :
    (B.xSeq B.haltedPoint).card ≥
      2 ^ (okFun71 B.μ B.k) * B.μ ^ B.l * (1 - B.μ) ^ (B.redSteps B.haltedPoint).card *
        (B.bigbeta / B.μ) ^ B.stepClass_dboostStep_finite.toFinset.card * (B.X0.card : ℝ) := by
  classical
  obtain ⟨big41, big72, big74, big76⟩ := big
  set Rfs := B.redSteps B.haltedPoint with hRfsdef
  set Sfs := B.stepClass_dboostStep_finite.toFinset with hSfsdef
  set Bfs := B.stepClass_bblueStep_finite.toFinset with hBfsdef
  set dregSteps := B.dregSteps with hDfsdef
  have hR := B.prod_card_xSeq_ratio_redSteps_ge big72
  rw [← hRfsdef] at hR
  have hBnd := B.prod_card_xSeq_ratio_bblueSteps_ge big41
  rw [← hBfsdef, ← hSfsdef] at hBnd
  have hS := B.prod_card_xSeq_ratio_dboostSteps_ge big74
  rw [← hSfsdef] at hS
  have hD := B.prod_card_xSeq_ratio_dregSteps_ge big76
  rw [← hDfsdef] at hD
  -- `card S ≤ l`.
  have hSlel : Sfs.card ≤ B.l := by
    have h := B.bblue_dboost_step_limit
    have hBeq : (B.StepClass {StepKind.bblueStep}).ncard = Bfs.card :=
      Set.ncard_eq_toFinset_card _ B.stepClass_bblueStep_finite
    have hSeq : (B.StepClass {StepKind.dboostStep}).ncard = Sfs.card :=
      Set.ncard_eq_toFinset_card _ B.stepClass_dboostStep_finite
    omega
  -- `Bfs ∪ (Rfs ∪ Sfs) ∪ dregSteps = range halted_point`, a disjoint union.
  have hBRSdisj : Disjoint Bfs (Rfs ∪ Sfs) := B.x75_disjoint_B_RS
  have hRBS_eq_Odd : Bfs ∪ (Rfs ∪ Sfs) = (Finset.range B.haltedPoint).filter (fun i => ¬ Even i) :=
    B.x75_partition_union
  have hbelow_m : Bfs ∪ (Rfs ∪ Sfs) ∪ dregSteps = Finset.range B.haltedPoint := by
    rw [hRBS_eq_Odd, hDfsdef, Book.dregSteps, Finset.union_comm]
    exact Finset.filter_union_filter_not_eq _ _
  have hBRS_D_disj : Disjoint (Bfs ∪ (Rfs ∪ Sfs)) dregSteps := by
    rw [hRBS_eq_Odd, hDfsdef, Book.dregSteps]
    exact (Finset.disjoint_filter_filter_not _ _ _).symm
  -- Telescoping: `card (xSeq halted_point) = (∏ i < halted_point, ratio i) * card (xSeq 0)`.
  have h0ne : ((B.xSeq 0).card : ℝ) ≠ 0 := by
    rw [B.xSeq_zero]; exact_mod_cast B.card_X0_pos.ne'
  have htel := prod_range_ratio_telescope (fun j => ((B.xSeq j).card : ℝ)) B.haltedPoint h0ne
    fun j hj => by exact_mod_cast (B.x71_xSeq_card_pos hj).ne'
  have htele : ((B.xSeq B.haltedPoint).card : ℝ) =
      (∏ i ∈ Finset.range B.haltedPoint, (((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card)) *
        (B.xSeq 0).card := by
    rw [eq_div_iff h0ne] at htel
    linarith [htel]
  -- Combine `R`, `Bnd`, `S`, `D` via `mul_le_mul`.
  have h1mu_nn : (0 : ℝ) ≤ 1 - B.μ := by linarith [B.mu_lt_one]
  have hmupos : (0 : ℝ) < B.μ := B.mu_pos
  have hbb := B.bigbeta_ge0
  have hchain : 2 ^ (okFun71 B.μ B.k) * (1 - B.μ) ^ Rfs.card *
      (B.μ ^ B.l * (B.bigbeta / B.μ) ^ Sfs.card) ≤
      ∏ i ∈ Finset.range B.haltedPoint, (((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card) := by
    have h2 : ∀ x : ℝ, (0 : ℝ) ≤ (2 : ℝ) ^ x := fun x => Real.rpow_nonneg (by norm_num) x
    have hratio : ∀ s : Finset ℕ,
        (0 : ℝ) ≤ ∏ i ∈ s, (((B.xSeq (i + 1)).card : ℝ) / (B.xSeq i).card) := fun s =>
      Finset.prod_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmain := mul_le_mul
      (mul_le_mul hR hBnd (mul_nonneg (h2 _) (pow_nonneg hmupos.le _)) (hratio _))
      (mul_le_mul hS hD (h2 _) (hratio _))
      (mul_nonneg (mul_nonneg (h2 _) (pow_nonneg hbb _)) (h2 _))
      (mul_nonneg (hratio _) (hratio _))
    refine le_of_eq_of_le ?_ (hmain.trans_eq ?_)
    · rw [okFun71, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
        Real.rpow_add (by norm_num), div_pow, pow_sub₀ B.μ hmupos.ne' hSlel]
      ring
    · rw [← hbelow_m, Finset.prod_union hBRS_D_disj, Finset.prod_union hBRSdisj,
        Finset.prod_union B.x75_disjoint_R_S]
      ring
  rw [ge_iff_le, htele, B.xSeq_zero]
  calc _ = 2 ^ (okFun71 B.μ B.k) * (1 - B.μ) ^ Rfs.card *
        (B.μ ^ B.l * (B.bigbeta / B.μ) ^ Sfs.card) * (B.X0.card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hchain (Nat.cast_nonneg _)

end Book

end CGMS

end X71
