/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.BoundingY.StepBounds
import LeanPool.CGMS.BigBlueSteps.StepLimit
import LeanPool.CGMS.RedSteps.Neighbourhoods
import LeanPool.CGMS.ForMathlib.Combinatorics

/-!
# Bounding the density of `Y`: Lemmas 6.1 to 6.3

This file proves the three global estimates on the red density `pseq` and the size of `Yseq` along
the step sequence of a book `B`. Lemma 6.3 bounds the total drop of `pseq` over the set `ZClass`
of steps where the density falls below its initial value `p0`, by assembling the red, big-blue and
density-boost cases (the latter two come from `CGMS.BoundingY.StepBounds`). Lemma 6.2 shows that
at every red, big-blue or density-boost step `j` we still have `pseq (j+1) ≥ p0 - 3ε`, via a
telescoping bound on a run of such steps. Lemma 6.1 then bounds the shrinkage of `Yseq`: at the
halting point, `card (ySeq) / card Y0 ≥ 2 ^ ok_fun_61 p0Min k * p0 ^ card st`.

This file translates part of the Isabelle theory `Bounding_Y.thy` (lines 116–848) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.Book.zclass_red_bound`: the contribution of the red steps in `ZClass`.
* `CGMS.Book.sum_zClass_pseq_drop_le`: Lemma 6.3, the total drop of `pseq` over `ZClass` is at most
  `2ε`.
* `CGMS.Book.y_6_2_setup`: the choice of `j'` and the bound `pseq (j'+2) - 2ε ≤ pseq (j+1)`.
* `CGMS.Book.p0_sub_le_pseq_succ`, `CGMS.Book.y_6_2_halted`: Lemma 6.2, `pseq (j+1) ≥ p0 - 3ε`.
* `CGMS.Book.bd_card`, `CGMS.Book.rs_card`: the per-step bounds on the size of `Yseq`.
* `CGMS.Book.st_prod_bound`: the telescoping-product bound for `Yseq`.
* `CGMS.Book.card_ySeq_halted_div_ge`: Lemma 6.1, the lower bound on `card (Yseq) / card Y0`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `Z_class`'s red-step contribution

Lean counterpart of the red bullet of Isabelle's `Y_6_3` proof (`Bounding_Y.thy` lines 160–195):
for `i` a red step lying in `Z_class`, `Y_6_4_Red` gives `pseq (i-1) - pseq (Suc i) ≤
(pseq (i-1) - pseq i) + alpha (hgt (pseq i))`, and `Y_6_4_DegreeReg` (at the preceding
`dreg_step`, `i-1`) gives `pseq (i-1) ≤ pseq i`. A case split on `hgt (pseq i) = 1` (via
`Red_5_7c`) vs. `> 1` (via `Red_5_7b`, using `Z_class`'s `pseq (i-1) ≤ p0` bound) closes the
combined bound to `≤ ε/k` in both cases. Summed over the (finite, via `red_step_limit`) red steps
in `Z_class`, this bounds the total contribution by `k·(ε/k) = ε`.
-/

section ZClassRedBound

namespace CGMS

namespace Book

variable (B : Book)

/-- **Per-step bound**: for `i` a red step with `i-1` a `dreg_step` (automatic from
`dreg_before_step`) and `pseq (i-1) ≤ p0`, `pseq (i-1) - pseq (Suc i) ≤ ε/k`. Lean counterpart of
the pointwise estimate inside the red bullet of Isabelle's `Y_6_3` proof (`Bounding_Y.thy`
lines 161–187). -/
theorem zclass_red_pointwise {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep})
    (hp0 : B.pseq (i - 1) ≤ B.p0) :
    B.pseq (i - 1) - B.pseq (i + 1) ≤ eps B.k / B.k := by
  have hepsle1 : eps B.k ≤ 1 := eps_le_one B.toNoCliques.k_pos
  have hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} :=
    B.mem_stepClass_iff.mpr (Or.inl (B.mem_stepClass_iff.mp hi))
  have hipos : 0 < i := by
    rcases i with _ | n
    · exact absurd (by decide : Even 0) (B.step_odd hiRBS)
    · exact Nat.succ_pos n
  have hieq : i - 1 + 1 = i := by omega
  have hpee_le : B.pseq (i - 1) ≤ B.pseq i := by
    have h1 := B.y_6_4_degreeReg (B.dreg_before_step (by rwa [hieq]))
    rwa [hieq] at h1
  have hpee_alpha : B.pseq (i - 1) - B.pseq (i + 1) ≤
      (B.pseq (i - 1) - B.pseq i) + B.alpha (B.hgt (B.pseq i)) := by
    linarith [B.pseq_succ_ge_of_redStep hi]
  by_cases hcase : B.hgt (B.pseq i) = 1
  · have hple1 : B.pseq i ≤ B.qfun 1 := by rw [← hcase]; exact B.hgt_le_qfun_hgt _
    rw [B.alpha_hgt_eq_of_le_qfun_one hple1] at hpee_alpha
    linarith
  · have hgt1 : 1 < B.hgt (B.pseq i) := lt_of_le_of_ne (B.hgt_pos (B.pseq i)) (Ne.symm hcase)
    have hp_gt_q : B.qfun 1 < B.pseq i := by
      by_contra hle
      exact absurd (B.hgt_le_of_qfun_le (by norm_num) (not_lt.mp hle)) (by omega)
    have hpee2 : B.qfun 0 ≤ B.pseq i := (B.qfun_mono (by norm_num)).trans hp_gt_q.le
    have hb := B.alpha_hgt_le_eps_mul hpee2
    have hp0' : B.pseq (i - 1) ≤ B.qfun 0 := by rw [B.qfun_zero]; exact hp0
    have hd_nonneg : 0 ≤ B.pseq i - B.qfun 0 := by linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - eps B.k) hd_nonneg,
      mul_one_div (eps B.k) (B.k : ℝ)]

/-- **`Z_class`'s red contribution**: summed over the red steps in
`Z_class`, `∑ (pseq (i-1) - pseq (Suc i)) ≤ ε`. Lean counterpart of the
assembled red bullet of Isabelle's `Y_6_3` proof (`Bounding_Y.thy`
lines 188–195). -/
theorem zclass_red_bound :
    ∑ i ∈ B.finite_zClass.toFinset.filter (fun i => B.stepperKind i = StepKind.redStep),
      (B.pseq (i - 1) - B.pseq (i + 1)) ≤ eps B.k := by
  classical
  set F := B.finite_zClass.toFinset.filter (fun i => B.stepperKind i = StepKind.redStep) with hFdef
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hsum1 : (∑ i ∈ F, (B.pseq (i - 1) - B.pseq (i + 1))) ≤ ∑ _i ∈ F, (eps B.k / B.k) :=
    Finset.sum_le_sum fun i hi => by
      rw [hFdef, Finset.mem_filter, B.finite_zClass.mem_toFinset] at hi
      exact B.zclass_red_pointwise ((B.mem_stepClass_singleton_iff .redStep i).mpr hi.2) hi.1.2.2
  rw [Finset.sum_const, nsmul_eq_mul] at hsum1
  have hFsub : F ⊆ B.redSteps B.haltedPoint := fun i hi => by
    rw [hFdef, Finset.mem_filter] at hi
    rw [← Finset.mem_coe, ← B.stepClass_redStep_eq]
    exact (B.mem_stepClass_singleton_iff .redStep i).mpr hi.2
  have hlt : (B.redSteps B.haltedPoint).card < B.k := by
    have h := B.red_step_limit
    rwa [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
  have hFcard : (F.card : ℝ) ≤ (B.k : ℝ) := by
    exact_mod_cast (Finset.card_le_card hFsub).trans hlt.le
  calc _ ≤ (F.card : ℝ) * (eps B.k / B.k) := hsum1
    _ ≤ (B.k : ℝ) * (eps B.k / B.k) :=
        mul_le_mul_of_nonneg_right hFcard (div_nonneg (eps_nonneg _) hkpos.le)
    _ = eps B.k := by field_simp

end Book

end CGMS

end ZClassRedBound

/-!
### `Y_6_3`

Lean counterpart of Isabelle's `Y_6_3` (`Bounding_Y.thy` lines 116–232), Lemma 6.3:
`∑_{i∈Z_class} (pseq (i-1) - pseq (Suc i)) ≤ 2ε`. This assembles the three bullets proved
separately. `Z_class` splits (as a `Finset`, via `finite_zClass.toFinset`) into the steps whose
`stepperKind` is `dboostStep`, `bblueStep` or `redStep` (exhaustive since
`ZClass ⊆ StepClass{red,bblue,dboost}` by construction). The `dboostStep` piece is empty
(`stepClass_dboostStep_inter_zClass_eq_empty`), and the other two are each bounded by `ε`
(`zclass_bblue_bound`, `zclass_red_bound`); they are summed via `Finset.sum_union` over their
(trivial, by `stepperKind` single-valuedness) disjointness.
-/

section Y63

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Y_6_3`**: `∑_{i∈Z_class} (pseq (i-1) - pseq (Suc i)) ≤ 2ε`. Lean
counterpart of Isabelle's `Y_6_3` (`Bounding_Y.thy` lines 116–232),
closing Lemma 6.3. -/
theorem sum_zClass_pseq_drop_le (big53 : BigRed53 B.μ B.l) (bigblue : BigBlue41 B.μ B.l) :
    ∑ i ∈ B.finite_zClass.toFinset, (B.pseq (i - 1) - B.pseq (i + 1)) ≤ 2 * eps B.k := by
  classical
  set Fd := B.finite_zClass.toFinset.filter (fun i => B.stepperKind i = StepKind.dboostStep)
    with hFddef
  set Fb := B.finite_zClass.toFinset.filter (fun i => B.stepperKind i = StepKind.bblueStep)
    with hFbdef
  set Fr := B.finite_zClass.toFinset.filter (fun i => B.stepperKind i = StepKind.redStep)
    with hFrdef
  have hFdempty : Fd = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
    rw [hFddef, Finset.mem_filter, B.finite_zClass.mem_toFinset] at hi
    have hin : i ∈ B.StepClass {StepKind.dboostStep} ∩ B.zClass :=
      ⟨(B.mem_stepClass_singleton_iff .dboostStep i).mpr hi.2, hi.1⟩
    rwa [B.stepClass_dboostStep_inter_zClass_eq_empty big53] at hin
  have heq : B.finite_zClass.toFinset = Fb ∪ Fr := by
    ext i
    rw [hFbdef, hFrdef]
    simp only [Finset.mem_union, Finset.mem_filter, B.finite_zClass.mem_toFinset]
    refine ⟨fun hi => ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
    have hkind := B.mem_stepClass_iff.mp hi.1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hkind
    rcases hkind with hk | hk | hk
    · exact Or.inr ⟨hi, hk⟩
    · exact Or.inl ⟨hi, hk⟩
    · have hmem : i ∈ Fd := Finset.mem_filter.mpr ⟨(B.finite_zClass.mem_toFinset).mpr hi, hk⟩
      rw [hFdempty] at hmem
      exact absurd hmem (Finset.notMem_empty i)
  have hdisjbr : Disjoint Fb Fr := Finset.disjoint_left.mpr fun i hib hir =>
    absurd ((Finset.mem_filter.mp hib).2.symm.trans (Finset.mem_filter.mp hir).2) (by decide)
  rw [heq, Finset.sum_union hdisjbr]
  linarith [B.zclass_bblue_bound bigblue, B.zclass_red_bound]

end Book

end CGMS

end Y63

/-!
### `ZRaw`, telescoping-sum bound over RBS steps

Infrastructure for Isabelle's `Y_6_2` (`Bounding_Y.thy` lines 374–593): the inner `Z`-family
induction (`Bounding_Y.thy` lines 417–481) bounding how far `pseq` can drop across a run of RBS
(`red_step`/`bblue_step`/`dboost_step`) steps by the sum of the *actual* drops. The bound is
stated directly over a self-contained `ZRaw` (an RBS-membership/density-drop filtered
`Finset.Ioc`, with no `Z_class` or `p0` involvement yet, since that connection is made
separately downstream) and proved by ordinary `ℕ` induction on the number of "gap-2" RBS steps
past a fixed even `j'`, rather than by Isabelle's well-founded `m ↦ m-2` recursion.
-/

section ZRawTelescope

namespace CGMS

namespace Book

variable (B : Book)

open Classical in
/-- **`ZRaw j' n`**: the RBS steps in `(j'+1, n]` at which `pseq`
strictly drops across the step. A range-restricted, `p0`-free
relative of Isabelle's `Z n` (`Bounding_Y.thy` line 417), used as the
induction's own bookkeeping device before it is related to the true
`Z_class` downstream. -/
noncomputable def zRaw (j' n : ℕ) : Finset ℕ :=
  (Finset.Ioc (j' + 1) n).filter (fun i => B.pseq (i + 1) < B.pseq (i - 1) ∧
    i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep})

/-- **Telescoping bound**: starting from an even `j'`, after `t`
"gap-2" RBS steps the total drop in `pseq` from `j'+2` is bounded by
the sum of the actual per-step drops recorded in `ZRaw`. Lean
counterpart of the inductive core of Isabelle's `Y_6_2` proof
(`Bounding_Y.thy` lines 417–481). -/
theorem pseq_telescope_zRaw {j' : ℕ} (hj'even : Even j') (t : ℕ)
    (hmem : (j' + 1 + 2 * t) ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep}) :
    B.pseq (j' + 2) - B.pseq (j' + 1 + 2 * t + 1) ≤
      ∑ i ∈ B.zRaw j' (j' + 1 + 2 * t), (B.pseq (i - 1) - B.pseq (i + 1)) := by
  induction t with
  | zero =>
    have hZempty : B.zRaw j' (j' + 1 + 2 * 0) = ∅ := by
      unfold zRaw
      rw [Finset.Ioc_eq_empty (by omega)]; simp
    rw [hZempty, Finset.sum_empty, show j' + 1 + 2 * 0 + 1 = j' + 2 by omega]
    simp
  | succ t ih =>
    set m := j' + 1 + 2 * t with hmdef
    rw [show j' + 1 + 2 * (t + 1) = m + 2 by rw [hmdef]; ring] at hmem ⊢
    have hm'nothalted : (m + 2) ∉ B.StepClass {StepKind.halted} := fun hh => by
      have h1 := B.mem_stepClass_iff.mp hmem
      rw [(B.mem_stepClass_singleton_iff .halted (m + 2)).mp hh] at h1
      simp at h1
    have hmodd : ¬ Even m := by
      rw [hmdef]
      rintro ⟨r, hr⟩
      obtain ⟨s, hs⟩ := hj'even
      omega
    have hih := ih (B.not_halted_odd_RBS (B.stepClass_not_halted hm'nothalted (by omega)) hmodd)
    have hIoc_split : Finset.Ioc (j' + 1) (m + 2) =
        insert (m + 2) (insert (m + 1) (Finset.Ioc (j' + 1) m)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hPm1false : (m + 1) ∉ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} :=
      fun hc => B.step_odd hc (Nat.even_add_one.mpr hmodd)
    have hZeq_general : B.zRaw j' (m + 2) =
        if B.pseq (m + 2 + 1) < B.pseq (m + 2 - 1) then insert (m + 2) (B.zRaw j' m)
        else B.zRaw j' m := by
      unfold zRaw
      rw [hIoc_split]
      simp only [Finset.filter_insert, hPm1false, and_false, ite_false, hmem, and_true]
    have hm1eq : m + 2 - 1 = m + 1 := by omega
    by_cases hcond : B.pseq (m + 2 + 1) < B.pseq (m + 2 - 1)
    · have hnotin : (m + 2) ∉ B.zRaw j' m := by
        unfold zRaw
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        omega
      rw [hZeq_general, ite_eq_left hcond, Finset.sum_insert hnotin, hm1eq]
      rw [hm1eq] at hcond
      linarith
    · rw [hZeq_general, ite_eq_right hcond]
      rw [hm1eq] at hcond
      linarith [not_lt.mp hcond]

end Book

end CGMS

end ZRawTelescope

/-!
### `Y_6_2` setup: `J`, `j' := Max J`, and the `pseq (j'+2) - 2ε ≤ pseq (Suc j)` bound

Lean counterpart of the first third of Isabelle's `Y_6_2` proof (`Bounding_Y.thy` lines 394–430):
given `j ∈ RBS`, `J := {j'' < j | pseq j'' ≥ p0 ∧ Even j''}` is nonempty (`0 ∈ J`, via
`pseq 0 = p0`) and finite (bounded by `j`, so represented directly as a `Finset` here rather than
Isabelle's `Set` with a separate finiteness argument), giving `j' := Max J` with its defining
properties and maximality. Combined with the induction of `pseq_telescope_zRaw` (connecting
`ZRaw j' j` to the true `Z_class` via `j'`'s own maximality) and `Y_6_3`, this closes the bound
`pseq (j'+2) - 2ε ≤ pseq (Suc j)` (Isabelle's `p2_le_pSuc`, `Bounding_Y.thy` lines 416–430).
-/

section Y62Setup

namespace CGMS

namespace Book

variable (B : Book)

open Classical in
/-- **`Y_6_2`'s `J`-set**: the even, `pseq ≥ p0` indices below `j`.
Represented directly as a `Finset` (bounded by `j`), unlike Isabelle's
`Set`-typed `J`. Lean counterpart of Isabelle's `J`
(`Bounding_Y.thy` line 398). -/
noncomputable def jSet (j : ℕ) : Finset ℕ :=
  (Finset.range j).filter (fun j'' => B.p0 ≤ B.pseq j'' ∧ Even j'')

/-- **`Y_6_2`'s setup**: `j' := Max J` exists with its defining
properties and maximality, and `pseq (j'+2) - 2ε ≤ pseq (Suc j)`. Lean
counterpart of Isabelle's `Y_6_2` proof up through `p2_le_pSuc`
(`Bounding_Y.thy` lines 394–430). -/
theorem y_6_2_setup {j : ℕ} (hjRBS : j ∈ B.StepClass {StepKind.redStep, .bblueStep,
    .dboostStep})
    (big53 : BigRed53 B.μ B.l) (bigblue : BigBlue41 B.μ B.l) :
    ∃ j' : ℕ, j' < j ∧ Even j' ∧ B.p0 ≤ B.pseq j' ∧
      (∀ j'' < j, B.p0 ≤ B.pseq j'' → Even j'' → j'' ≤ j') ∧
      B.pseq (j' + 2) - 2 * eps B.k ≤ B.pseq (j + 1) := by
  classical
  have hjpos : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · exact absurd (h0 ▸ (by decide : Even 0)) (B.step_odd hjRBS)
    · exact hpos
  have h0mem : 0 ∈ B.jSet j := by
    unfold jSet
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hjpos, (B.pseq_zero).ge, by decide⟩
  set j' := (B.jSet j).max' ⟨0, h0mem⟩ with hj'def
  have hj'mem : j' ∈ B.jSet j := Finset.max'_mem _ _
  unfold jSet at hj'mem
  rw [Finset.mem_filter, Finset.mem_range] at hj'mem
  obtain ⟨hj'lt, hj'p0, hj'even⟩ := hj'mem
  have hmax : ∀ j'' < j, B.p0 ≤ B.pseq j'' → Even j'' → j'' ≤ j' := fun j'' hlt hp0 he =>
    Finset.le_max' (B.jSet j) j'' (by
      unfold jSet
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, hp0, he⟩)
  refine ⟨j', hj'lt, hj'even, hj'p0, hmax, ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, j = j' + 1 + 2 * t := by
    obtain ⟨s, hs⟩ := hj'even
    obtain ⟨r, hr⟩ := (Nat.even_or_odd j).resolve_left (B.step_odd hjRBS)
    exact ⟨r - s, by omega⟩
  have htel := B.pseq_telescope_zRaw hj'even t (by rw [← ht]; exact hjRBS)
  rw [← ht] at htel
  have hZsub : B.zRaw j' j ⊆ B.finite_zClass.toFinset := by
    intro i hi
    unfold zRaw at hi
    rw [Finset.mem_filter, Finset.mem_Ioc] at hi
    obtain ⟨⟨hj'1i, hij⟩, hpseqlt, hiRBS⟩ := hi
    have hi1eq : i - 1 + 1 = i := by omega
    have hidreg : (i - 1) ∈ B.StepClass {StepKind.dregStep} :=
      B.dreg_before_step (by rw [hi1eq]; exact hiRBS)
    have him1p0 : B.pseq (i - 1) ≤ B.p0 := by
      by_contra hcon
      have := hmax (i - 1) (by omega) (not_le.mp hcon).le (B.step_even hidreg)
      omega
    rw [B.finite_zClass.mem_toFinset]
    exact ⟨hiRBS, hpseqlt, him1p0⟩
  have hsum_mono : (∑ i ∈ B.zRaw j' j, (B.pseq (i - 1) - B.pseq (i + 1))) ≤
      ∑ i ∈ B.finite_zClass.toFinset, (B.pseq (i - 1) - B.pseq (i + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hZsub fun i hi _ => by
      rw [B.finite_zClass.mem_toFinset] at hi
      linarith [hi.2.1]
  linarith [htel, hsum_mono, B.sum_zClass_pseq_drop_le big53 bigblue]

end Book

end CGMS

end Y62Setup

/-!
### `Y_6_2`, `Y_6_2_halted`

Lean counterpart of Isabelle's `Y_6_2`/`Y_6_2_halted` (`Bounding_Y.thy` lines 374–638), Lemma 6.2:
at any RBS step `j`, `pseq (Suc j) ≥ p0 - 3ε`. This assembles the four parts of the proof
(`pseq_telescope_zRaw`, `y_6_2_setup`, `y_6_2_hgt_bound` and `y_6_2_final_chain`): the trivial
case `pseq (Suc j) ≥ p0` needs only `ε ≥ 0`; the hard case (`pseq (Suc j) < p0`) combines
`y_6_2_setup`'s `pseq (j'+2) - 2ε ≤ pseq (Suc j)` with `y_6_2_final_chain`'s
`p0 - ε ≤ pseq (j'+2)` to get `p0 - 3ε ≤ pseq (Suc j)`. `Y_6_2_halted` specializes this to
`halted_point` via a case split on `halted_point ∈ {0, 1, ≥2}`, using
`not_halted_even_dreg`, `not_halted_odd_RBS` and `step_before_dreg`.
-/

section Y62

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Y_6_2`**: at any RBS step `j`, `pseq (j+1) ≥ p0 - 3ε`. Lean
counterpart of Isabelle's `Y_6_2` (`Bounding_Y.thy` lines 374–593),
closing Lemma 6.2. -/
theorem p0_sub_le_pseq_succ {j : ℕ} (hjRBS : j ∈ B.StepClass {StepKind.redStep, .bblueStep,
    .dboostStep})
    (big53 : BigRed53 B.μ B.l) (bigblue : BigBlue41 B.μ B.l) (bigY65B : BigY65Bblue B.l)
    (hk16 : 16 ≤ B.k) (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2) :
    B.pseq (j + 1) ≥ B.p0 - 3 * eps B.k := by
  by_cases hge : B.p0 ≤ B.pseq (j + 1)
  · linarith [eps_nonneg B.k]
  · push Not at hge
    obtain ⟨j', hj'lt, hj'even, hj'p0, hmax, hp2⟩ := B.y_6_2_setup hjRBS big53 bigblue
    have hfinal := B.y_6_2_final_chain hjRBS hj'lt hj'even hj'p0 hmax hge big53 bigY65B hk16
      big1 big2
    linarith [hp2, hfinal]

/-- **`Y_6_2_halted`**: `pseq halted_point ≥ p0 - 3ε`. Lean
counterpart of Isabelle's `Y_6_2_halted` (`Bounding_Y.thy` lines
596–638). -/
theorem y_6_2_halted (big53 : BigRed53 B.μ B.l) (bigblue : BigBlue41 B.μ B.l)
    (bigY65B : BigY65Bblue B.l) (hk16 : 16 ≤ B.k)
    (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2) :
    B.pseq B.haltedPoint ≥ B.p0 - 3 * eps B.k := by
  rcases Nat.eq_zero_or_pos B.haltedPoint with h0 | hpos
  · rw [h0, B.pseq_zero]
    linarith [eps_nonneg B.k]
  · have hm1nothalted : (B.haltedPoint - 1) ∉ B.StepClass {StepKind.halted} := by
      rw [B.haltedPoint_minimal]; omega
    have heq : B.haltedPoint - 1 + 1 = B.haltedPoint := by omega
    rcases Nat.even_or_odd (B.haltedPoint - 1) with heven | hodd
    · -- `halted_point - 1 ∈ dreg_step`.
      have hstar : B.pseq B.haltedPoint ≥ B.pseq (B.haltedPoint - 1) := by
        have h1 := B.y_6_4_degreeReg (B.not_halted_even_dreg hm1nothalted heven)
        rwa [heq] at h1
      rcases (by omega : B.haltedPoint = 1 ∨ 2 ≤ B.haltedPoint) with h1 | h2
      · rw [show B.haltedPoint - 1 = 0 by omega, B.pseq_zero] at hstar
        linarith [eps_nonneg B.k]
      · have heq2 : B.haltedPoint - 2 + 1 = B.haltedPoint - 1 := by omega
        have hm2RBS : (B.haltedPoint - 2) ∈
            B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} :=
          B.step_before_dreg (by rw [heq2]; exact B.not_halted_even_dreg hm1nothalted heven)
        have hy62 := B.p0_sub_le_pseq_succ hm2RBS big53 bigblue bigY65B hk16 big1 big2
        rw [heq2] at hy62
        linarith
    · -- `halted_point - 1 ∈ RBS`.
      have hm1RBS := B.not_halted_odd_RBS hm1nothalted (by
        obtain ⟨r, hr⟩ := hodd
        rintro ⟨s, hs⟩
        omega)
      have hy62 := B.p0_sub_le_pseq_succ hm1RBS big53 bigblue bigY65B hk16 big1 big2
      rwa [heq] at hy62

end Book

end CGMS

end Y62

/-!
### `Yseq`'s per-step-kind transitions

Lean counterpart of the `Yeq`/`BD_card` steps of Isabelle's `Y_6_1` proof (`Bounding_Y.thy`
lines 691–711): at a red or density-boost step, `ySeq (i+1) = (ySeq i).filter (Red.Adj (cvx i))`,
the *same* formula in both cases, since the two non-`manyBluish` branches of `nextState`
(`Book.thy` lines 805–811) share an identical second (`Y`) component regardless of which of the
two fires. At a big-blue or degree-regularisation step, `Yseq (i+1) = Yseq i` is unchanged; this
is stated here as a standalone fact for reuse.
-/

section YseqTransitions

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- At a red or density-boost step, the termination condition fails, the index is odd and
`Xseq i` is not many-bluish. -/
private lemma RS_step_facts {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep}) :
    ¬ B.TerminationCondition (B.xSeq i) (B.ySeq i) ∧ ¬ Even i ∧ ¬ B.manyBluish (B.xSeq i) := by
  rcases B.mem_stepClass_iff.mp hi with hR | hS
  · obtain ⟨h₁, h₂, h₃, -⟩ := (B.stepperKind_eq_redStep_iff i).mp hR
    exact ⟨h₁, h₂, h₃⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := (B.stepperKind_eq_dboostStep_iff i).mp hS
    exact ⟨h₁, h₂, h₃⟩

/-- **`Yseq` at a red or density-boost step**: `Yseq (i+1) = (Yseq i)
.filter (Red.Adj (cvx i))`. Lean counterpart of Isabelle's `Yeq`
(`Bounding_Y.thy` lines 697–699), stated uniformly for both step
kinds since `nextState`'s two non-`manyBluish` branches share the same
`Y`-component formula. -/
theorem yseq_eq_filter_of_RS {i : ℕ}
    (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep}) :
    B.ySeq (i + 1) = (B.ySeq i).filter (B.Red.Adj (B.cvx i)) := by
  obtain ⟨hnt, hodd, hnb⟩ := B.RS_step_facts hi
  change (B.stepper (i + 1)).2.1 = (B.ySeq i).filter (B.Red.Adj (B.cvx i))
  conv_lhs => unfold stepper
  dsimp only
  split_ifs with hterm'
  · exact absurd hterm' hnt
  · have hnbraw : ¬ B.manyBluish (B.stepper i).1 := hnb
    unfold nextState
    dsimp only
    rw [ite_eq_right hnbraw]
    split_ifs <;> rfl

/-- **`Yseq` at a big-blue step**: `Yseq (i+1) = Yseq i`, unchanged.
Lean counterpart of Isabelle's `BD_card`'s big-blue case
(`Bounding_Y.thy` lines 691–695). -/
theorem yseq_eq_of_bblueStep {i : ℕ} (hi : i ∈ B.StepClass {StepKind.bblueStep}) :
    B.ySeq (i + 1) = B.ySeq i := by
  obtain ⟨hnt, hodd, hmb⟩ := (B.stepperKind_eq_bblueStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .bblueStep i).mp hi)
  change (B.stepper (i + 1)).2.1 = (B.stepper i).2.1
  conv_lhs => unfold stepper
  dsimp only
  split_ifs with hterm'
  · exact absurd hterm' hnt
  · have hmbraw : B.manyBluish (B.stepper i).1 := hmb
    unfold nextState
    dsimp only
    rw [ite_eq_left hmbraw]

/-- **`Yseq` at a degree-regularisation step**: `Yseq (i+1) = Yseq i`,
unchanged. Lean counterpart of Isabelle's `BD_card`'s degree-
regularisation case (`Bounding_Y.thy` lines 691–695). -/
theorem yseq_eq_of_dregStep {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dregStep}) :
    B.ySeq (i + 1) = B.ySeq i := by
  obtain ⟨hnt, heven⟩ := (B.stepperKind_eq_dregStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .dregStep i).mp hi)
  change (B.stepper (i + 1)).2.1 = (B.stepper i).2.1
  conv_lhs => unfold stepper
  dsimp only
  split_ifs with hterm'
  · exact absurd hterm' hnt
  · unfold degreeReg
    rfl

end Book

end CGMS

end YseqTransitions

/-!
### `Y_6_1`'s `RS_card`, `BD_card`

Lean counterpart of Isabelle's `RS_card`/`BD_card` (`Bounding_Y.thy` lines 685–729): the per-step
`Yseq`-cardinality bounds driving `Y_6_1`'s telescoping product. At a `bblue`/`dreg` step, `Yseq`
is unchanged (`BD_card`, immediate from `yseq_eq_of_bblueStep` and `yseq_eq_of_dregStep`). At a
`red`/`dboost` step, `Yseq` shrinks by a factor of at least `p0m := p0 - 2ε^(1/2)` (`RS_card`):
a case split on `i = 1` (direct from `pseq 0 = p0`) vs. `i > 2` (via `Y_6_2` applied at `i-2`)
bounds `p0m ≤ (1-ε^(1/2))·pseq(i-1)`, then `Red_5_8` converts this through the preceding
degree-regularisation step into the actual `Yseq`-shrinkage bound.
-/

section Y61CardBounds

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`BD_card`**: at a big-blue or degree-regularisation step,
`Yseq` is unchanged. Lean counterpart of Isabelle's `BD_card`
(`Bounding_Y.thy` lines 685–689). -/
theorem bd_card {i : ℕ} (hi : B.stepperKind i = .bblueStep ∨ B.stepperKind i = .dregStep) :
    (B.ySeq i).card = (B.ySeq (i + 1)).card := by
  rcases hi with hB | hD
  · rw [B.yseq_eq_of_bblueStep ((B.mem_stepClass_singleton_iff .bblueStep i).mpr hB)]
  · rw [B.yseq_eq_of_dregStep ((B.mem_stepClass_singleton_iff .dregStep i).mpr hD)]

/-- **`RS_card`**: at a red or density-boost step, `Yseq` shrinks by a
factor of at least `p0m := p0 - 2ε^(1/2)`. Lean counterpart of
Isabelle's `RS_card` (`Bounding_Y.thy` lines 697–729). -/
theorem rs_card {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep, .dboostStep})
    (big53 : BigRed53 B.μ B.l) (bigblue : BigBlue41 B.μ B.l) (bigY65B : BigY65Bblue B.l)
    (hk16 : 16 ≤ B.k) (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (big13 : eps B.k ^ ((1 : ℝ) / 2) ≤ 1 / 3) :
    (B.p0 - 2 * eps B.k ^ ((1 : ℝ) / 2)) * (B.ySeq i).card ≤ (B.ySeq (i + 1)).card := by
  have hYeq := B.yseq_eq_filter_of_RS hi
  obtain ⟨hnt, hodd, hnb⟩ := B.RS_step_facts hi
  have hnothalted : i ∉ B.StepClass {StepKind.halted} := fun hh => by
    have h1 := (B.mem_stepClass_singleton_iff .halted i).mp hh
    rcases B.mem_stepClass_iff.mp hi with h | h <;> rw [h] at h1 <;> exact absurd h1 (by decide)
  have hipos : 0 < i := by
    rcases i with _ | n
    · exact absurd (by decide : Even 0) hodd
    · exact Nat.succ_pos n
  have hieq : i - 1 + 1 = i := by omega
  have him1dreg : (i - 1) ∈ B.StepClass {StepKind.dregStep} := by
    apply B.dreg_before_step
    rw [hieq]
    rcases B.mem_stepClass_iff.mp hi with hR | hS
    · exact B.mem_stepClass_iff.mpr (Or.inl hR)
    · exact B.mem_stepClass_iff.mpr (Or.inr (Or.inr hS))
  have hepsnonneg : (0 : ℝ) ≤ eps B.k ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (eps_nonneg B.k) _
  have hp0le1 : B.p0 ≤ 1 := B.p0_le_one
  have heps_sq : eps B.k ^ ((1 : ℝ) / 2) * eps B.k ^ ((1 : ℝ) / 2) = eps B.k := by
    rw [← Real.rpow_add (eps_pos B.toNoCliques.k_pos)]
    norm_num
  -- `p0m ≤ (1 - ε^(1/2)) · pseq(i-1)`.
  have hkey : B.p0 - 2 * eps B.k ^ ((1 : ℝ) / 2) ≤
      (1 - eps B.k ^ ((1 : ℝ) / 2)) * B.pseq (i - 1) := by
    by_cases hi1 : i = 1
    · have hm1eq0 : i - 1 = 0 := by omega
      rw [hm1eq0, B.pseq_zero]
      nlinarith [hp0le1, hepsnonneg, B.p0_pos]
    · have hiodd' : Odd i := (Nat.even_or_odd i).resolve_left hodd
      obtain ⟨r, hr⟩ := hiodd'
      have hi3 : 3 ≤ i := by omega
      have him2nothalted : (i - 2) ∉ B.StepClass {StepKind.halted} :=
        B.stepClass_not_halted hnothalted (by omega)
      have him2odd : ¬ Even (i - 2) := by rintro ⟨s, hs⟩; omega
      have him2RBS : (i - 2) ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} :=
        B.not_halted_odd_RBS him2nothalted him2odd
      have hY62 := B.p0_sub_le_pseq_succ him2RBS big53 bigblue bigY65B hk16 big1 big2
      have heqm2 : i - 2 + 1 = i - 1 := by omega
      rw [heqm2] at hY62
      have hpseqle1 : B.pseq (i - 1) ≤ 1 := by unfold pseq; exact genDensity_le_one B.Red _ _
      nlinarith [hY62, hpseqle1, hepsnonneg, big13, heps_sq]
  -- Convert through `Red_5_8` at the preceding degree-regularisation step.
  have hcvxmem : B.cvx i ∈ B.xSeq i := B.chooseCentralVx_mem hnt hnb
  have hcvxmem' : B.cvx i ∈ B.xSeq (i - 1 + 1) := by rw [hieq]; exact hcvxmem
  have hRed58 := B.card_redNeighbour_ge_of_degreeReg him1dreg hcvxmem'
  rw [hieq] at hRed58
  have hYcardnn : (0 : ℝ) ≤ (B.ySeq i).card := Nat.cast_nonneg _
  have hstep2 : (B.p0 - 2 * eps B.k ^ ((1 : ℝ) / 2)) * (B.ySeq i).card ≤
      (1 - eps B.k ^ ((1 : ℝ) / 2)) * B.pseq (i - 1) * (B.ySeq i).card :=
    mul_le_mul_of_nonneg_right hkey hYcardnn
  rw [hYeq]
  linarith [hstep2, hRed58]

end Book

end CGMS

end Y61CardBounds

/-!
### `Y_6_1`'s telescoping product

Lean counterpart of Isabelle's `ST`/telescoping-product induction and `prod_lessThan_telescope_mult`
usage (`Bounding_Y.thy` lines 731–780): `p0m^(card(redDboostSteps i)) ≤ ∏_{j<i}
card(ySeq(j+1))/card(ySeq j)`
by induction on `i` (using `RS_card` and `BD_card`), together with the general real-valued
telescoping-product identity `∏_{j<n} f(j+1)/f(j) = f(n)/f(0)` (proved directly rather than
located in Mathlib, which only has this for `CommGroup`-valued `f`, not for a field where some
factors could vanish).
-/

section Y61Telescope

namespace CGMS

namespace Book

variable (B : Book)

open Classical in
/-- **`ST i`**: the red/density-boost steps below `i`. Lean
counterpart of Isabelle's `ST` (`Bounding_Y.thy` line 731). -/
noncomputable def redDboostSteps (i : ℕ) : Finset ℕ :=
  (Finset.range i).filter (fun j => B.stepperKind j = .redStep ∨ B.stepperKind j = .dboostStep)


/-- **`Y_6_1`'s telescoping-product induction**: `p0m^(card(ST i)) ≤
∏_{j<i} card(Yseq(j+1))/card(Yseq j)`, for `i ≤ halted_point`. Lean
counterpart of Isabelle's inductive core of `Y_6_1`'s proof
(`Bounding_Y.thy` lines 748–780). -/
theorem st_prod_bound {i : ℕ} (hi : i ≤ B.haltedPoint)
    (big53 : BigRed53 B.μ B.l) (bigblue : BigBlue41 B.μ B.l) (bigY65B : BigY65Bblue B.l)
    (hk16 : 16 ≤ B.k) (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (big13 : eps B.k ^ ((1 : ℝ) / 2) ≤ 1 / 3)
    (hp0Min : 2 * eps B.k ^ ((1 : ℝ) / 2) < B.basis.p0Min) :
    (B.p0 - 2 * eps B.k ^ ((1 : ℝ) / 2)) ^ (B.redDboostSteps i).card ≤
      ∏ j ∈ Finset.range i, (((B.ySeq (j + 1)).card : ℝ) / (B.ySeq j).card) := by
  have hp0mpos : (0 : ℝ) < B.p0 - 2 * eps B.k ^ ((1 : ℝ) / 2) := by
    have := B.p0_ge; linarith [hp0Min, this]
  induction i with
  | zero => simp [redDboostSteps]
  | succ i ih =>
    have hihyp := ih (by omega)
    have hinothalted : i ∉ B.StepClass {StepKind.halted} := by
      rw [B.haltedPoint_minimal]; omega
    have hiYposR : (0 : ℝ) < (B.ySeq i).card := by
      exact_mod_cast B.ySeq_pos_of_not_halted hinothalted
    rw [Finset.prod_range_succ]
    -- Red / density-boost steps: `ST` grows by `i`, and `Yseq` shrinks by at most `p0m`.
    have hRS : (B.stepperKind i = .redStep ∨ B.stepperKind i = .dboostStep) →
        (B.p0 - 2 * eps B.k ^ ((1 : ℝ) / 2)) ^ (B.redDboostSteps (i + 1)).card ≤
          (∏ j ∈ Finset.range i, (((B.ySeq (j + 1)).card : ℝ) / (B.ySeq j).card)) *
            (((B.ySeq (i + 1)).card : ℝ) / (B.ySeq i).card) := fun hcase => by
      have hSTeq : B.redDboostSteps (i + 1) = insert i (B.redDboostSteps i) := by
        unfold redDboostSteps
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hcase]
      have hnotin : i ∉ B.redDboostSteps i := by unfold redDboostSteps; simp
      rw [hSTeq, Finset.card_insert_of_notMem hnotin, pow_succ]
      have hrs := B.rs_card (B.mem_stepClass_iff.mpr (by simpa using hcase)) big53 bigblue bigY65B
        hk16 big1 big2 big13
      exact mul_le_mul hihyp (by rw [le_div_iff₀ hiYposR]; exact hrs) hp0mpos.le
        (Finset.prod_nonneg fun j _ => by positivity)
    -- Big-blue / degree-regularisation steps: `ST` and `Yseq` are unchanged.
    have hBD : (B.stepperKind i = .bblueStep ∨ B.stepperKind i = .dregStep) →
        (B.p0 - 2 * eps B.k ^ ((1 : ℝ) / 2)) ^ (B.redDboostSteps (i + 1)).card ≤
          (∏ j ∈ Finset.range i, (((B.ySeq (j + 1)).card : ℝ) / (B.ySeq j).card)) *
            (((B.ySeq (i + 1)).card : ℝ) / (B.ySeq i).card) := fun hcase => by
      have hSTeq : B.redDboostSteps (i + 1) = B.redDboostSteps i := by
        unfold redDboostSteps
        rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right]
        rintro (h | h) <;> rcases hcase with h' | h' <;> rw [h'] at h <;> exact absurd h (by decide)
      rw [hSTeq, ← B.bd_card hcase, div_self hiYposR.ne', mul_one]
      exact hihyp
    rcases hcase : B.stepperKind i with _ | _ | _ | _ | _
    · exact hRS (Or.inl hcase)
    · exact hBD (Or.inl hcase)
    · exact hRS (Or.inr hcase)
    · exact hBD (Or.inr hcase)
    · exact absurd ((B.mem_stepClass_singleton_iff .halted i).mpr hcase) hinothalted

end Book

end CGMS

end Y61Telescope

/-!
### `Y_6_1`'s `card st ≤ 2k`

Lean counterpart of Isabelle's `st_le_2k` (`Bounding_Y.thy` lines 782–796): `card(ST halted_point)
≤ 2k`, via `ST halted_point = Step_class{red_step, dboost_step}` exactly (every red/dboost step
index is necessarily `< halted_point`) and `red_step_limit`/`dboost_step_limit` (the latter
derived cheaply from the sharper sum bound of `bblue_dboost_step_limit`).
-/

section Y61StCard

namespace CGMS

namespace Book

variable (B : Book)

/-- **`dboost_step_limit`**: `card(Step_class{dboost_step}) < k`. Lean
counterpart of Isabelle's `dboost_step_limit`, derived from `bblue_
dboost_step_limit`'s sum bound. -/
theorem dboost_step_limit :
    (B.StepClass {StepKind.dboostStep}).ncard < B.k := by
  have h := B.bblue_dboost_step_limit
  have hlk : B.l ≤ B.k := B.l_le_k
  omega

/-- **`redDboostSteps halted_point = Step_class{red_step,dboost_step}`** (as
`Finset`/`Set`, via coercion): every red/dboost step index is
necessarily `< halted_point`. -/
theorem st_haltedPoint_coe_eq :
    (↑(B.redDboostSteps B.haltedPoint) : Set ℕ) = B.StepClass {StepKind.redStep, .dboostStep} := by
  unfold redDboostSteps
  ext j
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, B.mem_stepClass_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h => h.2, fun hj => ⟨?_, hj⟩⟩
  refine (B.haltedPoint_minimal j).mp fun hh => ?_
  have h1 := (B.mem_stepClass_singleton_iff .halted j).mp hh
  rcases hj with h | h <;> rw [h] at h1 <;> exact absurd h1 (by decide)

/-- **`card(redDboostSteps halted_point) ≤ 2k`**. Lean counterpart of Isabelle's
`st_le_2k` (`Bounding_Y.thy` lines 782–796). -/
theorem st_haltedPoint_card_le :
    (B.redDboostSteps B.haltedPoint).card ≤ 2 * B.k := by
  have hcard_eq : (B.redDboostSteps B.haltedPoint).card =
      (B.StepClass {StepKind.redStep, .dboostStep}).ncard := by
    rw [← Set.ncard_coe_finset, B.st_haltedPoint_coe_eq]
  have hunion : B.StepClass {StepKind.redStep, .dboostStep} =
      B.StepClass {StepKind.redStep} ∪ B.StepClass {StepKind.dboostStep} := by
    ext m
    simp only [Set.mem_union, mem_stepClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hredFin : (B.StepClass {StepKind.redStep}).Finite := by
    rw [B.stepClass_redStep_eq]; exact (B.redSteps B.haltedPoint).finite_toSet
  have hdboostFin : (B.StepClass {StepKind.dboostStep}).Finite :=
    B.stepClass_bblueDboost_finite.subset (fun i hi =>
      B.mem_stepClass_iff.mpr (Or.inr (B.mem_stepClass_iff.mp hi)))
  have hunionle := Set.ncard_union_le (B.StepClass {StepKind.redStep})
    (B.StepClass {StepKind.dboostStep})
  have hred := B.red_step_limit
  have hdboost := B.dboost_step_limit
  rw [hcard_eq, hunion]
  omega

end Book

end CGMS

end Y61StCard

/-!
### `Y_6_1`

Lean counterpart of Isabelle's `Y_6_1` (`Bounding_Y.thy` lines 671–848), Lemma 6.1:
`card(ySeq halted_point)/card Y0 ≥ 2^(ok_fun_61 p0Min k)·p0^(card st)`. The proof combines
`st_prod_bound` (at `i := halted_point`) with `prod_range_ratio_telescope` to give
`p0m^(card st) ≤ card(ySeq halted_point)/card Y0`. Then `ok_fun_61_works`, two monotonicity steps
(in the base, from `p0 ≥ p0Min`; in the exponent, from `card st ≤ 2k` against a base `≤ 1`) and
`power_mult_distrib`-style algebra give `2^(ok_fun_61 p0Min k)·p0^(card st) ≤ p0m^(card st)`;
combining the two closes the theorem.
-/

section Y61

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Y_6_1`**: `card(Yseq halted_point)/card Y0 ≥ 2^(ok_fun_61 p0Min k)·p0^(card(ST
halted_point))`. Lean counterpart of Isabelle's `Y_6_1` (`Bounding_Y.thy` lines 671–848),
Lemma 6.1. -/
theorem card_ySeq_halted_div_ge (big53 : BigRed53 B.μ B.l) (bigblue : BigBlue41 B.μ B.l) (bigY65B :
    BigY65Bblue B.l)
    (hk16 : 16 ≤ B.k) (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (big13 : eps B.k ^ ((1 : ℝ) / 2) ≤ 1 / 3)
    (hp0Min : 2 * eps B.k ^ ((1 : ℝ) / 2) < B.basis.p0Min) :
    2 ^ okFun61 B.basis.p0Min B.k * B.p0 ^ (B.redDboostSteps B.haltedPoint).card ≤
      (B.ySeq B.haltedPoint).card / (B.Y0.card : ℝ) := by
  have hepshalfnn : (0 : ℝ) ≤ eps B.k ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (eps_nonneg B.k) _
  have hp0Minpos : (0 : ℝ) < B.basis.p0Min := B.basis.p0Min_pos
  have hp0pos : (0 : ℝ) < B.p0 := B.p0_pos
  have hp0ge : B.basis.p0Min ≤ B.p0 := B.p0_ge
  -- Step 1: telescoping the `Yseq`-ratio product down to `ySeq halted_point / Y0`.
  have h0ne : ((B.ySeq 0).card : ℝ) ≠ 0 := by
    rw [B.ySeq_zero]; exact_mod_cast B.card_Y0_pos.ne'
  have htel := prod_range_ratio_telescope (fun j => ((B.ySeq j).card : ℝ)) B.haltedPoint h0ne
    fun j hj => by
      have hnh : j ∉ B.StepClass {StepKind.halted} := by rw [B.haltedPoint_minimal]; exact hj
      exact_mod_cast (B.ySeq_pos_of_not_halted hnh).ne'
  have hstbound := B.st_prod_bound (le_refl B.haltedPoint) big53 bigblue bigY65B hk16 big1 big2
    big13 hp0Min
  rw [htel, B.ySeq_zero] at hstbound
  set n := (B.redDboostSteps B.haltedPoint).card with hndef
  have hstle : n ≤ 2 * B.k := B.st_haltedPoint_card_le
  -- Step 2: `2^(ok_fun_61 p0Min k) · p0^n ≤ p0m^n`.
  have hokeq := okFun61_works hp0Minpos hp0Min
  have hratio_le : 2 * eps B.k ^ ((1 : ℝ) / 2) / B.p0 ≤ 2 * eps B.k ^ ((1 : ℝ) / 2) /
      B.basis.p0Min :=
    div_le_div_of_nonneg_left (by positivity) hp0Minpos hp0ge
  have hbase_mono : (1 - 2 * eps B.k ^ ((1 : ℝ) / 2) / B.basis.p0Min) ≤
      (1 - 2 * eps B.k ^ ((1 : ℝ) / 2) / B.p0) := by linarith [hratio_le]
  have hbase1nn : (0 : ℝ) ≤ 1 - 2 * eps B.k ^ ((1 : ℝ) / 2) / B.basis.p0Min := by
    rw [sub_nonneg, div_le_one hp0Minpos]; linarith [hp0Min]
  have hbase2le1 : (1 - 2 * eps B.k ^ ((1 : ℝ) / 2) / B.p0) ≤ 1 := by
    have : (0 : ℝ) ≤ 2 * eps B.k ^ ((1 : ℝ) / 2) / B.p0 := by positivity
    linarith
  have hbase2nn : (0 : ℝ) ≤ 1 - 2 * eps B.k ^ ((1 : ℝ) / 2) / B.p0 := by linarith
  have hstep1 : (1 - 2 * eps B.k ^ ((1 : ℝ) / 2) / B.basis.p0Min) ^ (2 * B.k) ≤
      (1 - 2 * eps B.k ^ ((1 : ℝ) / 2) / B.p0) ^ n :=
    (pow_le_pow_left₀ hbase1nn hbase_mono (2 * B.k)).trans
      (pow_le_pow_of_le_one hbase2nn hbase2le1 hstle)
  have halgebra : (1 - 2 * eps B.k ^ ((1 : ℝ) / 2) / B.p0) ^ n * B.p0 ^ n =
      (B.p0 - 2 * eps B.k ^ ((1 : ℝ) / 2)) ^ n := by
    rw [← mul_pow]
    congr 1
    field_simp
  have hstep3 : 2 ^ okFun61 B.basis.p0Min B.k * B.p0 ^ n ≤
      (B.p0 - 2 * eps B.k ^ ((1 : ℝ) / 2)) ^ n := by
    rw [hokeq, ← halgebra]
    exact mul_le_mul_of_nonneg_right hstep1 (by positivity)
  linarith [hstep3, hstbound]

end Book

end CGMS

end Y61
