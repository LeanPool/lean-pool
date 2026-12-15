/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.RedSteps.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import LeanPool.CGMS.BigBlueSteps.StepLimit
import LeanPool.CGMS.RedSteps.Neighbourhoods
import LeanPool.CGMS.RedSteps.Lemma
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Lemma

/-!
# Bounding the density of `Y`: Lemmas 6.4 and 6.5, and the `Z` class

This file proves the step-by-step estimates on the red density `pseq i` and its height
`hgt (pseq i)` along the step sequence of a book `B`. Lemma 6.4 bounds how much `pseq` can drop at
each kind of step (red, big blue, degree regularisation, density boost); Lemma 6.5 turns these
into bounds on the change of the height. The file also contains the two intermediate chains of the
proof of Lemma 6.2 (the height bound `hgt (pseq j') ≤ 1 + 2·ε^(-1/2)` and the final inequality
`p0 - ε ≤ pseq (j'+2)`), and the set `ZClass` of steps at which the density drops below its
initial value `p0`, together with its finiteness and the contribution of the big-blue steps in it
(part of Lemma 6.3).

This file translates part of the Isabelle theory `Bounding_Y.thy` (lines 23–656) from L. C.
Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.okFun61`, `CGMS.okFun61_works`: the correction exponent in Lemma 6.1.
* `CGMS.Book.pseq_succ_ge_of_redStep`, `CGMS.Book.y_6_4_degreeReg`,
  `CGMS.Book.pseq_succ_ge_of_bblueStep`,
  `CGMS.Book.y_6_4_dbooSt`: the four parts of Lemma 6.4.
* `CGMS.Book.hgt_succ_ge_of_redStep`, `CGMS.Book.hgt_succ_ge_of_bblueStep`,
  `CGMS.Book.y_6_5_degreeReg`,
  `CGMS.Book.y_6_5_dbooSt`: the four parts of Lemma 6.5.
* `CGMS.Book.y_6_2_hgt_bound`, `CGMS.Book.y_6_2_final_chain`: the two chains in the proof of
  Lemma 6.2.
* `CGMS.Book.zClass`, `CGMS.Book.finite_zClass`: the steps where the density drops below `p0`.
* `CGMS.Book.zclass_bblue_bound`: the big-blue contribution of `ZClass`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `ok_fun_61`, `ok_fun_61_works`

Lean counterpart of Isabelle's `ok_fun_61`/`ok_fun_61_works` (`Bounding_Y.thy` lines 642–652, in
the `P0_min`-locale context, matched here by taking `p0Min` as an explicit real parameter rather
than a fixed locale constant, as in `BookBasis.p0Min`): the correction exponent for `Y_6_1`'s
multiplicative `Yseq`-shrinkage bound. `ok_fun_61_works` is a pure algebraic identity
(`Real.rpow_logb`), not Isabelle's asymptotic fact `ok_fun_61 ∈ o(real)` (`Bounding_Y.thy`
lines 654–656); the bound the proof needs is `CGMS.eventually_hok111`
(`CGMS/Main/Numerics.lean`).
-/

section OkFun61

namespace CGMS

/-- **`ok_fun_61`**: the correction exponent for `Y_6_1`'s bound.
Lean counterpart of Isabelle's `ok_fun_61` (`Bounding_Y.thy` line
647). -/
@[expose] noncomputable def okFun61 (p0Min : ℝ) (k : ℕ) : ℝ :=
  (2 * (k : ℝ)) * Real.logb 2 (1 - 2 * eps k ^ ((1 : ℝ) / 2) / p0Min)

/-- **`ok_fun_61_works`**: `2 ^ ok_fun_61 p0Min k = (1 - 2ε^(1/2)/p0Min)
^ (2k)`. Lean counterpart of Isabelle's `ok_fun_61_works`
(`Bounding_Y.thy` lines 649–652). -/
theorem okFun61_works {p0Min : ℝ} (hp0Minpos : 0 < p0Min) {k : ℕ}
    (hp0 : 2 * eps k ^ ((1 : ℝ) / 2) < p0Min) :
    (2 : ℝ) ^ okFun61 p0Min k = (1 - 2 * eps k ^ ((1 : ℝ) / 2) / p0Min) ^ (2 * k) := by
  unfold okFun61
  have hxpos : (0 : ℝ) < 1 - 2 * eps k ^ ((1 : ℝ) / 2) / p0Min := by
    rw [sub_pos, div_lt_one hp0Minpos]; exact hp0
  have h1 : (2 : ℝ) ^ (2 * (k : ℝ) * Real.logb 2 (1 - 2 * eps k ^ ((1 : ℝ) / 2) / p0Min)) =
      ((2 : ℝ) ^ Real.logb 2 (1 - 2 * eps k ^ ((1 : ℝ) / 2) / p0Min)) ^ (2 * k : ℕ) := by
    rw [← Real.rpow_natCast _ (2 * k), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [h1, Real.rpow_logb (by norm_num) (by norm_num) hxpos]

end CGMS

end OkFun61

/-!
### `Y_6_4_Red`

Lean counterpart of Isabelle's `Y_6_4_Red` (`Bounding_Y.thy` lines 23–28): at a red step `i`,
`pseq (i+1) ≥ pseq i - alpha (hgt (pseq i))`. This follows directly from `Reddish`'s definition
and `stepperKind_eq_redStep_iff`, in the same way as `Red_5_2` for the density-boost case, but
more simply, since a red step's next state is *defined* by `Reddish` holding (there is no need to
invoke the full case split of `Red_5_1`).
-/

section Y64Red

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Y_6_4_Red`**: at a red step `i`, `pseq (i+1) ≥ pseq i -
alpha (hgt (pseq i))`. Lean counterpart of Isabelle's `Y_6_4_Red`
(`Bounding_Y.thy` lines 23–28). -/
theorem pseq_succ_ge_of_redStep {i : ℕ} (hi : i ∈ B.StepClass {StepKind.redStep}) :
    B.pseq (i + 1) ≥ B.pseq i - B.alpha (B.hgt (B.pseq i)) := by
  obtain ⟨hnt, hodd, hmb, hred⟩ := (B.stepperKind_eq_redStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .redStep i).mp hi)
  set X := B.xSeq i with hXdef
  set Y := B.ySeq i with hYdef
  set x := B.cvx i with hxdef
  have hxeq : x = B.chooseCentralVx X Y := by rw [hxdef, hXdef, hYdef]; rfl
  have hpeq : B.pseq i = genDensity B.Red X Y := rfl
  have hred' : B.Reddish X Y (genDensity B.Red X Y) x := by rw [hxeq]; exact hred
  have hReddish : genDensity B.Red X Y - B.alpha (B.hgt (genDensity B.Red X Y)) ≤
      genDensity B.Red (X.filter (B.Red.Adj x)) (Y.filter (B.Red.Adj x)) := hred'
  have hXsucc : B.xSeq (i + 1) = X.filter (B.Red.Adj x) := by
    change (B.stepper (i + 1)).1 = X.filter (B.Red.Adj x)
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · unfold nextState
      dsimp only
      split_ifs with hmb' hred''
      · exact absurd hmb' hmb
      · rfl
      · exact absurd hred' hred''
  have hYsucc : B.ySeq (i + 1) = Y.filter (B.Red.Adj x) := by
    change (B.stepper (i + 1)).2.1 = Y.filter (B.Red.Adj x)
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · unfold nextState
      dsimp only
      split_ifs with hmb' hred''
      · exact absurd hmb' hmb
      · rfl
      · exact absurd hred' hred''
  have hpsucceq : B.pseq (i + 1) =
      genDensity B.Red (X.filter (B.Red.Adj x)) (Y.filter (B.Red.Adj x)) := by
    change genDensity B.Red (B.xSeq (i + 1)) (B.ySeq (i + 1)) = _
    rw [hXsucc, hYsucc]
  rw [hpeq, hpsucceq]
  linarith [hReddish]

end Book

end CGMS

end Y64Red

/-!
### `Y_6_4_DegreeReg`

Lean counterpart of Isabelle's `Y_6_4_DegreeReg` (`Bounding_Y.thy` lines 30–34): at a
degree-regularisation step `i`, `pseq (i+1) ≥ pseq i`. This follows directly from
`genDensity_xDegreeReg_ge` (the counterpart of `red_density_X_degree_reg_ge` in `Book.thy`) once
`xSeq (i+1) = X_degree_reg (xSeq i) (ySeq i)` and `Yseq (i+1) = Yseq i` are established via the
`dreg_step` branch of `stepper`.
-/

section Y64DegreeReg

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Y_6_4_DegreeReg`**: at a degree-regularisation step `i`, `pseq
(i+1) ≥ pseq i`. Lean counterpart of Isabelle's `Y_6_4_DegreeReg`
(`Bounding_Y.thy` lines 30–34). -/
theorem y_6_4_degreeReg {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dregStep}) :
    B.pseq (i + 1) ≥ B.pseq i := by
  obtain ⟨hnt, heven⟩ := (B.stepperKind_eq_dregStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .dregStep i).mp hi)
  have hXsucc : B.xSeq (i + 1) = B.xDegreeReg (B.xSeq i) (B.ySeq i) := by
    change (B.stepper (i + 1)).1 = B.xDegreeReg (B.stepper i).1 (B.stepper i).2.1
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · unfold degreeReg
      rfl
  have hYsucc : B.ySeq (i + 1) = B.ySeq i := by
    change (B.stepper (i + 1)).2.1 = (B.stepper i).2.1
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · unfold degreeReg
      rfl
  change genDensity B.Red (B.xSeq (i + 1)) (B.ySeq (i + 1)) ≥ genDensity B.Red (B.xSeq i) (B.ySeq i)
  rw [hXsucc, hYsucc]
  exact B.genDensity_xDegreeReg_ge

end Book

end CGMS

end Y64DegreeReg

/-!
### `Y_6_4_Bblue`

Lean counterpart of Isabelle's `Y_6_4_Bblue` (`Bounding_Y.thy` lines 36–94), the last of
Lemma 6.4's three parts: at a big-blue step `i`, `pseq (i+1) ≥ pseq (i-1) -
ε^(-1/2)·alpha(hgt(pseq(i-1)))`. Route: `Xseq i = X_degree_reg (Xseq(i-1))(Yseq(i-1))` (the
preceding `dreg_step`, as in `y_6_4_degreeReg`), so every vertex of `Xseq i` — in particular every
vertex of the chosen blue book's `T := (chooseBlueBook (xSeq i)).2`, which is `Xseq(i+1)` exactly
— satisfies `RedDense (Yseq i) (pseq (i-1)) ·`. Summing this bound over `T` and converting to an
`edgeCard` (the same `edgeWeight`-sum-to-`edgeCard` shape as in `Red_5_1`, but over `RedDense`
instead of `edgeWeight`) gives `pseq (i-1) - ε^(-1/2)·alpha(hgt(pseq(i-1))) ≤ genDensity Red T
(Yseq i) = pseq (i+1)`.
-/

section Y64Bblue

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Y_6_4_Bblue`**: at a big-blue step `i`, `pseq (i+1) ≥ pseq (i-1)
- ε^(-1/2)·alpha(hgt(pseq(i-1)))`. Lean counterpart of Isabelle's
`Y_6_4_Bblue` (`Bounding_Y.thy` lines 36–94). -/
theorem pseq_succ_ge_of_bblueStep {i : ℕ} (hi : i ∈ B.StepClass {StepKind.bblueStep}) :
    B.pseq (i + 1) ≥ B.pseq (i - 1) - eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt (B.pseq (i - 1))) :=
        by
  classical
  obtain ⟨hnt, hodd, hmb⟩ := (B.stepperKind_eq_bblueStep_iff i).mp
    ((B.mem_stepClass_singleton_iff .bblueStep i).mp hi)
  set X := B.xSeq i with hXdef
  set Y := B.ySeq i with hYdef
  have hXsucc : B.xSeq (i + 1) = (B.chooseBlueBook X).2 := by
    change (B.stepper (i + 1)).1 = (B.chooseBlueBook X).2
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · have hmbraw : B.manyBluish (B.stepper i).1 := hmb
      unfold nextState
      dsimp only
      rw [ite_eq_left hmbraw]
      rfl
  have hYsucc : B.ySeq (i + 1) = Y := by
    change (B.stepper (i + 1)).2.1 = (B.stepper i).2.1
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm'
    · exact absurd hterm' hnt
    · have hmbraw : B.manyBluish (B.stepper i).1 := hmb
      unfold nextState
      dsimp only
      rw [ite_eq_left hmbraw]
  -- The preceding degree-regularisation step.
  have hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} :=
    B.mem_stepClass_iff.mpr (Or.inr (Or.inl (B.mem_stepClass_iff.mp hi)))
  have hipos : 0 < i := by
    rcases i with _ | n
    · exact absurd (by decide : Even 0) (B.step_odd hiRBS)
    · exact Nat.succ_pos n
  have hieq : i - 1 + 1 = i := by omega
  have him1 : (i - 1) ∈ B.StepClass {StepKind.dregStep} :=
    B.dreg_before_step (by rw [hieq]; exact hiRBS)
  obtain ⟨hnt', heven'⟩ := (B.stepperKind_eq_dregStep_iff (i - 1)).mp
    ((B.mem_stepClass_singleton_iff .dregStep (i - 1)).mp him1)
  have hXeq : X = B.xDegreeReg (B.xSeq (i - 1)) (B.ySeq (i - 1)) := by
    rw [hXdef, ← hieq]
    change (B.stepper (i - 1 + 1)).1 = B.xDegreeReg (B.stepper (i - 1)).1 (B.stepper (i - 1)).2.1
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm''
    · exact absurd hterm'' hnt'
    · unfold degreeReg
      rfl
  have hYeq : Y = B.ySeq (i - 1) := by
    rw [hYdef, ← hieq]
    change (B.stepper (i - 1 + 1)).2.1 = (B.stepper (i - 1)).2.1
    conv_lhs => unfold stepper
    dsimp only
    split_ifs with hterm''
    · exact absurd hterm'' hnt'
    · unfold degreeReg
      rfl
  set pm1 := B.pseq (i - 1) with hpm1def
  set a1 := B.alpha (B.hgt pm1) with ha1def
  -- `i-1 ∉ halted`, hence `Yseq (i-1) ≠ ∅`.
  have hnothalted_im1 : (i - 1) ∉ B.StepClass {StepKind.halted} := fun hh => by
    have h1 := (B.mem_stepClass_singleton_iff .dregStep (i - 1)).mp him1
    rw [(B.mem_stepClass_singleton_iff .halted (i - 1)).mp hh] at h1
    exact absurd h1 (by decide)
  have hY0 : Y.card ≠ 0 := by
    rw [hYeq]; exact (B.ySeq_pos_of_not_halted hnothalted_im1).ne'
  -- Every vertex of `T ⊆ X` is `RedDense Y pm1`.
  set T := (B.chooseBlueBook X).2 with hTdef
  have hgood : B.goodBlueBook X ((B.chooseBlueBook X).1, T) := (B.chooseBlueBook_spec X).1
  have hTred : ∀ x ∈ T, B.RedDense Y pm1 x := fun x hxT => by
    have hxX := hgood.2.2.1 hxT
    rw [hXeq] at hxX
    unfold xDegreeReg at hxX
    rw [Finset.mem_filter] at hxX
    rw [hYeq]
    exact hxX.2
  have hXcardposR : (0 : ℝ) < (X.card : ℝ) := by
    unfold TerminationCondition at hnt
    push Not at hnt
    exact_mod_cast (Nat.zero_le _).trans_lt hnt.1
  have hTcardposR : (0 : ℝ) < (T.card : ℝ) :=
    lt_of_lt_of_le (by have := B.mu_pos; positivity) hgood.2.2.2
  -- Sum the `RedDense` bound over `T`, convert to `edgeCard`, then to `genDensity`.
  have hsum1 : (∑ _x ∈ T, (pm1 - eps B.k ^ ((-1 : ℝ) / 2) * a1) * (Y.card : ℝ)) ≤
      ∑ x ∈ T, ((Y.filter (B.Red.Adj x)).card : ℝ) :=
    Finset.sum_le_sum fun x hx => hTred x hx
  rw [Finset.sum_const, nsmul_eq_mul] at hsum1
  have hedgeeq : (∑ x ∈ T, ((Y.filter (B.Red.Adj x)).card : ℝ)) = (edgeCard B.Red T Y : ℝ) := by
    unfold edgeCard
    push_cast
    rfl
  have hYcardR : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hY0
  have hedgeeq2 : (edgeCard B.Red T Y : ℝ) = genDensity B.Red T Y * T.card * Y.card := by
    unfold genDensity
    field_simp
  rw [hedgeeq, hedgeeq2] at hsum1
  have hfinal : pm1 - eps B.k ^ ((-1 : ℝ) / 2) * a1 ≤ genDensity B.Red T Y := by
    nlinarith [hsum1, mul_pos hTcardposR hYcardR]
  have hpsucceq : B.pseq (i + 1) = genDensity B.Red T Y := by
    change genDensity B.Red (B.xSeq (i + 1)) (B.ySeq (i + 1)) = genDensity B.Red T Y
    rw [hXsucc, hYsucc]
  rw [hpsucceq]
  exact hfinal

end Book

end CGMS

end Y64Bblue

/-!
### `Y_6_5_Red`

Lean counterpart of Isabelle's `Y_6_5_Red` (`Bounding_Y.thy` lines 236–271), the first (and most
involved) part of Lemma 6.5: at a red step `i` with `k ≥ 16`, `hgt (pseq (Suc i)) ≥ hgt (pseq i) -
2`. Route: trivial when `hgt (pseq i) ≤ 3` (since `hgt` is always positive); otherwise an explicit
`qfun`-algebra chain, `qfun (hi-3) ≤ qfun (hi-1) - alpha hi < pseq i - alpha hi ≤ pseq (Suc i)`
(the last step is `Y_6_4_Red`), gives `qfun (hi-3) < pseq (Suc i)`, and `hgt_gt_of_qfun_lt`
converts this to the height bound.
-/

section Y65Red

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Y_6_5_Red`**: at a red step `i` with `k ≥ 16`, `hgt (pseq
(i+1)) ≥ hgt (pseq i) - 2`. Lean counterpart of Isabelle's `Y_6_5_Red`
(`Bounding_Y.thy` lines 236–271). -/
theorem hgt_succ_ge_of_redStep {i : ℕ} (hi_mem : i ∈ B.StepClass {StepKind.redStep}) (hk16 : 16 ≤
    B.k) :
    B.hgt (B.pseq (i + 1)) ≥ B.hgt (B.pseq i) - 2 := by
  set hi := B.hgt (B.pseq i) with hidef
  by_cases hcase : hi ≤ 3
  · have h1 : 1 ≤ B.hgt (B.pseq (i + 1)) := B.hgt_pos _
    omega
  · push Not at hcase
    have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast (by omega : 0 < B.k)
    have hepsnonneg : (0 : ℝ) ≤ eps B.k := eps_nonneg B.k
    have heps_le_half : eps B.k ≤ 1 / 2 := by
      have h16 : (16 : ℝ) ^ ((-1 : ℝ) / 4) = 1 / 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h16]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hk16) (by norm_num)
    -- `1/(1+ε)^2 ≤ 1 - ε`.
    have h1meps : 1 / (1 + eps B.k) ^ 2 ≤ 1 - eps B.k := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ 1 - eps B.k - eps B.k ^ 2 := by nlinarith
      nlinarith [mul_nonneg hepsnonneg this]
    have hA : (1 + eps B.k) ^ hi = (1 + eps B.k) * (1 + eps B.k) ^ (hi - 1) := by
      rw [← pow_succ']; congr 1; omega
    set y := (1 + eps B.k) ^ (hi - 1) with hydef
    have hB : (1 + eps B.k) ^ (hi - 3) = 1 / (1 + eps B.k) ^ 2 * y := by
      rw [hydef, show hi - 1 = (hi - 3) + 2 by omega, pow_add]
      field_simp
    have hypos : 0 ≤ y := by rw [hydef]; positivity
    have hqdiff : B.qfun (hi - 1) - (B.qfun hi - B.qfun (hi - 1)) - B.qfun (hi - 3) =
        ((1 - eps B.k) * y - 1 / (1 + eps B.k) ^ 2 * y) / B.k := by
      unfold qfun qfunBase
      rw [hA, hB]
      field_simp
      ring
    have hfrac_nonneg : 0 ≤ ((1 - eps B.k) * y - 1 / (1 + eps B.k) ^ 2 * y) / B.k :=
      div_nonneg (by nlinarith [mul_le_mul_of_nonneg_right h1meps hypos]) hkpos.le
    have lesspi : B.qfun (hi - 1) < B.pseq i :=
      B.qfun_lt_of_lt_hgt (by omega) (by rw [← hidef]; omega)
    have halpha_eq : B.alpha hi = B.qfun hi - B.qfun (hi - 1) := rfl
    have h4red := B.pseq_succ_ge_of_redStep hi_mem
    rw [← hidef] at h4red
    have hqfun_lt : B.qfun (hi - 3) < B.pseq (i + 1) := by linarith
    have hgt3lt : hi - 3 < B.hgt (B.pseq (i + 1)) := B.hgt_gt_of_qfun_lt hqfun_lt
    omega

end Book

end CGMS

end Y65Red

/-!
### `Big_Y_6_5_Bblue`, `Y_6_5_Bblue`

Lean counterpart of Isabelle's `Big_Y_6_5_Bblue`/`Y_6_5_Bblue` (`Bounding_Y.thy` lines 283–330),
the last part of Lemma 6.5: at a big-blue step `i`, `hgt (pseq (Suc i)) ≥ hgt (pseq (i-1)) - 2·κ`
(`κ := ε^(-1/2)`, real-valued since `κ` need not be an integer). Isabelle's `Big_Y_6_5_Bblue`
(the `∀∞l` existence of the needed size bound) is proved there via the `real_asymp` tactic on a
tight asymptotic inequality (both sides of `Big_Y_6_5_Bblue`'s defining inequality tend
to `1`). Here `Y_6_5_Bblue` takes `BigY65Bblue B.l` as a hypothesis, as Isabelle's lemma does;
the eventual fact `Big_Y_6_5_Bblue` is `CGMS.eventually_Y65` (`CGMS/Main/SizeConditions.lean`).
-/

section Y65Bblue

namespace CGMS

/-- **`Big_Y_6_5_Bblue`**: the size requirement `Y_6_5_Bblue` needs.
Lean counterpart of Isabelle's `Big_Y_6_5_Bblue` (`Bounding_Y.thy`
lines 283–284). -/
@[expose] def BigY65Bblue (l : ℕ) : Prop :=
  ∀ k : ℕ, l ≤ k →
    (1 + eps k) ^ (-(⌊2 * eps k ^ ((-1 : ℝ) / 2)⌋₊ : ℝ)) ≤ 1 - eps k ^ ((1 : ℝ) / 2)

namespace Book

variable (B : Book)

/-- **`Y_6_5_Bblue`**: at a big-blue step `i`, `hgt (pseq (i+1)) ≥ hgt
(pseq (i-1)) - 2·ε^(-1/2)` (as reals). Lean counterpart of Isabelle's
`Y_6_5_Bblue` (`Bounding_Y.thy` lines 291–330), the last part of
Lemma 6.5. -/
theorem hgt_succ_ge_of_bblueStep {i : ℕ} (hi_mem : i ∈ B.StepClass {StepKind.bblueStep})
    (big : BigY65Bblue B.l) :
    (B.hgt (B.pseq (i + 1)) : ℝ) ≥
      (B.hgt (B.pseq (i - 1)) : ℝ) - 2 * eps B.k ^ ((-1 : ℝ) / 2) := by
  set h := B.hgt (B.pseq (i - 1)) with hdef
  set κ := eps B.k ^ ((-1 : ℝ) / 2) with hκdef
  by_cases hcase : (h : ℝ) > 2 * κ + 1
  · have hκnonneg : (0 : ℝ) ≤ κ := Real.rpow_nonneg (eps_nonneg B.k) _
    have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
    have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
    have hep1pos : (0 : ℝ) < 1 + eps B.k := by linarith
    have hh1pos : 0 < h - 1 := by
      have : 1 < h := by exact_mod_cast (by linarith : (1 : ℝ) < h)
      omega
    have hgtr : B.qfun (h - 1) < B.pseq (i - 1) :=
      B.qfun_lt_of_lt_hgt hh1pos (by rw [← hdef]; omega)
    have hkappa_eps_eq : κ * eps B.k = eps B.k ^ ((1 : ℝ) / 2) := by
      rw [hκdef, ← Real.rpow_add_one hepspos.ne']
      norm_num
    -- `qfun (h-1) - ε^(1/2)(1+ε)^(h-1)/k < pseq (i-1) - κ·alpha h ≤ pseq (i+1)`.
    have hstepA : B.qfun (h - 1) - eps B.k ^ ((1 : ℝ) / 2) * (1 + eps B.k) ^ (h - 1) / B.k <
        B.pseq (i + 1) := by
      have hbblue := B.pseq_succ_ge_of_bblueStep hi_mem
      rw [← hdef, ← hκdef, B.alpha_eq (by omega : 0 < h)] at hbblue
      have : κ * (eps B.k * (1 + eps B.k) ^ (h - 1) / B.k) =
          eps B.k ^ ((1 : ℝ) / 2) * (1 + eps B.k) ^ (h - 1) / B.k := by
        rw [← hkappa_eps_eq]; ring
      rw [this] at hbblue
      linarith [hbblue, hgtr]
    set n := ⌊2 * κ⌋₊ with hndef
    have hnR : (n : ℝ) ≤ 2 * κ := Nat.floor_le (by linarith)
    have hnlth : n < h := by exact_mod_cast (by linarith : (n : ℝ) < (h : ℝ))
    have hexp_le : (1 + eps B.k) ^ (h - n - 1) ≤
        (1 - eps B.k ^ ((1 : ℝ) / 2)) * (1 + eps B.k) ^ (h - 1) := by
      have hexp_eq : (1 + eps B.k) ^ (h - n - 1) =
          (1 + eps B.k) ^ (h - 1) * (1 + eps B.k) ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg hep1pos.le, Real.rpow_natCast,
          eq_mul_inv_iff_mul_eq₀ (pow_pos hep1pos n).ne', ← pow_add]
        congr 1
        omega
      rw [hexp_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [← hndef] using big B.k B.l_le_k) (by positivity)
    have hqfun_le : B.qfun (h - n - 1) ≤
        B.qfun (h - 1) - eps B.k ^ ((1 : ℝ) / 2) * (1 + eps B.k) ^ (h - 1) / B.k := by
      have hdiff_eq : B.qfun (h - 1) - eps B.k ^ ((1 : ℝ) / 2) * (1 + eps B.k) ^ (h - 1) / B.k -
          B.qfun (h - n - 1) =
          ((1 - eps B.k ^ ((1 : ℝ) / 2)) * (1 + eps B.k) ^ (h - 1) -
            (1 + eps B.k) ^ (h - n - 1)) / B.k := by
        unfold qfun qfunBase
        field_simp
        ring
      have := div_nonneg (sub_nonneg.mpr hexp_le) hkpos.le
      linarith
    have hgt_gt : h - n - 1 < B.hgt (B.pseq (i + 1)) :=
      B.hgt_gt_of_qfun_lt (by linarith)
    have hcastR : ((h - n : ℕ) : ℝ) ≤ (B.hgt (B.pseq (i + 1)) : ℝ) := by
      exact_mod_cast (by omega : h - n ≤ B.hgt (B.pseq (i + 1)))
    rw [Nat.cast_sub hnlth.le] at hcastR
    linarith
  · push Not at hcase
    have h1 : (1 : ℝ) ≤ (B.hgt (B.pseq (i + 1)) : ℝ) := by exact_mod_cast B.hgt_pos (B.pseq (i + 1))
    linarith

end Book

end CGMS

end Y65Bblue

/-!
### `Y_6_5_DegreeReg`, `Y_6_5_dbooSt`

Lean counterpart of Isabelle's `Y_6_5_DegreeReg`/`Y_6_5_dbooSt` (`Bounding_Y.thy` lines 273–281),
the first two (near-immediate) parts of Lemma 6.5: at a degree-regularisation step (resp.
density-boost step), `hgt (pseq (Suc i)) ≥ hgt (pseq i)`. This follows directly from `hgt_mono`
applied to the already-proved `pseq (Suc i) ≥ pseq i` of `Y_6_4_DegreeReg` (resp. `Red_5_3`).
-/

section Y65DegreeRegDbooSt

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Y_6_5_DegreeReg`**: at a degree-regularisation step `i`, `hgt
(pseq (i+1)) ≥ hgt (pseq i)`. Lean counterpart of Isabelle's `Y_6_5_
DegreeReg` (`Bounding_Y.thy` lines 273–276). -/
theorem y_6_5_degreeReg {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dregStep}) :
    B.hgt (B.pseq (i + 1)) ≥ B.hgt (B.pseq i) :=
  B.hgt_mono (B.y_6_4_degreeReg hi)

/-- **`Y_6_5_dbooSt`**: at a density-boost step `i`, `hgt (pseq (i+1))
≥ hgt (pseq i)`. Lean counterpart of Isabelle's `Y_6_5_dbooSt`
(`Bounding_Y.thy` lines 278–281). -/
theorem y_6_5_dbooSt {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dboostStep})
    (big : BigRed53 B.μ B.l) :
    B.hgt (B.pseq (i + 1)) ≥ B.hgt (B.pseq i) :=
  B.hgt_mono (B.pseq_le_succ_and_beta_ge_of_dboostStep hi big).1

end Book

end CGMS

end Y65DegreeRegDbooSt

/-!
### `Y_6_2`'s first height bound: `hgt (pseq j') ≤ 1 + 2·ε^(-1/2)`

Lean counterpart of the second third of Isabelle's `Y_6_2` proof (`Bounding_Y.thy` lines 431–462):
given `j'` (as constructed by `y_6_2_setup`) and `pseq (Suc j) < p0` (the `False` branch of the
outer `Y_6_2` case split), `Suc j' ∈ RBS` (from the contrapositive of `j' < j` and the
upward-closure of halting), and `pseq (j'+2) < p0` (either via `j'`'s own maximality, when
`j'+2 < j`, or directly from `pseq (Suc j) < p0` in the boundary case `j'+2 = j+1`), hence
`hgt (pseq (j'+2)) ≤ 1`. Combined with a three-way case split on the step kind of `Suc j'`
(`Y_6_5_DegreeReg` and `Y_6_5_Red` for the red case, `Y_6_5_Bblue` directly for the bblue case,
monotonicity for the dboost case) this gives `hgt (pseq j') ≤ hgt (pseq (j'+2)) + 2·ε^(-1/2)`,
hence the stated bound.
-/

section Y62HgtBound

namespace CGMS

namespace Book

variable (B : Book)

/-- The common set-up of `y_6_2_hgt_bound` and `y_6_2_final_chain`: step `j' + 1` is a
red/bblue/dboost step preceded by a degree-regularisation step, and `pseq (j' + 2)` is below `p0`,
so that its height is at most `1`. -/
private lemma y62_aux {j j' : ℕ}
    (hjRBS : j ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep})
    (hj'lt : j' < j) (hj'even : Even j')
    (hmax : ∀ j'' < j, B.p0 ≤ B.pseq j'' → Even j'' → j'' ≤ j')
    (hpjless : B.pseq (j + 1) < B.p0) :
    (j' + 1) ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} ∧
      j' ∈ B.StepClass {StepKind.dregStep} ∧ B.pseq (j' + 2) < B.p0 ∧
      B.hgt (B.pseq (j' + 2)) ≤ 1 := by
  obtain ⟨s, hs⟩ := hj'even
  have hjnh : j ∉ B.StepClass {StepKind.halted} := fun hh => by
    have h1 := B.mem_stepClass_iff.mp hjRBS
    rw [(B.mem_stepClass_singleton_iff .halted j).mp hh] at h1
    simp at h1
  have hnh : (j' + 1) ∉ B.StepClass {StepKind.halted} := fun hh =>
    hjnh (B.stepClass_halted_forever hh (by omega))
  have hRBS := B.not_halted_odd_RBS hnh (by rintro ⟨r, hr⟩; omega)
  have hne : j' + 2 ≠ j := by
    rintro rfl
    exact B.step_odd hjRBS ⟨s + 1, by omega⟩
  have hp : B.pseq (j' + 2) < B.p0 := by
    rcases (by omega : j' + 2 < j ∨ j' + 2 = j + 1) with hlt | heq
    · by_contra hcon
      have := hmax (j' + 2) hlt (not_lt.mp hcon) ⟨s + 1, by omega⟩
      omega
    · rw [heq]; exact hpjless
  refine ⟨hRBS, B.dreg_before_step hRBS, hp, B.hgt_le_of_qfun_le (by norm_num) ?_⟩
  have h01 : B.qfun 0 ≤ B.qfun 1 := B.qfun_mono (by norm_num)
  rw [B.qfun_zero] at h01
  linarith

/-- **`Y_6_2`'s first height bound**: `hgt (pseq j') ≤ 1 + 2·ε^(-1/2)`.
Lean counterpart of Isabelle's `Y_6_2` proof up through fact `B`
(`Bounding_Y.thy` lines 431–462). -/
theorem y_6_2_hgt_bound {j j' : ℕ}
    (hjRBS : j ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep})
    (hj'lt : j' < j) (hj'even : Even j')
    (hmax : ∀ j'' < j, B.p0 ≤ B.pseq j'' → Even j'' → j'' ≤ j')
    (hpjless : B.pseq (j + 1) < B.p0)
    (big53 : BigRed53 B.μ B.l) (bigY65B : BigY65Bblue B.l) (hk16 : 16 ≤ B.k) :
    (B.hgt (B.pseq j') : ℝ) ≤ 1 + 2 * eps B.k ^ ((-1 : ℝ) / 2) := by
  obtain ⟨hj'1RBS, hj'_dreg, -, hle1⟩ := B.y62_aux hjRBS hj'lt hj'even hmax hpjless
  have hκ : (1 : ℝ) ≤ eps B.k ^ ((-1 : ℝ) / 2) := by
    have := Real.rpow_le_rpow_of_exponent_ge (eps_pos B.toNoCliques.k_pos)
      (eps_le_one B.toNoCliques.k_pos) (show (-1 : ℝ) / 2 ≤ 0 by norm_num)
    rwa [Real.rpow_zero] at this
  have hcases := B.mem_stepClass_iff.mp hj'1RBS
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcases
  have hle : (B.hgt (B.pseq j') : ℝ) ≤
      (B.hgt (B.pseq (j' + 2)) : ℝ) + 2 * eps B.k ^ ((-1 : ℝ) / 2) := by
    rcases hcases with hR | hB | hS
    · have hRed := B.hgt_succ_ge_of_redStep ((B.mem_stepClass_singleton_iff .redStep _).mpr hR) hk16
      have hDegReg := B.y_6_5_degreeReg hj'_dreg
      rw [show j' + 1 + 1 = j' + 2 by omega] at hRed
      have : (B.hgt (B.pseq j') : ℝ) ≤ (B.hgt (B.pseq (j' + 2)) : ℝ) + 2 := by
        exact_mod_cast (by omega : B.hgt (B.pseq j') ≤ B.hgt (B.pseq (j' + 2)) + 2)
      linarith
    · have hBblue := B.hgt_succ_ge_of_bblueStep ((B.mem_stepClass_singleton_iff .bblueStep _).mpr
        hB) bigY65B
      rw [show j' + 1 - 1 = j' by omega, show j' + 1 + 1 = j' + 2 by omega] at hBblue
      linarith
    · have hDegReg := B.y_6_4_degreeReg hj'_dreg
      have hS3 := B.pseq_le_succ_and_beta_ge_of_dboostStep ((B.mem_stepClass_singleton_iff
          .dboostStep _).mpr hS) big53
      rw [show j' + 1 + 1 = j' + 2 by omega] at hS3
      have : (B.hgt (B.pseq j') : ℝ) ≤ (B.hgt (B.pseq (j' + 2)) : ℝ) := by
        exact_mod_cast B.hgt_mono (by linarith [hS3.1] : B.pseq j' ≤ B.pseq (j' + 2))
      linarith
  have : (B.hgt (B.pseq (j' + 2)) : ℝ) ≤ 1 := by exact_mod_cast hle1
  linarith

end Book

end CGMS

end Y62HgtBound

/-!
### `Y_6_2`'s final chain: `p0 - ε ≤ pseq (j'+2)`

Lean counterpart of the last third of Isabelle's `Y_6_2` proof (`Bounding_Y.thy` lines 462–593):
`p0 - ε ≤ qfun 0 - 2ε^(1/2)/k ≤ pseq j' - ε^(-1/2)·alpha(hgt(pseq j')) ≤ pseq (j'+2)`. The middle
step uses `y_6_2_hgt_bound` (fact `B`) to bound `(1+ε)^(hgt(pseq j')-1) ≤ 2` (a bridge between the
`ℕ`-exponent `pow` and the `ℝ`-exponent `rpow` via monotonicity, using the `big2` hypothesis of
`Big_Y_6_2`). The last step is a third R/B/S case split, reusing `Y_6_4_Red`, `Y_6_4_Bblue` and
`Y_6_4_DegreeReg`; the dboost case turns out to be *vacuous* (its `pseq` monotonicity chain,
combined with `pseq (j'+2) < p0 ≤ pseq j'`, is directly contradictory).
-/

section Y62FinalChain

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Y_6_2`'s final chain**: `p0 - ε ≤ pseq (j'+2)`. Lean
counterpart of Isabelle's `Y_6_2` proof from fact `B` through
`"p0 - ε ≤ pseq (j'+2)"` (`Bounding_Y.thy` lines 462–591). -/
theorem y_6_2_final_chain {j j' : ℕ}
    (hjRBS : j ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep})
    (hj'lt : j' < j) (hj'even : Even j') (hj'p0 : B.p0 ≤ B.pseq j')
    (hmax : ∀ j'' < j, B.p0 ≤ B.pseq j'' → Even j'' → j'' ≤ j')
    (hpjless : B.pseq (j + 1) < B.p0)
    (big53 : BigRed53 B.μ B.l) (bigY65B : BigY65Bblue B.l) (hk16 : 16 ≤ B.k)
    (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2) :
    B.p0 - eps B.k ≤ B.pseq (j' + 2) := by
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hkR16 : (16 : ℝ) ≤ (B.k : ℝ) := by exact_mod_cast hk16
  obtain ⟨hj'1RBS, hj'_dreg, hpj2p0, hle1⟩ := B.y62_aux hjRBS hj'lt hj'even hmax hpjless
  have hBbound := B.y_6_2_hgt_bound hjRBS hj'lt hj'even hmax hpjless big53 bigY65B hk16
  -- Step (a): `p0 - ε ≤ qfun 0 - 2ε^(1/2)/k`.
  have step_a : B.p0 - eps B.k ≤ B.qfun 0 - 2 * eps B.k ^ ((1 : ℝ) / 2) / B.k := by
    rw [B.qfun_zero]
    have h : 2 * eps B.k ^ ((1 : ℝ) / 2) / B.k ≤ eps B.k := by
      rw [div_le_iff₀ hkpos]
      have h1 : eps B.k ^ ((1 : ℝ) / 2) = (B.k : ℝ) ^ ((-1 : ℝ) / 8) := by
        unfold eps
        rw [← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      have h2 : eps B.k * B.k = (B.k : ℝ) ^ ((3 : ℝ) / 4) := by
        have := (Real.rpow_add hkpos ((-1 : ℝ) / 4) 1).symm
        rw [Real.rpow_one] at this
        rw [show eps B.k = (B.k : ℝ) ^ ((-1 : ℝ) / 4) from rfl, this]
        norm_num
      have h3 : (B.k : ℝ) ^ ((-1 : ℝ) / 8) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have h4 : (8 : ℝ) ≤ (B.k : ℝ) ^ ((3 : ℝ) / 4) := by
        have : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [← this]
        exact Real.rpow_le_rpow (by norm_num) hkR16 (by norm_num)
      rw [h1, h2]
      linarith
    linarith
  -- Step (b): `qfun 0 - 2ε^(1/2)/k ≤ pseq j' - ε^(-1/2)·alpha(hgt(pseq j'))`.
  have step_b : B.qfun 0 - 2 * eps B.k ^ ((1 : ℝ) / 2) / B.k ≤
      B.pseq j' - eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt (B.pseq j')) := by
    rw [B.qfun_zero]
    have hcast : ((B.hgt (B.pseq j') - 1 : ℕ) : ℝ) = (B.hgt (B.pseq j') : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (B.hgt_pos (B.pseq j'))
    have hpow : (1 + eps B.k) ^ (B.hgt (B.pseq j') - 1) ≤ 2 := by
      refine le_trans ?_ big2
      rw [← Real.rpow_natCast (1 + eps B.k) (B.hgt (B.pseq j') - 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hcast]; linarith)
    have halpha : B.alpha (B.hgt (B.pseq j')) ≤ 2 * eps B.k / B.k := by
      rw [B.alpha_hgt_eq (B.pseq j'), div_le_div_iff_of_pos_right hkpos]
      nlinarith [hpow, hepspos.le]
    have heq : eps B.k ^ ((-1 : ℝ) / 2) * eps B.k = eps B.k ^ ((1 : ℝ) / 2) := by
      have := (Real.rpow_add hepspos ((-1 : ℝ) / 2) 1).symm
      rw [Real.rpow_one] at this
      rw [this]; norm_num
    have hkey : eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt (B.pseq j')) ≤
        2 * eps B.k ^ ((1 : ℝ) / 2) / B.k := by
      calc _ ≤ eps B.k ^ ((-1 : ℝ) / 2) * (2 * eps B.k / B.k) :=
            mul_le_mul_of_nonneg_left halpha (Real.rpow_nonneg hepspos.le _)
        _ = 2 * (eps B.k ^ ((-1 : ℝ) / 2) * eps B.k) / B.k := by ring
        _ = _ := by rw [heq]
    linarith
  -- Step (c): `pseq j' - ε^(-1/2)·alpha(hgt(pseq j')) ≤ pseq (j'+2)`.
  have step_c : B.pseq j' - eps B.k ^ ((-1 : ℝ) / 2) * B.alpha (B.hgt (B.pseq j')) ≤
      B.pseq (j' + 2) := by
    have hcases := B.mem_stepClass_iff.mp hj'1RBS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcases
    rcases hcases with hR | hB | hS
    · have hRmem := (B.mem_stepClass_singleton_iff .redStep (j' + 1)).mpr hR
      have hRed := B.pseq_succ_ge_of_redStep hRmem
      have hDegReg := B.y_6_4_degreeReg hj'_dreg
      have hRed5 := B.hgt_succ_ge_of_redStep hRmem hk16
      rw [show j' + 1 + 1 = j' + 2 by omega] at hRed hRed5
      have halpha1 : B.alpha (B.hgt (B.pseq (j' + 1))) ≤ eps B.k * (1 + eps B.k) ^ 2 / B.k := by
        have h3 : B.alpha 3 = eps B.k * (1 + eps B.k) ^ 2 / B.k := by
          have := B.alpha_succ_eq 2
          norm_num at this
          exact this
        exact h3 ▸ B.alpha_mono (by omega) (B.hgt_pos _)
      have halpha2 : eps B.k / B.k ≤ B.alpha (B.hgt (B.pseq j')) := B.eps_div_le_alpha_hgt (B.pseq
          j')
      have hbig : (1 + eps B.k) ^ 2 ≤ eps B.k ^ ((-1 : ℝ) / 2) := by
        refine le_of_mul_le_mul_right (a := eps B.k ^ ((1 : ℝ) / 2)) ?_
          (Real.rpow_pos_of_pos hepspos _)
        rwa [← Real.rpow_add hepspos, show (-1 : ℝ) / 2 + 1 / 2 = 0 by norm_num,
          Real.rpow_zero]
      have h1 : (1 + eps B.k) ^ 2 * (eps B.k / B.k) ≤
          (1 + eps B.k) ^ 2 * B.alpha (B.hgt (B.pseq j')) :=
        mul_le_mul_of_nonneg_left halpha2 (by positivity)
      have h2 := mul_le_mul_of_nonneg_right hbig (B.alpha_nonneg (B.hgt (B.pseq j')))
      have : eps B.k * (1 + eps B.k) ^ 2 / B.k = (1 + eps B.k) ^ 2 * (eps B.k / B.k) := by ring
      linarith
    · have hBblue := B.pseq_succ_ge_of_bblueStep ((B.mem_stepClass_singleton_iff .bblueStep (j' +
        1)).mpr hB)
      rw [show j' + 1 - 1 = j' by omega, show j' + 1 + 1 = j' + 2 by omega] at hBblue
      linarith
    · have hS3 := B.pseq_le_succ_and_beta_ge_of_dboostStep ((B.mem_stepClass_singleton_iff
        .dboostStep (j' + 1)).mpr hS) big53
      have hDegReg := B.y_6_4_degreeReg hj'_dreg
      rw [show j' + 1 + 1 = j' + 2 by omega] at hS3
      exfalso
      linarith [hS3.1]
  linarith

end Book

end CGMS

end Y62FinalChain

/-!
### `Z_class`, `finite_Z_class`

Lean counterpart of Isabelle's `Z_class`/`finite_Z_class` (`Bounding_Y.thy` lines 109–115): the
"bad" steps where the density actually drops below its initial value `p0`, and their finiteness
(as a subset of the finite set `Step_class {red_step,bblue_step,dboost_step}`, using
`stepClass_redStep_eq` and `stepClass_bblueDboost_finite`, the counterpart of the corresponding
result of `Big_Blue_Steps.thy`).
-/

section zClass

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Z_class`**: the red/big-blue/density-boost steps at which `pseq`
drops below `pseq (i-1)`, with `pseq (i-1)` itself still at most `p0`.
Lean counterpart of Isabelle's `Z_class` (`Bounding_Y.thy` lines
111–112). -/
@[expose] def zClass : Set ℕ :=
  {i | i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} ∧
    B.pseq (i + 1) < B.pseq (i - 1) ∧ B.pseq (i - 1) ≤ B.p0}

/-- **`Step_class {red_step,bblue_step,dboost_step}` is finite.** A building block for
`finite_zClass`, combining `stepClass_redStep_eq` (in `CGMS.RedSteps.Basic`) with
`stepClass_bblueDboost_finite` (in `CGMS.BigBlueSteps.StepLimit`). -/
theorem stepClass_RBS_finite : (B.StepClass {StepKind.redStep, .bblueStep,
    .dboostStep}).Finite :=
    by
  have hfin1 : (B.StepClass {StepKind.redStep}).Finite := by
    rw [B.stepClass_redStep_eq]; exact (B.redSteps B.haltedPoint).finite_toSet
  have hfin2 := B.stepClass_bblueDboost_finite
  have hunion : B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} =
      B.StepClass {StepKind.redStep} ∪ B.StepClass {StepKind.bblueStep, .dboostStep} := by
    ext m
    simp only [mem_stepClass_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hunion]
  exact hfin1.union hfin2

/-- **`finite_Z_class`**: `Z_class` is finite. Lean counterpart of
Isabelle's `finite_Z_class` (`Bounding_Y.thy` lines 114–115). -/
theorem finite_zClass : (B.zClass).Finite :=
  B.stepClass_RBS_finite.subset (fun _ hi => hi.1)

end Book

end CGMS

end zClass

/-!
### `Z_class`'s big-blue-step contribution

Lean counterpart of the big-blue bullet of Isabelle's `Y_6_3` proof (`Bounding_Y.thy` lines
138–159): for `i` a big-blue step lying in `Z_class`, `pseq (i-1) ≤ p0` forces `pseq (i-1) ≤
qfun 1` (since `p0 = qfun 0 ≤ qfun 1`), so `Red_5_7c` gives `alpha (hgt (pseq (i-1))) = ε/k`
exactly (a shortcut around Isabelle's separate `hgt (pseq (i-1)) = 1` derivation, since `Red_5_7c`
already produces the needed `alpha`-value directly from the `qfun 1` bound). Combined with
`Y_6_4_Bblue` this gives `pseq (i-1) - pseq (Suc i) ≤ ε^(-1/2)·(ε/k) = ε^(1/2)/k ≤ 1/k` (via
`eps_le_one`). Summed over the (finite, via `bblue_step_limit`) big-blue steps in `Z_class`, this
bounds the total contribution by `l^(3/4)/k ≤ ε` (via `l_le_k`).
-/

section ZClassBblueBound

namespace CGMS

namespace Book

variable (B : Book)

/-- **Per-step bound**: for `i` a big-blue step with `pseq (i-1) ≤ p0`,
`pseq (i-1) - pseq (Suc i) ≤ 1/k`. Lean counterpart of the pointwise
estimate inside the big-blue bullet of Isabelle's `Y_6_3` proof
(`Bounding_Y.thy` lines 143–152). -/
theorem zclass_bblue_pointwise {i : ℕ} (hi : i ∈ B.StepClass {StepKind.bblueStep})
    (hp0 : B.pseq (i - 1) ≤ B.p0) :
    B.pseq (i - 1) - B.pseq (i + 1) ≤ 1 / (B.k : ℝ) := by
  have hepspos : 0 < eps B.k := eps_pos B.toNoCliques.k_pos
  have hqfun1 : B.pseq (i - 1) ≤ B.qfun 1 := by
    have h01 : B.qfun 0 ≤ B.qfun 1 := B.qfun_mono (by norm_num)
    rw [B.qfun_zero] at h01
    exact hp0.trans h01
  have hbblue := B.pseq_succ_ge_of_bblueStep hi
  rw [B.alpha_hgt_eq_of_le_qfun_one hqfun1] at hbblue
  have hexppow : eps B.k ^ ((-1 : ℝ) / 2) * (eps B.k / B.k) = eps B.k ^ ((1 : ℝ) / 2) / B.k := by
    rw [← mul_div_assoc, ← Real.rpow_add_one hepspos.ne']
    norm_num
  rw [hexppow] at hbblue
  have heps12le1 : eps B.k ^ ((1 : ℝ) / 2) ≤ 1 := by
    calc eps B.k ^ ((1 : ℝ) / 2) ≤ (1 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (eps_nonneg B.k) (eps_le_one B.toNoCliques.k_pos) (by norm_num)
      _ = 1 := Real.one_rpow _
  have hfinal : eps B.k ^ ((1 : ℝ) / 2) / B.k ≤ 1 / B.k := by
    gcongr
  linarith [hbblue, hfinal]

/-- **`Z_class`'s big-blue contribution**: summed over the big-blue
steps in `Z_class`, `∑ (pseq (i-1) - pseq (Suc i)) ≤ ε`. Lean
counterpart of the assembled big-blue bullet of Isabelle's `Y_6_3` proof
(`Bounding_Y.thy` lines 153–159). -/
theorem zclass_bblue_bound (bigblue : BigBlue41 B.μ B.l) :
    ∑ i ∈ B.finite_zClass.toFinset.filter (fun i => B.stepperKind i = StepKind.bblueStep),
      (B.pseq (i - 1) - B.pseq (i + 1)) ≤ eps B.k := by
  classical
  set F := B.finite_zClass.toFinset.filter (fun i => B.stepperKind i = StepKind.bblueStep) with
      hFdef
  have hkpos : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast B.toNoCliques.k_pos
  have hsum1 : (∑ i ∈ F, (B.pseq (i - 1) - B.pseq (i + 1))) ≤ ∑ _i ∈ F, (1 / (B.k : ℝ)) :=
    Finset.sum_le_sum fun i hi => by
      rw [hFdef, Finset.mem_filter, B.finite_zClass.mem_toFinset] at hi
      exact B.zclass_bblue_pointwise ((B.mem_stepClass_singleton_iff .bblueStep i).mpr hi.2)
        hi.1.2.2
  rw [Finset.sum_const, nsmul_eq_mul] at hsum1
  have hFsub : (↑F : Set ℕ) ⊆ B.StepClass {StepKind.bblueStep} := fun i hi => by
    rw [hFdef, Finset.coe_filter] at hi
    exact (B.mem_stepClass_singleton_iff .bblueStep i).mpr hi.2
  have hFcardle : (F.card : ℝ) ≤ (B.l : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 := Set.ncard_le_ncard hFsub (B.stepClass_bblueDboost_finite.subset fun i hi =>
      B.mem_stepClass_iff.mpr (Or.inl (B.mem_stepClass_iff.mp hi)))
    rw [Set.ncard_coe_finset] at h1
    exact (Nat.cast_le.mpr h1).trans (B.bblue_step_limit bigblue)
  have hfinaleq : (B.k : ℝ) ^ ((3 : ℝ) / 4) * (1 / (B.k : ℝ)) = eps B.k := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hkpos]
    unfold eps
    norm_num
  calc _ ≤ (F.card : ℝ) * (1 / (B.k : ℝ)) := hsum1
    _ ≤ (B.k : ℝ) ^ ((3 : ℝ) / 4) * (1 / (B.k : ℝ)) :=
        mul_le_mul_of_nonneg_right (hFcardle.trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast B.l_le_k) (by norm_num))) (by positivity)
    _ = eps B.k := hfinaleq

end Book

end CGMS

end ZClassBblueBound

/-!
### `Y_6_4_dbooSt`

Lean counterpart of Isabelle's `Y_6_4_dbooSt` (`Bounding_Y.thy` lines 99–107): at a density-boost
step `i`, `pseq (i+1) ≥ pseq (i-1)`. This is a "gap of two" variant of `Red_5_3`, combined with
`Y_6_4_DegreeReg` (applied at the degree-regularisation step immediately preceding `i`) via
transitivity.
-/

section Y64DbooSt

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Y_6_4_dbooSt`**: at a density-boost step `i`, `pseq (i+1) ≥ pseq
(i-1)`. Lean counterpart of Isabelle's `Y_6_4_dbooSt` (`Bounding_Y.thy`
lines 99–107). -/
theorem y_6_4_dbooSt {i : ℕ} (hi : i ∈ B.StepClass {StepKind.dboostStep})
    (big : BigRed53 B.μ B.l) :
    B.pseq (i + 1) ≥ B.pseq (i - 1) := by
  have hiRBS : i ∈ B.StepClass {StepKind.redStep, .bblueStep, .dboostStep} :=
    B.mem_stepClass_iff.mpr (Or.inr (Or.inr (B.mem_stepClass_iff.mp hi)))
  have hipos : 0 < i := by
    rcases i with _ | n
    · exact absurd (by decide : Even 0) (B.step_odd hiRBS)
    · exact Nat.succ_pos n
  have hieq : i - 1 + 1 = i := by omega
  have h1 := B.y_6_4_degreeReg (B.dreg_before_step (by rwa [hieq]))
  rw [hieq] at h1
  linarith [h1, (B.pseq_le_succ_and_beta_ge_of_dboostStep hi big).1]

end Book

end CGMS

end Y64DbooSt

/-!
### `Z_class` and `dboost_step` are disjoint

Lean counterpart of the first bullet of Isabelle's `Y_6_3` proof (`Bounding_Y.thy` lines 130–137):
at a density-boost step `i`, `pseq (i-1) ≤ pseq (Suc i)` (exactly `Y_6_4_dbooSt`), so `i` can never
satisfy the defining strict inequality `pseq (Suc i) < pseq (i-1)` of `Z_class`. Hence
`Step_class {dboost_step} ∩ Z_class = ∅`.
-/

section ZClassDboostEmpty

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Step_class {dboost_step} ∩ Z_class = ∅`**. Lean counterpart of
the dboost-disjointness bullet of Isabelle's `Y_6_3` proof
(`Bounding_Y.thy` lines 130–137). -/
theorem stepClass_dboostStep_inter_zClass_eq_empty (big : BigRed53 B.μ B.l) :
    B.StepClass {StepKind.dboostStep} ∩ B.zClass = ∅ := by
  ext i
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hi, hiZ⟩
  have hge := B.y_6_4_dbooSt hi big
  unfold zClass at hiZ
  exact absurd hge (not_le.mpr hiZ.2.1)

end Book

end CGMS

end ZClassDboostEmpty
