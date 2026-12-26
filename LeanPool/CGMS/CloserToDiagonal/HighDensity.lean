/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.CloserToDiagonal.Preliminaries
public import LeanPool.CGMS.FarFromDiagonal.HighDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import LeanPool.CGMS.Ramsey.Bounds
import LeanPool.CGMS.Ramsey.Pullback
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import LeanPool.CGMS.ForMathlib.SimpleGraph

/-!
# Paulson's `Closer_10_2` and its use in `Closer_10_1`

Paulson's `Closer_10_2` is the Isabelle version of Lemma 10.2. With the stated size conditions,
a colouring with at least `exp(-k / 200) · C(k+l, l)` vertices and red density at least `1-γ`
has a red `k`-clique or a blue `l`-clique, where `1/10 ≤ γ := l/(k+l) ≤ 1/5`.
Its proof (`Closer_10_2_aux`) builds a `Book` with
`toBook` and combines the bound on the number of red steps (`card_redSteps_ge_far`), the lower
bound on
`card (ySeq halted_point)` (`card_ySeq_halted_ge_far`) and `off_diagonal_conclusion`, with a case
split on
`γ > x320` that compares `gamf γ := (1-γ)^(1/(1-γ))` to its values at `1/5` and `x320`. This file
proves `closer_10_2_aux` and `false_of_graphDensity_ge_closer`, together with the recursion of
`Closer_10_1` into `Closer_10_2` (`closer101_case1`) and the preamble for `γ > 1/10`
(`closer101_preamble_gt_tenth`).

This file translates part of the Isabelle theory `Closer_To_Diagonal.thy` (lines 33–757) from
L. C. Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.gamf`: the function `x ↦ (1-x)^(1/(1-x))`, written with `exp` and `log`.
* `CGMS.gamf_strictAntiOn`: `gamf` is strictly antitone on `[1/10, 1/5]`.
* `CGMS.Book.closer_10_2_aux`: the assembly of Lemmas 9.3 and 9.5 for Lemma 10.2.
* `CGMS.NoCliques.false_of_graphDensity_ge_closer`: Lemma 10.2.
* `CGMS.NoCliques.closer101_case1`: the recursion of `Closer_10_1` into `Closer_10_2`
  (case `m < max_m`).
* `CGMS.closer101_preamble_gt_tenth`: the arithmetic preamble of `Closer_10_1` for `γ > 1/10`.
* `CGMS.closer101_hnv_le`: the numeric chain needed to apply `Closer_10_2` inside `Closer_10_1`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `exp(-k/200)·(k+(l-m) choose(l-m)) ≤ card U`

Lean counterpart of `Closer_To_Diagonal.thy` lines 698–715 (inside `Closer_10_1`'s case `γ>1/10`,
case 1's `Closer_10_2` recursion): the `hnV`-equivalent chain that `Closer_10_2` needs for the
`(l-m,k)` instance, combining `n2exp_gt` (from `closer101_preamble_gt_tenth`), `kl_choose` and
`U_MINUS_M` (`closer101_n_ulb_gt_l1m`) exactly as Isabelle's own `also have` chain does.
-/

section Closer101HnvLe

namespace CGMS

/-- **`exp(-k/200)·(k+(l-m) choose(l-m)) ≤ card U`**. Lean counterpart of
`Closer_To_Diagonal.thy` lines 698–715. -/
private theorem closer101_hnv_le {l k m n Ucard : ℕ} (hml : m < l) (hk : 0 < k)
    (hγ15 : (l : ℝ) / ((k : ℝ) + l) ≤ 1 / 5)
    (hn2exp_gt : ((k + l).choose l : ℝ) <
      (n : ℝ) / 2 * Real.exp ((l : ℝ) / ((k : ℝ) + l) / 40 * k))
    (hUMM : (l : ℝ) + 1 + m < (n : ℝ) * ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i))
    (hcardU : (n : ℝ) * (∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i)) - m ≤
      (Ucard : ℝ)) :
    Real.exp (-(k : ℝ) / 200) * ((k + (l - m)).choose (l - m) : ℝ) ≤ (Ucard : ℝ) := by
  set PM : ℝ := ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i) with hPMdef
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hmlR : (m : ℝ) < l := by exact_mod_cast hml
  have hPMpos : (0 : ℝ) < PM := Finset.prod_pos fun i hi => by
    have : (i : ℝ) < l := by exact_mod_cast (Finset.mem_range.1 hi).trans hml
    exact div_pos (by linarith) (by linarith)
  have hklchoose := kl_choose l k m hml
  rw [show k + l - m = k + (l - m) by omega, ← hPMdef] at hklchoose
  have heq : ((k + (l - m)).choose (l - m) : ℝ) = ((k + l).choose l : ℝ) * PM := by
    rw [hklchoose]; field_simp
  rw [heq]
  -- `exp(δk)·exp(-k/200) ≤ 1`, since `δ ≤ 1/200`
  have hexpexp : Real.exp ((l : ℝ) / ((k : ℝ) + l) / 40 * k) * Real.exp (-(k : ℝ) / 200) ≤ 1 := by
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hγ15 hkR])).trans_eq
      Real.exp_zero
  calc Real.exp (-(k : ℝ) / 200) * (((k + l).choose l : ℝ) * PM)
      ≤ Real.exp (-(k : ℝ) / 200) *
          ((n : ℝ) / 2 * Real.exp ((l : ℝ) / ((k : ℝ) + l) / 40 * k) * PM) := by
        gcongr
    _ = (n : ℝ) / 2 *
          (Real.exp ((l : ℝ) / ((k : ℝ) + l) / 40 * k) * Real.exp (-(k : ℝ) / 200)) * PM := by
        ring
    _ ≤ (n : ℝ) / 2 * 1 * PM := by gcongr
    _ ≤ (n : ℝ) * PM - m := by linarith
    _ ≤ (Ucard : ℝ) := hcardU

end CGMS

end Closer101HnvLe

/-!
### `gamf` and its monotonicity

Lean counterpart of Isabelle's local `gamf`/`deriv_gamf` (`Closer_To_Diagonal.thy` lines 120–124,
inside the proof of `Closer_10_2_aux`): `gamf x := (1-x) powr (1/(1-x))`, shown antitone on
`(0,1)` via a negative derivative. It is used to compare `gamf γ` against `gamf (1/5)` (resp.
`gamf x320`) for `γ ≤ 1/5` (resp. `γ ≤ x320`).
-/

section GamfMono

namespace CGMS

/-- **`gamf`**: `(1-x) powr (1/(1-x))`, represented as `exp(log(1-x)/(1-x))`
(agreeing with the `rpow` form whenever `1-x > 0`, via `Real.rpow_def_of_pos`).
Lean counterpart of Isabelle's local `gamf` (`Closer_To_Diagonal.thy` line
120). -/
@[expose] noncomputable def gamf (x : ℝ) : ℝ := Real.exp (Real.log (1 - x) / (1 - x))

/-- `gamf` is positive. -/
private theorem gamf_pos (x : ℝ) : 0 < gamf x := Real.exp_pos _

/-- For `x < 1`, `gamf x` agrees with the `rpow` form `(1-x)^(1/(1-x))`. -/
private theorem gamf_eq_rpow {x : ℝ} (hx : x < 1) :
    gamf x = (1 - x) ^ (1 / (1 - x)) := by
  unfold gamf
  rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 - x)]
  ring_nf

/-- **`deriv_gamf`**: for `0 < x < 1`, `gamf`'s derivative at `x` is
`exp(log(1-x)/(1-x)) * ((log(1-x) - 1)/(1-x)^2)`, which is negative.
Lean counterpart of Isabelle's `deriv_gamf` (`Closer_To_Diagonal.thy`
lines 121–124). -/
private theorem hasDerivAt_gamf {x : ℝ} (hx1 : x < 1) :
    HasDerivAt gamf
      (gamf x * ((Real.log (1 - x) - 1) / (1 - x) ^ 2)) x := by
  have hu : (0 : ℝ) < 1 - x := by linarith
  have hune : (1 - x : ℝ) ≠ 0 := ne_of_gt hu
  have hd1 : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
    have h := hd1.log hune
    simpa [div_eq_mul_inv] using h
  have hquot : HasDerivAt (fun y : ℝ => Real.log (1 - y) / (1 - y))
      (((-1 / (1 - x)) * (1 - x) - Real.log (1 - x) * (-1)) / (1 - x) ^ 2) x :=
    hlog.div hd1 hune
  have hval : ((-1 / (1 - x)) * (1 - x) - Real.log (1 - x) * (-1)) / (1 - x) ^ 2 =
      (Real.log (1 - x) - 1) / (1 - x) ^ 2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
  rw [hval] at hquot
  have hexp := hquot.exp
  unfold gamf
  exact hexp

/-- For `0 < x < 1`, the derivative of `gamf` at `x` is negative. -/
private theorem deriv_gamf_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv gamf x < 0 := by
  rw [(hasDerivAt_gamf hx1).deriv]
  have hu : (0 : ℝ) < 1 - x := by linarith
  have hlogneg : Real.log (1 - x) < 0 := Real.log_neg hu (by linarith : (1 - x : ℝ) < 1)
  have hnum : Real.log (1 - x) - 1 < 0 := by linarith
  have hden : (0 : ℝ) < (1 - x) ^ 2 := by positivity
  exact mul_neg_of_pos_of_neg (gamf_pos x) (div_neg_of_neg_of_pos hnum hden)

/-- `gamf` is continuous on `[1/10, 1/5]`. -/
private theorem gamf_continuousOn : ContinuousOn gamf (Set.Icc (1 / 10 : ℝ) (1 / 5)) := by
  have hne : ∀ x ∈ Set.Icc (1 / 10 : ℝ) (1 / 5), (1 - x : ℝ) ≠ 0 := by
    intro x hx
    exact ne_of_gt (by linarith [hx.2] : (0 : ℝ) < 1 - x)
  have hsub : ContinuousOn (fun x : ℝ => 1 - x) (Set.Icc (1 / 10 : ℝ) (1 / 5)) :=
    (continuous_const.sub continuous_id).continuousOn
  have hlog : ContinuousOn (fun x : ℝ => Real.log (1 - x)) (Set.Icc (1 / 10 : ℝ) (1 / 5)) :=
    hsub.log hne
  have hquot : ContinuousOn (fun x : ℝ => Real.log (1 - x) / (1 - x))
      (Set.Icc (1 / 10 : ℝ) (1 / 5)) := hlog.div hsub hne
  exact Real.continuous_exp.comp_continuousOn hquot

/-- **`gamf` is strictly antitone on `[1/10, 1/5]`**, via a negative
derivative on the interior. Lean counterpart of Isabelle's use of
`DERIV_nonpos_imp_nonincreasing` with `deriv_gamf`
(`Closer_To_Diagonal.thy` lines 137–138, 168–170). -/
private theorem gamf_strictAntiOn : StrictAntiOn gamf (Set.Icc (1 / 10 : ℝ) (1 / 5)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) gamf_continuousOn
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨hx0, hx1⟩ := hx
  exact deriv_gamf_neg (by linarith) (by linarith)

end CGMS

end GamfMono

/-!
### `x320` and the numeric `gamf`-bound hypotheses for `Closer_10_2_aux`

Lean counterpart of Isabelle's `x320` (`Closer_To_Diagonal.thy` line 33) and the two
`approximation`-tactic numeric facts it uses inside the proof of `Closer_10_2_aux` (lines 139–140
and 172–173 of the same file): `ln(gamf(1/5)) ≥ -1/3+1/20` and `ln(gamf(x320)) ≥ -1/3+1/10`.
They are hypotheses here and are proved as `CGMS.numericGamfOneFifth` and
`CGMS.numericGamfX320` (`CGMS/Main/Numerics.lean`).
-/

section Closer102Defs

namespace CGMS

/-- **`x320`**: `3/20 + 1/300`. Lean counterpart of Isabelle's `x320`
(`Closer_To_Diagonal.thy` line 33) — the finite-gap threshold used in
place of the sharp `3/20` so a `∀^∞` limit exists. -/
@[expose] noncomputable def x320 : ℝ := 3 / 20 + 1 / 300

/-- `x320` lies in `[1/10, 1/5]`. -/
private theorem x320_mem_Icc : x320 ∈ Set.Icc (1 / 10 : ℝ) (1 / 5) := by
  unfold x320; constructor <;> norm_num

/-- `1/5` lies in `[1/10, 1/5]`. -/
private theorem one_fifth_mem_Icc : (1 / 5 : ℝ) ∈ Set.Icc (1 / 10 : ℝ) (1 / 5) := by
  constructor <;> norm_num

/-- **`ln(gamf(1/5)) ≥ -1/3+1/20`**. Lean counterpart of Isabelle's
`approximation 10` call (`Closer_To_Diagonal.thy` line 140). -/
@[expose] def NumericGamfOneFifth : Prop := -1 / 3 + 1 / 20 ≤ Real.log (gamf (1 / 5))

/-- **`ln(gamf(x320)) ≥ -1/3+1/10`**. Lean counterpart of Isabelle's
`approximation 6` call (`Closer_To_Diagonal.thy` line 173). -/
@[expose] def NumericGamfX320 : Prop := -1 / 3 + 1 / 10 ≤ Real.log (gamf x320)

end CGMS

end Closer102Defs

/-!
### `Closer_10_2_aux`'s two `gamf`-comparison case bounds

Lean counterpart of the case split inside Isabelle's `Closer_10_2_aux` (`Closer_To_Diagonal.thy`
lines 125–190, locale `Book'`): given `t ≥ 2k/3`, either `γ > x320` (using the `divisor 30`/`40`
numerics against `gamf(1/5)`) or `γ ≤ x320` (using `divisor 15`/`20` against `gamf(x320)`); both
conclude the same shape of bound,
`exp(δk - ok_fun_95b k) ≤ (1-γ)^(γt/(1-γ)) · exp(γt²/(2k))` (`δ := 1/200`), which
`Closer_10_2_aux` itself then combines with `52`/`Far_9_5` to reach
`card(ySeq halted_point) ≥ (k-t+l choose l)`.
-/

section Closer102CaseBounds

namespace CGMS

/-- The common core of the two case bounds: `gamf γ ≥ gamf T ≥ exp(-1/3 + b)` for `γ ≤ T`,
together with `k/200 - ok_fun_95b ≤ (2b/3)·γk ≤ (b - 1/3)·γt + γt²/(2k)` for `t ≥ 2k/3`. -/
private theorem closer102_bound {γ T b : ℝ} {t k : ℕ} {p0Min : ℝ} (hγ10 : 1 / 10 ≤ γ)
    (hγT : γ ≤ T) (hT : T ∈ Set.Icc (1 / 10 : ℝ) (1 / 5)) (hb : 0 ≤ b) (hk0 : 0 < k)
    (ht23 : (2 : ℝ) * k / 3 ≤ (t : ℝ))
    (hε : (k : ℝ) / 200 ≤ okFun95b p0Min k + γ * k * (2 * b / 3))
    (hnum : -1 / 3 + b ≤ Real.log (gamf T)) :
    Real.exp ((1 / 200 : ℝ) * k - okFun95b p0Min k) ≤
      (1 - γ) ^ (γ * t / (1 - γ) : ℝ) * Real.exp (γ * (t : ℝ) ^ 2 / (2 * k)) := by
  have hγ0 : (0 : ℝ) < γ := by linarith
  have hγ1 : γ < 1 := by linarith [hT.2]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
  -- `exp(-1/3 + b) ≤ gamf T ≤ gamf γ`
  have hexp : Real.exp (-1 / 3 + b) ≤ gamf γ :=
    (Real.exp_le_exp.2 hnum).trans <| by
      rw [Real.exp_log (gamf_pos T)]
      exact gamf_strictAntiOn.antitoneOn ⟨hγ10, hγT.trans hT.2⟩ hT hγT
  have hraise : Real.exp ((-1 / 3 + b) * (γ * t)) ≤
      (1 - γ) ^ (γ * t / (1 - γ) : ℝ) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le hexp (by positivity : (0 : ℝ) ≤ γ * t)
    rw [← Real.exp_mul, gamf_eq_rpow hγ1, ← Real.rpow_mul (by linarith)] at h
    refine h.trans_eq ?_
    congr 1
    ring
  have halg : γ * k * (2 * b / 3) ≤ (-1 / 3 + b) * (γ * t) + γ * (t : ℝ) ^ 2 / (2 * k) := by
    rw [← sub_nonneg]
    have : (-1 / 3 + b) * (γ * t) + γ * (t : ℝ) ^ 2 / (2 * k) - γ * k * (2 * b / 3) =
        γ * (3 * t - 2 * k) * ((6 * b + 2) * k + (3 * t - 2 * k)) / (18 * k) := by
      field_simp
      ring
    rw [this]
    have : (0 : ℝ) ≤ 3 * t - 2 * k := by linarith
    positivity
  calc Real.exp ((1 / 200 : ℝ) * k - okFun95b p0Min k)
      ≤ Real.exp ((-1 / 3 + b) * (γ * t) + γ * (t : ℝ) ^ 2 / (2 * k)) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp ((-1 / 3 + b) * (γ * t)) * Real.exp (γ * (t : ℝ) ^ 2 / (2 * k)) := Real.exp_add _ _
    _ ≤ _ := by gcongr

/-- **`Closer_10_2_aux`, case `γ > x320`.** Lean counterpart of
Isabelle's `Closer_To_Diagonal.thy` lines 126–156. -/
private theorem closer102_case_true_bound (γ : ℝ) (t k : ℕ) (p0Min : ℝ)
    (hγ10 : 1 / 10 ≤ γ) (hγ15 : γ ≤ 1 / 5) (hk0 : 0 < k)
    (ht23 : (2 : ℝ) * k / 3 ≤ (t : ℝ))
    (hε : (k : ℝ) / 200 ≤ okFun95b p0Min k + γ * k / 30)
    (hnum : NumericGamfOneFifth) :
    Real.exp ((1 / 200 : ℝ) * k - okFun95b p0Min k) ≤
      (1 - γ) ^ (γ * t / (1 - γ) : ℝ) * Real.exp (γ * (t : ℝ) ^ 2 / (2 * k)) := by
  exact closer102_bound hγ10 hγ15 one_fifth_mem_Icc (by norm_num) hk0 ht23 (by linarith) hnum

/-- **`Closer_10_2_aux`, case `γ ≤ x320`.** Lean counterpart of
Isabelle's `Closer_To_Diagonal.thy` lines 157–189. -/
private theorem closer102_case_false_bound (γ : ℝ) (t k : ℕ) (p0Min : ℝ)
    (hγ10 : 1 / 10 ≤ γ) (hγx320 : γ ≤ x320) (hk0 : 0 < k)
    (ht23 : (2 : ℝ) * k / 3 ≤ (t : ℝ))
    (hε : (k : ℝ) / 200 ≤ okFun95b p0Min k + γ * k / 15)
    (hnum : NumericGamfX320) :
    Real.exp ((1 / 200 : ℝ) * k - okFun95b p0Min k) ≤
      (1 - γ) ^ (γ * t / (1 - γ) : ℝ) * Real.exp (γ * (t : ℝ) ^ 2 / (2 * k)) := by
  exact closer102_bound hγ10 hγx320 x320_mem_Icc (by norm_num) hk0 ht23 (by linarith) hnum

end CGMS

end Closer102CaseBounds

/-!
### `Closer_10_2_aux`

Lean counterpart of Isabelle's `Closer_10_2_aux` (`Closer_To_Diagonal.thy` lines 73–199, locale
`Book'`): combines `Far_9_3` (`t := card(Step_class{red_step}) ≥ 2k/3`), the case-split bound
(`closer102_case_true_bound`/`closer102_case_false_bound`) and `Far_9_5` (a lower bound on
`card(ySeq halted_point)`) to reach a contradiction via `off_diagonal_conclusion`.
-/

section Closer102Aux

namespace CGMS

namespace Book

variable (B : Book)

/-- **`Closer_10_2_aux`**. Lean counterpart of Isabelle's `Closer_To_
Diagonal.thy` lines 73–199. -/
theorem closer_10_2_aux
    (hbook : BookSizeConditions B.basis B.k)
    (bigX75 : BigX75 B.μ B.l) (big53 : BigRed53 B.μ B.l)
    (hbig41 : BigBlue41 B.μ B.l) (bigzz81 : BigZZ81 B.μ B.l)
    (bigY65B : BigY65Bblue B.l)
    (bigX71 : BigX71 B.μ B.l)
    (hphimono : PhiIneq B.μ B.bigbeta) (hnum93 : BigFar93Numeric B.μ B.k)
    (hp0eps : 1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)
    (hγeq : B.μ = (B.l : ℝ) / ((B.k : ℝ) + B.l))
    (hX0 : (B.n : ℝ) / 2 ≤ (B.X0.card : ℝ))
    (hY0 : (B.n : ℝ) ≤ 2 * (B.Y0.card : ℝ) + 1)
    (hp0ge : 1 - B.μ ≤ B.p0)
    (hγ10 : 1 / 10 ≤ B.μ) (hγ15 : B.μ ≤ 1 / 5)
    (hnV : Real.exp (-(1 / 200 : ℝ) * B.k) * ((B.k + B.l).choose B.l : ℝ) ≤ (B.n : ℝ))
    (hε : (B.k : ℝ) / 200 ≤ okFun95b B.basis.p0Min B.k +
      (if x320 < B.μ then B.μ * B.k / 30 else B.μ * B.k / 15))
    (hnum15 : NumericGamfOneFifth) (hnumx320 : NumericGamfX320) :
    False := by
  have ⟨mono, ineq85, hub, hk16, big39, big42a, big42b, bigY62_1, bigY62_2, big13,
    hp0Min⟩ := hbook
  have hkpos : 0 < B.k := lt_of_lt_of_le B.l_pos B.l_le_k
  have hkR : (0 : ℝ) < (B.k : ℝ) := by exact_mod_cast hkpos
  have hμ1 : B.μ < 1 := by rw [hγeq, div_lt_one (by positivity)]; linarith
  -- `t ≥ 2k/3` from `Far_9_3`
  have ht23 := B.card_redSteps_ge_far mono bigX75 big53 ineq85 hbig41 bigzz81 hub hk16 big39
      bigY65B big42a
    big42b bigX71 bigY62_1 bigY62_2 hphimono hnum93 hp0eps hγeq
    (by rw [min_eq_left (by linarith)]; exact hnV) hX0
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  -- `Far_9_5` at `δ := 1/200`, `η := 0`
  have h52 := B.card_ySeq_halted_ge_far (1 / 200) 0 bigX75 big53 ineq85 hbig41 bigzz81 hub hk16
      big39 bigY65B
    big42a big42b bigY62_1 bigY62_2 big13 hp0Min hγeq hnV hY0 (by linarith) (by linarith) le_rfl
  rw [← htdef] at h52
  simp only [sub_zero] at h52
  rw [div_self (by linarith : (1 : ℝ) - B.μ ≠ 0), one_pow, mul_one] at h52
  -- the case split on `x320 < B.μ`, matching Isabelle's `if`
  have hbound : Real.exp ((1 / 200 : ℝ) * B.k - okFun95b B.basis.p0Min B.k) ≤
      (1 - B.μ) ^ (B.μ * t / (1 - B.μ) : ℝ) * Real.exp (B.μ * (t : ℝ) ^ 2 / (2 * B.k)) := by
    by_cases hcase : x320 < B.μ
    · rw [ite_eq_left hcase] at hε
      exact closer102_case_true_bound B.μ t B.k B.basis.p0Min hγ10 hγ15 hkpos ht23 hε hnum15
    · rw [ite_eq_right hcase] at hε
      exact closer102_case_false_bound B.μ t B.k B.basis.p0Min hγ10 (not_lt.1 hcase) hkpos ht23 hε
        hnumx320
  -- `exp(a)·exp(-a) = 1`, so `1 ≤ (bound) · exp(-(1/200)k + ok_fun_95b)`
  have h1 : 1 ≤ (1 - B.μ) ^ (B.μ * t / (1 - B.μ) : ℝ) * Real.exp (B.μ * (t : ℝ) ^ 2 / (2 * B.k)) *
      Real.exp (-(1 / 200 : ℝ) * B.k + okFun95b B.basis.p0Min B.k) := by
    calc (1 : ℝ) = Real.exp ((1 / 200 : ℝ) * B.k - okFun95b B.basis.p0Min B.k) *
          Real.exp (-(1 / 200 : ℝ) * B.k + okFun95b B.basis.p0Min B.k) := by
          rw [← Real.exp_add]; norm_num
      _ ≤ _ := by gcongr
  have hfinal : (((B.k - t + B.l).choose B.l : ℕ) : ℝ) ≤ (B.ySeq B.haltedPoint).card :=
    calc (((B.k - t + B.l).choose B.l : ℕ) : ℝ)
        = 1 * (((B.k - t + B.l).choose B.l : ℕ) : ℝ) := (one_mul _).symm
      _ ≤ ((1 - B.μ) ^ (B.μ * t / (1 - B.μ) : ℝ) * Real.exp (B.μ * (t : ℝ) ^ 2 / (2 * B.k)) *
          Real.exp (-(1 / 200 : ℝ) * B.k + okFun95b B.basis.p0Min B.k)) *
            (((B.k - t + B.l).choose B.l : ℕ) : ℝ) := by gcongr
      _ = Real.exp (-(1 / 200 : ℝ) * B.k + okFun95b B.basis.p0Min B.k) *
          (1 - B.μ) ^ (B.μ * t / (1 - B.μ) : ℝ) * Real.exp (B.μ * (t : ℝ) ^ 2 / (2 * B.k)) *
            (((B.k - t + B.l).choose B.l : ℕ) : ℝ) := by ring
      _ ≤ _ := h52
  exact B.off_diagonal_conclusion (by exact_mod_cast hfinal)

end Book

end CGMS

end Closer102Aux

/-!
### `Closer_10_2`

Lean counterpart of Isabelle's `Closer_10_2` (`Closer_To_Diagonal.thy` lines 203–225, in locale
`No_Cliques`): assembles `toBook` and `closer_10_2_aux` into a single contradiction stated
directly on the ambient `NoCliques` bundle, with no `Book`/`Book'` interpretation left over. This
has the same shape as the assembly `false_of_graphDensity_ge_far` of `toBook` and `far_9_2_aux`,
and is copied almost
verbatim (this lemma has no `η`, unlike `Far_9_2`, so `gd`/`p0_min_OK` are phrased directly
against `1-γ` rather than `1-γ-η`). As there, the two `B`-dependent hypotheses of
`closer_10_2_aux` (`hphimono`, `hp0eps`) are threaded via `hall`, universally quantified over any
`B` arising from `toBook` with this `P`/`basis`/`μ := γ`.
-/

section Closer102

namespace CGMS

namespace NoCliques

variable (P : NoCliques)

open Classical in
/-- **`Closer_10_2`**. Lean counterpart of Isabelle's `Closer_To_
Diagonal.thy` lines 203–225. -/
theorem false_of_graphDensity_ge_closer (basis : BookBasis)
    (hbook : BookSizeConditions basis P.k)
    (bigX75 : BigX75 ((P.l : ℝ) / ((P.k : ℝ) + P.l)) P.l)
    (big53 : BigRed53 ((P.l : ℝ) / ((P.k : ℝ) + P.l)) P.l)
    (hbig41 : BigBlue41 ((P.l : ℝ) / ((P.k : ℝ) + P.l)) P.l)
    (bigzz81 : BigZZ81 ((P.l : ℝ) / ((P.k : ℝ) + P.l)) P.l)
    (bigY65B : BigY65Bblue P.l)
    (bigX71 : BigX71 ((P.l : ℝ) / ((P.k : ℝ) + P.l)) P.l)
    -- the two `B`-dependent facts, universally quantified over
    -- any `B` arising from `toBook` with this `P`/`basis`/`μ := γ`:
    (hall : ∀ B : Book, B.toNoCliques = P → B.basis = basis →
        B.μ = (P.l : ℝ) / ((P.k : ℝ) + P.l) →
      PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k))
    (hnum93 : BigFar93Numeric ((P.l : ℝ) / ((P.k : ℝ) + P.l)) P.k)
    (hε : (P.k : ℝ) / 200 ≤ okFun95b basis.p0Min P.k +
      (if x320 < (P.l : ℝ) / ((P.k : ℝ) + P.l) then
        ((P.l : ℝ) / ((P.k : ℝ) + P.l)) * P.k / 30
      else ((P.l : ℝ) / ((P.k : ℝ) + P.l)) * P.k / 15))
    (hnum15 : NumericGamfOneFifth) (hnumx320 : NumericGamfX320)
    -- `Closer_10_2`'s own hypotheses:
    (gd : 1 - (P.l : ℝ) / ((P.k : ℝ) + P.l) ≤ graphDensity P.Red)
    (p0MinOK : basis.p0Min ≤ 1 - (P.l : ℝ) / ((P.k : ℝ) + P.l))
    (hγ10 : 1 / 10 ≤ (P.l : ℝ) / ((P.k : ℝ) + P.l))
    (hγ15 : (P.l : ℝ) / ((P.k : ℝ) + P.l) ≤ 1 / 5)
    (hnV : Real.exp (-(P.k : ℝ) / 200) * ((P.k + P.l).choose P.l : ℝ) ≤ (P.n : ℝ)) :
    False := by
  have ⟨mono, ineq85, hub, hk16, big39, big42a, big42b, bigY62_1, bigY62_2, big13,
    hp0Min⟩ := hbook
  classical
  have hlR : (0 : ℝ) < P.l := by exact_mod_cast P.l_pos
  have hkR : (0 : ℝ) < P.k := by exact_mod_cast P.l_pos.trans_le P.l_le_k
  have hklR : (0 : ℝ) < (P.k : ℝ) + P.l := by linarith
  have hμ1 : (P.l : ℝ) / ((P.k : ℝ) + P.l) < 1 := by
    rw [div_lt_one hklR]; linarith
  obtain ⟨B, hBP, hBbasis, hBμ, hBl2, hBX0, hBY0, hBX0eq, hBgdle⟩ :=
    P.toBook basis _ (div_pos hlR hklR) hμ1 (le_trans p0MinOK gd)
  have hBk : B.k = P.k := by rw [hBP]
  have hBl : B.l = P.l := by rw [hBP]
  have hBn : B.n = P.n := by rw [hBP]
  -- restate each `P`-level hypothesis over `B`
  have bigX75' : BigX75 B.μ B.l := by rwa [hBμ, hBl]
  have big53' : BigRed53 B.μ B.l := by rwa [hBμ, hBl]
  have ineq85' : Inequality85 B.k := by rwa [hBk]
  have hbig41' : BigBlue41 B.μ B.l := by rwa [hBμ, hBl]
  have bigzz81' : BigZZ81 B.μ B.l := by rwa [hBμ, hBl]
  have hub' : BigHeightUpperBound B.k := by rwa [hBk]
  have hk16' : 16 ≤ B.k := by rwa [hBk]
  have big39' : Big39 B.k := by rwa [hBk]
  have bigY65B' : BigY65Bblue B.l := by rwa [hBl]
  have big42a' : Big42a B.k := by rwa [hBk]
  have big42b' : Big42b B.k := by rwa [hBk]
  have bigX71' : BigX71 B.μ B.l := by rwa [hBμ, hBl]
  have bigY62_1' : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1 := by rwa [hBk]
  have bigY62_2' : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2 := by rwa [hBk]
  obtain ⟨hphimono, hp0eps⟩ := hall B hBP hBbasis hBμ
  have hnum93' : BigFar93Numeric B.μ B.k := by rwa [hBμ, hBk]
  have big13' : eps B.k ^ ((1 : ℝ) / 2) ≤ 1 / 3 := by rwa [hBk]
  have hp0Min' : 2 * eps B.k ^ ((1 : ℝ) / 2) < B.basis.p0Min := by rwa [hBk, hBbasis]
  have hγeq : B.μ = (B.l : ℝ) / ((B.k : ℝ) + B.l) := by rwa [hBk, hBl]
  have hBnR : (B.n : ℝ) = (P.n : ℝ) := by exact_mod_cast hBn
  have hX0 : (B.n : ℝ) / 2 ≤ (B.X0.card : ℝ) := by linarith [hBX0, hBnR]
  have hY0 : (B.n : ℝ) ≤ 2 * (B.Y0.card : ℝ) + 1 := by
    have hnat : P.n ≤ 2 * (P.n / 2) + 1 := by omega
    rw [← hBY0] at hnat
    have : (P.n : ℝ) ≤ 2 * (B.Y0.card : ℝ) + 1 := by exact_mod_cast hnat
    linarith [this, hBnR]
  -- `B.p0 = genDensity B.Red B.X0 B.Y0 ≥ graphDensity P.Red ≥ 1-γ`.
  have hp0ge : 1 - B.μ ≤ B.p0 := by
    rw [hBμ]
    calc 1 - (P.l : ℝ) / ((P.k : ℝ) + P.l) ≤ graphDensity P.Red := gd
      _ ≤ genDensity B.Red B.X0 B.Y0 := hBgdle
      _ = B.p0 := rfl
  have hγ10' : 1 / 10 ≤ B.μ := by rwa [hBμ]
  have hγ15' : B.μ ≤ 1 / 5 := by rwa [hBμ]
  have hnV' : Real.exp (-(1 / 200 : ℝ) * B.k) * ((B.k + B.l).choose B.l : ℝ) ≤ (B.n : ℝ) := by
    rw [hBk, hBl, hBn, show -(1 / 200 : ℝ) * P.k = -(P.k : ℝ) / 200 by ring]
    exact hnV
  have hε' : (B.k : ℝ) / 200 ≤ okFun95b B.basis.p0Min B.k +
      (if x320 < B.μ then B.μ * B.k / 30 else B.μ * B.k / 15) := by
    rwa [hBk, hBμ, hBbasis]
  have hbook' : BookSizeConditions B.basis B.k :=
    { mono, ineq85 := ineq85', hub := hub', hk16 := hk16', big39 := big39', big42a := big42a',
      big42b := big42b', bigY62_1 := bigY62_1', bigY62_2 := bigY62_2', big13 := big13',
      hp0Min := hp0Min' }
  exact B.closer_10_2_aux hbook' bigX75' big53' hbig41' bigzz81'
    bigY65B' bigX71' hphimono hnum93' hp0eps
    hγeq hX0 hY0 hp0ge hγ10' hγ15' hnV' hε' hnum15 hnumx320

end NoCliques

end CGMS

end Closer102

/-!
### `Closer_10_1` case 1's `Closer_10_2` recursion

Lean counterpart of `Closer_To_Diagonal.thy` lines 685–757 (inside `Closer_10_1`'s case `γ>1/10`,
case 1 `m<max_m`): from the bound `1-γ' ≤ graphDensity(P.Red.comap f)` of
`closer101_central_vertex`, recurse into `NoCliques.false_of_graphDensity_ge_closer` on a fresh
`NoCliques.restrictL` bundle over `U`, with forbidden clique size `l-m`. This mirrors the
recursion of `far91_false_branch` into `Far_9_2`, including its bridging technique between
`ℕ`-cast subtraction and real subtraction (the internal `γ` of `false_of_graphDensity_ge_closer` is
phrased via the
`l := P.l - W.card` field of `restrictL`, a literal `ℕ` subtraction, while the `γ'` of
`closer101_central_vertex` uses real subtraction) and its `hall`-witness-quantification trick (the
`NoCliques.restrictL` bundle depends on the `¬HasBlueClique` witness, which is only produced
inside the `by_contra` step of this theorem).
-/

section Closer101Case1

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques)

/-- **`Closer_10_1` case 1's `Closer_10_2` recursion**. Lean counterpart
of `Closer_To_Diagonal.thy` lines 685–757. -/
theorem closer101_case1 {W U : Finset P.V}
    (hUdef : U = Finset.univ.filter (fun v => ∀ w ∈ W, P.Blue.Adj v w))
    (hWgood : P.isGoodClique101 P.n W)
    (hWmax : ∀ K : Finset P.V, P.isGoodClique101 P.n K →
      K.card ≤ maxM P.l P.k → K.card ≤ W.card)
    (hWlt : W.card < maxM P.l P.k) (hUcard1 : 1 < U.card)
    (hγ15 : (P.l : ℝ) / ((P.k : ℝ) + P.l) ≤ 1 / 5)
    (hγ'ge : 1 / 10 ≤ ((P.l : ℝ) - W.card) / ((P.k + P.l : ℝ) - W.card))
    -- pass-through numeric facts needed for the `U_MINUS_M`-style derivation of `hnV`
    -- (`closer101_n_ulb_gt_l1m`/`closer101_hnv_le`), matching the hypothesis set of
    -- `closer101_cardU_gt` (minus `Big101b`, not needed here since case 1 already supplies
    -- the *exact* `γ'≥1/10`):
    (hk36 : 36 ≤ P.k) (hl4k : 4 * P.l ≤ P.k) (hbig101a : Big101a P.k) (hln10 : NumericLog10)
    (hnexp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k))
    (hn2exp_gt : ((P.k + P.l).choose P.l : ℝ) <
      (P.n : ℝ) / 2 * Real.exp (((P.l : ℝ) / ((P.k : ℝ) + P.l) / 40) * P.k))
    (basis : BookBasis) (hp0min101 : basis.p0Min ≤ 1 - 1 / 5)
    (hbook : BookSizeConditions basis P.k)
    (bigX75 : BigX75 (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ)))
      (P.l - W.card))
    (big53 : BigRed53 (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ)))
      (P.l - W.card))
    (hbig41 : BigBlue41 (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ)))
      (P.l - W.card))
    (bigzz81 : BigZZ81 (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ)))
      (P.l - W.card))
    (bigY65B : BigY65Bblue (P.l - W.card))
    (bigX71 : BigX71 (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ)))
      (P.l - W.card))
    (hall : ∀ (hnoBlue : ¬ HasBlueClique
        (P.C.pullback (Function.Embedding.subtype (· ∈ U))) (P.l - W.card)) (B : Book),
      B.toNoCliques = P.restrictL U (P.l - W.card) (by omega) hnoBlue →
        B.basis = basis →
        B.μ = (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) →
      PhiIneq B.μ B.bigbeta ∧ (1 / (B.k : ℝ) < B.p0 - 3 * eps B.k))
    (hnum93 : BigFar93Numeric
      (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) P.k)
    (hε : (P.k : ℝ) / 200 ≤ okFun95b basis.p0Min P.k +
      (if x320 < (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) then
        (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) * P.k / 30
      else (((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ))) * P.k / 15))
    (hnum15 : NumericGamfOneFifth) (hnumx320 : NumericGamfX320) :
    False := by
  have hml : W.card < P.l := P.isGoodClique101_card_lt hWgood
  have hl'k : P.l - W.card ≤ P.k := by omega
  set f : ↥U ↪ P.V := (Function.Embedding.subtype (· ∈ U)) with hfdef
  have hUc : Fintype.card ↥U = U.card := Fintype.card_coe U
  have hgoal_eq : ((P.l - W.card : ℕ) : ℝ) / ((P.k : ℝ) + ((P.l - W.card : ℕ) : ℝ)) =
      ((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card) := by
    rw [Nat.cast_sub hml.le]; ring
  have hmlR : (W.card : ℝ) < P.l := by exact_mod_cast hml
  have hkmR : (0 : ℝ) < ((P.k : ℝ) + P.l) - W.card := by
    have := (Nat.cast_nonneg P.k : (0 : ℝ) ≤ P.k); linarith
  -- the new density is at most the old one
  have hγγ' : ((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card) ≤
      (P.l : ℝ) / ((P.k : ℝ) + P.l) := by
    have hkR : (0 : ℝ) ≤ P.k := Nat.cast_nonneg _
    have hmR : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    rw [div_le_div_iff₀ hkmR (by linarith)]
    nlinarith [mul_nonneg hkR hmR]
  have hexists : HasBlueClique (P.C.pullback f) (P.l - W.card) := by
    by_contra hnoBlue
    apply (P.restrictL U (P.l - W.card) hl'k hnoBlue).false_of_graphDensity_ge_closer basis hbook
        bigX75 big53
      hbig41 bigzz81 bigY65B bigX71
      (hall hnoBlue) hnum93 hε hnum15 hnumx320
    · -- `gd`
      have hgd101 := P.closer101_central_vertex hUdef hWgood hWmax hWlt hUcard1
      rw [← hfdef] at hgd101
      have hRedeq : P.Red.comap f = (P.restrictL U (P.l - W.card) hl'k hnoBlue).Red :=
        (P.restrictL_Red (U := U) (l' := P.l - W.card) (hl'k := hl'k) (hnb := hnoBlue)).symm
      have hcomapcompl : P.Blue.comap f = (P.Red.comap f)ᶜ := by
        ext a b
        simp only [SimpleGraph.comap_adj, P.blue_eq_compl_red, SimpleGraph.compl_adj,
          f.injective.ne_iff]
      rw [graphDensity_congr hcomapcompl] at hgd101
      have hcompl := graphDensity_add_graphDensity_compl (P.Red.comap f) (by omega)
      -- both decidability instances are built at their own vertex types
      have hgdeq2 := @graphDensity_congr _ _ _ _
        (inferInstance : DecidableRel (P.Red.comap f).Adj)
        (inferInstance : DecidableRel (P.restrictL U (P.l - W.card) hl'k hnoBlue).Red.Adj)
        hRedeq
      have hRedbound : 1 - ((P.l : ℝ) - W.card) / (((P.k : ℝ) + P.l) - W.card) ≤
          graphDensity (P.Red.comap f) := by linarith
      rw [hgdeq2] at hRedbound
      rw [restrictL_l, restrictL_k, hgoal_eq]
      exact hRedbound
    · -- `p0MinOK`
      rw [restrictL_l, restrictL_k, hgoal_eq]
      linarith [hp0min101, hγ15, hγγ']
    · -- `1/10 ≤ γ'`
      rw [restrictL_l, restrictL_k, hgoal_eq]
      linarith [hγ'ge]
    · -- `γ' ≤ 1/5`
      rw [restrictL_l, restrictL_k, hgoal_eq]
      linarith [hγ15, hγγ']
    · -- `hnV`
      rw [restrictL_k, restrictL_l, restrictL_n]
      -- `k/10 ≤ l-m`, from the exact `γ'≥1/10`
      have hk9lm : (P.k : ℝ) ≤ 9 * ((P.l : ℝ) - W.card) := by
        have := (le_div_iff₀ hkmR).1 hγ'ge
        linarith
      have hk10le : P.k / 10 ≤ P.l - W.card := by
        have h1 : ((P.k / 10 : ℕ) : ℝ) ≤ (P.k : ℝ) / 10 := Nat.cast_div_le
        have h3 : ((P.k / 10 : ℕ) : ℝ) ≤ ((P.l - W.card : ℕ) : ℝ) := by
          rw [Nat.cast_sub hml.le]; linarith
        exact_mod_cast h3
      have hUMM := closer101_n_ulb_gt_l1m hml hk36 hl4k hbig101a hln10 hγ15 hk10le hnexp_gt
      have hcardU : (P.n : ℝ) *
          (∏ j ∈ Finset.range W.card, ((P.l : ℝ) - j) / ((P.k : ℝ) + P.l - j)) - W.card ≤
          (U.card : ℝ) := by
        rw [hUdef]; exact hWgood.2
      exact closer101_hnv_le hml (by omega) hγ15 hn2exp_gt hUMM hcardU
  -- Extract the actual clique and bridge back to `P.V`.
  obtain ⟨s, hs⟩ := hexists
  have hcomap : EdgeLabeling.labelGraph (P.C.pullback f) false = P.Blue.comap f :=
    TopEdgeLabeling.labelGraph_pullback P.C f false
  rw [BlueClique, hcomap] at hs
  have hpush : P.Blue.IsNClique (P.l - W.card) (s.map f) := isNClique_of_isNClique_comap hs
  have hKsub : (s.map f) ⊆ U := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    rw [hfdef]
    exact y.property
  have hUW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro v hvU hvW
    rw [hUdef, Finset.mem_filter] at hvU
    exact P.Blue.irrefl (hvU.2 v hvW)
  have hdisjKW : Disjoint (s.map f) W := hUW.mono_left hKsub
  have hcard_sum : (s.map f).card + W.card = P.l := by
    have : (s.map f).card = P.l - W.card := hpush.card_eq
    omega
  have hext := P.extend_blue_clique hWgood.1 hpush.isClique (hUdef ▸ hKsub) hdisjKW hcard_sum
  exact P.noBlueClique hext

end NoCliques

end CGMS

end Closer101Case1

/-!
### `Closer_10_1`'s case `γ>1/10` preamble

Lean counterpart of the opening arithmetic of Isabelle's `Closer_10_1`, case `γ>1/10`
(`Closer_To_Diagonal.thy` lines 340–373): from the by-contradiction assumption
`¬(RN k l ≤ exp(-δk+3)·(k+l choose l))` (`δ := γ/40`; note the `+3`/`-3` here versus the `+1`/`-1`
of `Far_9_1`), it derives `n·exp(δk) > (k+l choose l)` (`nexp_gt`) and the tighter
`(n/2)·exp(δk) > (k+l choose l)` (`n2exp_gt`) for `n := RN k l - 1`, mirroring `far91_preamble`
almost exactly.
-/

section Closer101Preamble

namespace CGMS

open SimpleGraph

open Real

/-- **`Closer_10_1`'s case `γ>1/10` preamble**. Lean counterpart of
`Closer_To_Diagonal.thy` lines 340–373. -/
theorem closer101_preamble_gt_tenth (l k : ℕ) (hl3 : 3 ≤ l) (hk12 : 12 ≤ k)
    (hcon : ¬ (ramseyNumber ![k, l] : ℝ) ≤
      Real.exp (-((l : ℝ) / ((k : ℝ) + l) / 40) * k + 3) * ((k + l).choose l : ℝ)) :
    ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) *
        Real.exp (((l : ℝ) / ((k : ℝ) + l) / 40) * k) > ((k + l).choose l : ℝ) ∧
      ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) / 2 *
          Real.exp (((l : ℝ) / ((k : ℝ) + l) / 40) * k) > ((k + l).choose l : ℝ) ∧
      ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) / 2 *
          Real.exp (((l : ℝ) / ((k : ℝ) + l) / 40) * k) > ((k + l).choose l : ℝ) * Real.exp 2 := by
  set δ : ℝ := (l : ℝ) / ((k : ℝ) + l) / 40 with hδdef
  have hRN : 12 ≤ ramseyNumber ![k, l] :=
    hk12.trans (le_ramseyNumber_of_two_le (by omega : 2 ≤ l))
  have hR : (12 : ℝ) ≤ (ramseyNumber ![k, l] : ℝ) := by exact_mod_cast hRN
  have hn : ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) = (ramseyNumber ![k, l] : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  -- `RN k l / exp 1 < n / 2`, as `step12` of `far91_preamble`
  have step12 : (ramseyNumber ![k, l] : ℝ) / Real.exp 1 <
      ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) / 2 := by
    have := Real.exp_one_gt_d9
    rw [hn, div_lt_div_iff₀ (Real.exp_pos 1) two_pos]
    nlinarith [mul_nonneg (sub_nonneg.2 hR) (by linarith : (0 : ℝ) ≤ Real.exp 1 - 2)]
  push Not at hcon
  have hE : 0 < Real.exp (δ * k) := Real.exp_pos _
  have hFE : Real.exp (-δ * k + 3) * Real.exp (δ * k) = Real.exp 3 := by
    rw [← Real.exp_add]; congr 1; ring
  -- `C < RN / exp 3 · exp (δk)`
  have step_b : ((k + l).choose l : ℝ) <
      (ramseyNumber ![k, l] : ℝ) / Real.exp 3 * Real.exp (δ * k) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (Real.exp_pos 3)]
    calc ((k + l).choose l : ℝ) * Real.exp 3
        = (Real.exp (-δ * k + 3) * ((k + l).choose l : ℝ)) * Real.exp (δ * k) := by
          rw [← hFE]; ring
      _ < _ := by gcongr
  -- `C · exp 2 < (n/2) · exp (δk)`, using `exp 3 = exp 1 · exp 2` and `step12`
  have h3 : ((k + l).choose l : ℝ) * Real.exp 2 <
      ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) / 2 * Real.exp (δ * k) := by
    have : ((k + l).choose l : ℝ) <
        (((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) / 2 * Real.exp (δ * k)) / Real.exp 2 :=
      calc _ < _ := step_b
        _ = (ramseyNumber ![k, l] : ℝ) / Real.exp 1 / Real.exp 2 * Real.exp (δ * k) := by
          rw [show Real.exp 3 = Real.exp 1 * Real.exp 2 by rw [← Real.exp_add]; norm_num,
            div_mul_eq_div_div]
        _ < ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) / 2 / Real.exp 2 * Real.exp (δ * k) := by gcongr
        _ = _ := by ring
    rwa [lt_div_iff₀ (Real.exp_pos 2)] at this
  have h2 : ((k + l).choose l : ℝ) <
      ((ramseyNumber ![k, l] - 1 : ℕ) : ℝ) / 2 * Real.exp (δ * k) :=
    lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp (by norm_num))) h3
  refine ⟨?_, h2, h3⟩
  have := mul_nonneg (Nat.cast_nonneg (ramseyNumber ![k, l] - 1) : (0 : ℝ) ≤ _) hE.le
  linarith

end CGMS

end Closer101Preamble
