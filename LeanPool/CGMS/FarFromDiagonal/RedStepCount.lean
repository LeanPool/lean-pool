/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.FarFromDiagonal.GoodCliques
public import LeanPool.CGMS.Zigzag.Lemma
import LeanPool.CGMS.BoundingY.Lemma
import LeanPool.CGMS.Ramsey.Pullback
import LeanPool.CGMS.ForMathlib.Combinatorics
import LeanPool.CGMS.ForMathlib.SimpleGraph

/-!
# Lemma 9.3 and its ingredients: Stirling, `choose_ge_two_pow_mul`, `RN34_le_2powr_ok`,
`choose_sub_le_exp_mul_pow_mul_choose`

Lemma 9.3 of the paper (`Far_9_3` in Isabelle) says that, for a book of the relevant shape, the
number of red steps is at least `2k/3`. Its proof combines the lower bound `choose_ge_two_pow_mul`
on
`(k+l choose l)` (derived from Stirling's formula), the bound `X_7_1` on the size of `X`, the
bound `Y_6_2_halted` on `Y`, the bound `ZZ_8_5` on the number of steps of a particular kind, and a
classical Ramsey-number estimate `RN34_le_2powr_ok`, with a purely analytic last step that is
supplied as explicit hypotheses. This file proves these ingredients and `card_redSteps_ge_far`
itself; it also
proves the numeric estimates `far91_expexp_le_pow`, `far91_n_ulb_gt_3l1m` and `far91_hnV_le` and the
binomial bound `choose_sub_le_exp_mul_pow_mul_choose`, which are used in the proof of Theorem 9.1.

This file translates part of the Isabelle theory `Far_From_Diagonal.thy` (lines 1–1226) from
L. C. Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.stir`, `CGMS.logstir`: the Stirling error term and its logarithmic form.
* `CGMS.choose_ge_two_pow_mul`: the lower bound `(k+l).choose l ≥ 2^(okFun94 k)·γ^(-l)·(1-γ)^(-k)`.
* `CGMS.rn34_le_2powr_ok`: the Ramsey-number bound `RN(k,⌈l^(3/4)⌉) ≤ 2^(⌈k^(3/4)⌉·log₂ k)`.
* `CGMS.Book.card_redSteps_ge_far`: Lemma 9.3, the number of red steps is at least `2k/3`.
* `CGMS.choose_sub_le_exp_mul_pow_mul_choose`: the bound `(k+l-t choose l) ≤
  exp(-γ(t-1)²/(2k))·(k/(k+l))^t·(k+l choose l)`.
* `CGMS.far91_hnV_le`: the numeric chain needed to apply Lemma 9.2 inside the proof of Theorem 9.1.
* `CGMS.NoCliques.no_RedU_clique`: the restriction of the Red graph to any `U` has no `k`-clique.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `exp(δk)·exp(-δ'k) ≤ (1+ξ)^m`

Lean counterpart of `Far_From_Diagonal.thy` lines 405–412 (inside the `False` branch of `Far_9_1`,
`expexp`): `δ := γ/20`, `δ' := γ'/20` (`γ := l/(k+l)`, `γ' := (l-m)/(k+l-m)`). This is needed for
the `hnV`-equivalent numeric chain feeding `Far_9_2`.
-/

section Far91ExpexpLePow

namespace CGMS

/-- **`exp(δk)·exp(-δ'k) ≤ (1+ξ)^m`**. Lean counterpart of `Far_From_Diagonal.thy` lines 405–412
(`expexp`). -/
private theorem far91_expexp_le_pow {k l m : ℕ} (hml : m < l) (hk : 0 < k)
    (hnum : NumericExpOneTwentieth) :
    Real.exp ((((l : ℝ) / ((k : ℝ) + l)) / 20) * k) *
      Real.exp (-((((l : ℝ) - m) / (((k : ℝ) + l) - m)) / 20) * k) ≤
      (1 + 1 / 15 : ℝ) ^ m := by
  have hYMK := far91_YMK hml hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hln : (1 : ℝ) / 20 ≤ Real.log (1 + 1 / 15) :=
    (Real.le_log_iff_exp_le (by norm_num)).2 hnum
  have hmul := mul_le_mul_of_nonneg_right hYMK hkR.le
  rw [show (m : ℝ) / k * k = m by field_simp] at hmul
  calc Real.exp ((((l : ℝ) / ((k : ℝ) + l)) / 20) * k) *
        Real.exp (-((((l : ℝ) - m) / (((k : ℝ) + l) - m)) / 20) * k)
      = Real.exp ((((l : ℝ) / ((k : ℝ) + l)) / 20) * k +
          (-((((l : ℝ) - m) / (((k : ℝ) + l) - m)) / 20) * k)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((m : ℝ) * Real.log (1 + 1 / 15)) :=
        Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg m :
          (0 : ℝ) ≤ m)])
    _ = _ := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]

end CGMS

end Far91ExpexpLePow


/-!
### `exp(-δ'k)·(k+(l-m) choose(l-m)) ≤ card U`

Lean counterpart of `Far_From_Diagonal.thy` lines 413–420 (inside the `False` branch of
`Far_9_1`): the `hnV`-equivalent chain that `Far_9_2` needs for the `(l-m,k)` instance, combining
`n2exp_gt` (from `far91_preamble`), `expexp` (`far91_expexp_le_pow`), `kl_choose` and `U_MINUS_M`
(`far91_n_ulb_gt_3l1m`) exactly as Isabelle's own `also have` chain does.
-/

section Far91HnvLe

namespace CGMS

/-- **`exp(-δ'k)·(k+(l-m) choose(l-m)) ≤ card U`**. Lean counterpart of
`Far_From_Diagonal.thy` lines 413–420. -/
theorem far91_hnV_le {l k m n Ucard : ℕ} (hml : m < l) (hk : 0 < k)
    (hnum : NumericExpOneTwentieth) (hl9k : 9 * l ≤ k)
    (hn2exp_gt : ((k + l).choose l : ℝ) <
      (n : ℝ) / 2 * Real.exp ((l : ℝ) / ((k : ℝ) + l) / 20 * k))
    (hnexp_gt : ((k + l).choose l : ℝ) <
      (n : ℝ) * Real.exp ((l : ℝ) / ((k : ℝ) + l) / 20 * k))
    (hcardU : (n : ℝ) * uLowerBoundRatio l k m - m ≤ (Ucard : ℝ)) :
    Real.exp (-((((l : ℝ) - m) / (((k : ℝ) + l) - m)) / 20) * k) *
        ((k + l - m).choose (l - m) : ℝ) ≤ (Ucard : ℝ) := by
  have hexpexp := far91_expexp_le_pow hml hk hnum
  have hfin := far91_n_ulb_gt_3l1m hl9k hml hnum hnexp_gt
  have hPMpos : (0 : ℝ) < ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i) :=
    Finset.prod_pos fun i hi => by
      have : (i : ℝ) < l := by exact_mod_cast (Finset.mem_range.1 hi).trans hml
      exact div_pos (by linarith) (by linarith [(Nat.cast_pos.2 hk : (0 : ℝ) < k)])
  rw [show ((k + l - m).choose (l - m) : ℝ) = ((k + l).choose l : ℝ) *
      ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i) by
    rw [kl_choose l k m hml]; field_simp]
  have hmR : (m : ℝ) < l := by exact_mod_cast hml
  calc Real.exp (-((((l : ℝ) - m) / (((k : ℝ) + l) - m)) / 20) * k) *
        (((k + l).choose l : ℝ) * ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i))
      ≤ Real.exp (-((((l : ℝ) - m) / (((k : ℝ) + l) - m)) / 20) * k) *
          (((n : ℝ) / 2 * Real.exp ((l : ℝ) / ((k : ℝ) + l) / 20 * k)) *
            ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i)) := by gcongr
    _ = (n : ℝ) / 2 * (Real.exp ((l : ℝ) / ((k : ℝ) + l) / 20 * k) *
          Real.exp (-((((l : ℝ) - m) / (((k : ℝ) + l) - m)) / 20) * k) *
          ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i)) := by ring
    _ ≤ (n : ℝ) / 2 * ((1 + 1 / 15 : ℝ) ^ m *
          ∏ i ∈ Finset.range m, ((l : ℝ) - i) / ((k + l : ℝ) - i)) := by gcongr
    _ = (n : ℝ) / 2 * uLowerBoundRatio l k m := by unfold uLowerBoundRatio; ring
    _ ≤ (n : ℝ) * uLowerBoundRatio l k m - m := by linarith
    _ ≤ (Ucard : ℝ) := hcardU

end CGMS

end Far91HnvLe

/-!
### `no_RedU_K`

Lean counterpart of `Far_From_Diagonal.thy` lines 385–387 (inside the `False` branch of
`Far_9_1`): the restriction of `Red` to any `U : Finset P.V` has no `k`-clique,
*unconditionally*. No `ccontr`/case-split is needed, since it follows directly from
`P.noRedClique` regardless of what forbidden Blue-clique size the eventual `NoCliques.restrictL`
bundle uses.
-/

section Far91NoRedUClique

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques)

/-- **`no_RedU_K`**: no `k`-clique in `Red` restricted to any `U`, given directly by
`P.noRedClique`. This is the same content as the `noRedClique` field of `restrictL`, exposed
standalone so it can be supplied before choosing the `l'`/`noBlueClique` parameters of
`restrictL`. Lean counterpart of `Far_From_Diagonal.thy` lines 385–387. -/
private theorem no_RedU_clique (U : Finset P.V) :
    ¬ HasRedClique (P.C.pullback (Function.Embedding.subtype (· ∈ U))) P.k := by
  intro ⟨K, hK⟩
  apply P.noRedClique
  have hcomap : EdgeLabeling.labelGraph (P.C.pullback (Function.Embedding.subtype (· ∈ U))) true =
      P.Red.comap (Function.Embedding.subtype (· ∈ U)) :=
    TopEdgeLabeling.labelGraph_pullback P.C (Function.Embedding.subtype (· ∈ U)) true
  rw [RedClique, hcomap] at hK
  exact ⟨_, isNClique_of_isNClique_comap hK⟩

end NoCliques

end CGMS

end Far91NoRedUClique

/-!
### The Stirling-formula setup (`stir`, `logstir`)

Lean counterpart of the opening block of `Far_From_Diagonal.thy` (lines 1–325), which gives an
asymptotic form for binomial coefficients via Stirling's formula: the local definitions
`stir`/`logstir` and the basic facts `stir_ge0`/`logfact_eq_stir_times` characterizing them. The
Lean version builds on Mathlib's `Stirling` development
(`Mathlib.Analysis.SpecialFunctions.Stirling`) rather than re-deriving Stirling's formula.
-/

section Far94Setup

namespace CGMS

/-- **`stir n`**: the multiplicative Stirling-approximation error
term, `n!/(√(2πn)·(n/e)^n) - 1`. Lean counterpart of Isabelle's `stir`
(`Far_From_Diagonal.thy` line 46). -/
@[expose] noncomputable def stir (n : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) / (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) - 1

/-- **`stir n ≥ 0` for `n > 0`.** Lean counterpart of Isabelle's
`stir_ge0` (`Far_From_Diagonal.thy` line 61), immediate from
Mathlib's own `Stirling.le_factorial_stirling`. -/
theorem stir_ge0 {n : ℕ} (hn : 0 < n) : 0 ≤ stir n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have h := Stirling.le_factorial_stirling n
  unfold stir
  rw [sub_nonneg, le_div_iff₀ hpos]
  linarith [h]

/-- **`logstir n`**: `log₂((1+stir n)·√(2πn))` for `n≠0`, else `0`.
Lean counterpart of Isabelle's `logstir` (`Far_From_Diagonal.thy` line
73). -/
@[expose] noncomputable def logstir (n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.logb 2 ((1 + stir n) * Real.sqrt (2 * Real.pi * n))

/-- **`fact n = 2^(logstir n)·(n/e)^n`** for `n≠0`. Lean counterpart
of Isabelle's `logfact_eq_stir_times` (`Far_From_Diagonal.thy` line
120). -/
private theorem logfact_eq_stir_times {n : ℕ} (hn : n ≠ 0) :
    (Nat.factorial n : ℝ) = 2 ^ logstir n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  have hsqrtpos : 0 < Real.sqrt (2 * Real.pi * n) := Real.sqrt_pos.mpr (by positivity)
  have hpowpos : 0 < ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hprodpos : 0 < (1 + stir n) * Real.sqrt (2 * Real.pi * n) :=
    mul_pos (by linarith [stir_ge0 hn']) hsqrtpos
  unfold logstir
  rw [ite_eq_right hn, Real.rpow_logb (by norm_num) (by norm_num) hprodpos,
    show 1 + stir n = (Nat.factorial n : ℝ) /
      (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) by unfold stir; ring]
  field_simp

/-- **`okFun94 k`**: `-logstir k`, the `o(k)` correction term in the binomial-coefficient lower
bound `choose_ge_two_pow_mul`. Lean counterpart of Isabelle's `ok_fun_94` (`Far_From_Diagonal.thy`
line 316). -/
@[expose] noncomputable def okFun94 (k : ℕ) : ℝ := -logstir k

/-- **`MonoLogstir`**: `logstir` is monotone. Lean counterpart of Isabelle's `mono_logstir`.
It is a hypothesis of the lemmas in this file and is proved as `CGMS.monoLogstir`
(`CGMS/Main/Numerics.lean`). -/
@[expose] def MonoLogstir : Prop := Monotone logstir

/-- **The size conditions shared by the lemmas of Sections 9 and 10.** These hypotheses, all of
which hold for every large `k`, are passed unchanged from Theorems 9.1 and 10.1 down to the lemmas
they are assembled from. `mono` is proved as `CGMS.monoLogstir`; the others hold eventually by the
lemmas of `CGMS/Main/SizeConditions.lean`. -/
structure BookSizeConditions (basis : BookBasis) (k : ℕ) : Prop where
  mono : MonoLogstir
  ineq85 : Inequality85 k
  hub : BigHeightUpperBound k
  hk16 : 16 ≤ k
  big39 : Big39 k
  big42a : Big42a k
  big42b : Big42b k
  bigY62_1 : (1 + eps k) ^ 2 * eps k ^ ((1 : ℝ) / 2) ≤ 1
  bigY62_2 : (1 + eps k) ^ (2 * eps k ^ ((-1 : ℝ) / 2)) ≤ 2
  big13 : eps k ^ ((1 : ℝ) / 2) ≤ 1 / 3
  hp0Min : 2 * eps k ^ ((1 : ℝ) / 2) < basis.p0Min

end CGMS

end Far94Setup

/-!
### `choose_ge_two_pow_mul`

Lean counterpart of Isabelle's `choose_ge_two_pow_mul` (`Far_From_Diagonal.thy` lines 327–338):
`(k+l).choose l ≥ 2^(okFun94 k)·γ^(-l)·(1-γ)^(-k)`, where `γ := l/(k+l)`. As in Isabelle, the
statement does not involve a `Book`.
-/

section Fact94

namespace CGMS

/-- **`choose_ge_two_pow_mul`**: `(k+l).choose l ≥ 2^(okFun94 k)·γ^(-l)·(1-γ)^(-k)`,
where `γ := l/(k+l)`. Lean counterpart of Isabelle's `choose_ge_two_pow_mul`
(`Far_From_Diagonal.thy` lines 327–338). -/
private theorem choose_ge_two_pow_mul (mono : MonoLogstir) {k l : ℕ} (hl : 0 < l) (hlk : l ≤ k) :
    ((k + l).choose l : ℝ) ≥
      2 ^ okFun94 k * ((l : ℝ) / (k + l)) ^ (-(l : ℝ)) *
        (1 - (l : ℝ) / (k + l)) ^ (-(k : ℝ)) := by
  have hkpos : 0 < k := lt_of_lt_of_le hl hlk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hklR : (0 : ℝ) < (k : ℝ) + l := by linarith
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  set γ : ℝ := (l : ℝ) / ((k : ℝ) + l) with hγdef
  have hγpos : 0 < γ := div_pos hlR hklR
  have h1γ : 1 - γ = (k : ℝ) / ((k : ℝ) + l) := by rw [hγdef]; field_simp; ring
  have h1γpos : 0 < 1 - γ := by rw [h1γ]; positivity
  -- `okFun94 k ≤ logstir(k+l) - (logstir k + logstir l)`, from `MonoLogstir`
  have hstar : okFun94 k ≤ logstir (k + l) - (logstir k + logstir l) := by
    have hmono : logstir l ≤ logstir (k + l) := mono (by omega)
    unfold okFun94
    linarith
  -- `γ^(-l)·(1-γ)^(-k) = (k+l)^(k+l)/(k^k·l^l)`
  have e1 : γ ^ (-(l : ℝ)) = ((k : ℝ) + l) ^ l / (l : ℝ) ^ l := by
    rw [Real.rpow_neg hγpos.le, Real.rpow_natCast, hγdef, div_pow, inv_div]
  have e2 : (1 - γ) ^ (-(k : ℝ)) = ((k : ℝ) + l) ^ k / (k : ℝ) ^ k := by
    rw [Real.rpow_neg h1γpos.le, Real.rpow_natCast, h1γ, div_pow, inv_div]
  have hprod : γ ^ (-(l : ℝ)) * (1 - γ) ^ (-(k : ℝ)) =
      ((k : ℝ) + l) ^ (k + l) / ((k : ℝ) ^ k * (l : ℝ) ^ l) := by
    rw [e1, e2, div_mul_div_comm, ← pow_add, add_comm l k,
      mul_comm ((l : ℝ) ^ l) ((k : ℝ) ^ k)]
  -- `(2^logstir(k+l)/(2^logstir k·2^logstir l))·(k+l)^(k+l)/(k^k·l^l) = (k+l)!/(k!·l!)`
  have hstep4 : ((2 : ℝ) ^ logstir (k + l) / ((2 : ℝ) ^ logstir k * (2 : ℝ) ^ logstir l)) *
      (((k : ℝ) + l) ^ (k + l) / ((k : ℝ) ^ k * (l : ℝ) ^ l)) =
      (Nat.factorial (k + l) : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial l : ℝ)) := by
    have hfkl := logfact_eq_stir_times (show k + l ≠ 0 by omega)
    have hfk := logfact_eq_stir_times hkpos.ne'
    have hfl := logfact_eq_stir_times hl.ne'
    push_cast at hfkl
    rw [hfkl, hfk, hfl, div_pow, div_pow, div_pow, pow_add]
    have h2pk : (0 : ℝ) < (2 : ℝ) ^ logstir k := Real.rpow_pos_of_pos (by norm_num) _
    have h2pl : (0 : ℝ) < (2 : ℝ) ^ logstir l := Real.rpow_pos_of_pos (by norm_num) _
    have hek : (0 : ℝ) < Real.exp 1 ^ k := pow_pos hepos k
    have hel : (0 : ℝ) < Real.exp 1 ^ l := pow_pos hepos l
    field_simp
    ring
  rw [ge_iff_le, mul_assoc, hprod]
  calc (2 : ℝ) ^ okFun94 k * (((k : ℝ) + l) ^ (k + l) / ((k : ℝ) ^ k * (l : ℝ) ^ l))
      ≤ ((2 : ℝ) ^ logstir (k + l) / ((2 : ℝ) ^ logstir k * (2 : ℝ) ^ logstir l)) *
        (((k : ℝ) + l) ^ (k + l) / ((k : ℝ) ^ k * (l : ℝ) ^ l)) := by
        gcongr
        calc (2 : ℝ) ^ okFun94 k ≤ (2 : ℝ) ^ (logstir (k + l) - (logstir k + logstir l)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hstar
          _ = _ := by rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num)]
    _ = (Nat.factorial (k + l) : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial l : ℝ)) := hstep4
    _ = ((k + l).choose l : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show l ≤ k + l by omega)
        rw [Nat.add_sub_cancel] at h
        have hR : ((k + l).choose l : ℝ) * (Nat.factorial l : ℝ) * (Nat.factorial k : ℝ) =
            (Nat.factorial (k + l) : ℝ) := by exact_mod_cast h
        rw [div_eq_iff (by positivity)]
        linarith

end CGMS

end Fact94

/-!
### `RN34_le_2powr_ok`

Lean counterpart of Isabelle's `RN34_le_2powr_ok` (`Far_From_Diagonal.thy` lines 596–600):
`RN(k,l34) ≤ 2^(k34·log₂ k)`, where `l34 := ⌈l^(3/4)⌉`, `k34 := ⌈k^(3/4)⌉`, for `0<l≤k`. This is
a classical (non-asymptotic) Ramsey-number bound, needed as one ingredient of `Far_9_3`. As in
Isabelle, the statement does not involve a `Book`. The proof builds on the library's general
Ramsey-number bounds (`CGMS.Basic.RamseyNumber`, in particular `ramseyNumber_le_binomialBound`)
rather than Isabelle's separate Ramsey-theory AFP entry.
-/

section RN34

namespace CGMS

open SimpleGraph

/-- **`RN34_le_2powr_ok`**: `RN(k,l34) ≤ 2^(k34·log₂ k)`, where `l34
:= ⌈l^(3/4)⌉`, `k34 := ⌈k^(3/4)⌉`, for `0<l≤k`. Lean counterpart of
Isabelle's `RN34_le_2powr_ok` (`Far_From_Diagonal.thy` lines 596–600).
-/
theorem rn34_le_2powr_ok {k l : ℕ} (hl : 0 < l) (hlk : l ≤ k) (hkpos : 0 < k) :
    (ramseyNumber ![k, ⌈(l : ℝ) ^ ((3 : ℝ) / 4)⌉₊] : ℝ) ≤
      (2 : ℝ) ^ ((⌈(k : ℝ) ^ ((3 : ℝ) / 4)⌉₊ : ℝ) * Real.logb 2 k) := by
  set l34 := ⌈(l : ℝ) ^ ((3 : ℝ) / 4)⌉₊ with hl34def
  set k34 := ⌈(k : ℝ) ^ ((3 : ℝ) / 4)⌉₊ with hk34def
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hl34lek34 : l34 ≤ k34 :=
    Nat.ceil_le_ceil (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlk) (by norm_num))
  have hl34pos : 0 < l34 := Nat.ceil_pos.mpr (by positivity)
  -- `RN(k,l34) ≤ k^(l34-1)`, via the classical binomial bound and its symmetry
  have hle1 : ramseyNumber ![k, l34] ≤ k ^ (l34 - 1) := by
    have h1 := ramseyNumber_le_binomialBound k l34
    have h2 : ramseyBinomialBound k l34 = (k + l34 - 2).choose (l34 - 1) := by
      unfold ramseyBinomialBound Combinatorics.Ramsey.binomialBound
      rw [← Nat.choose_symm (by omega : l34 - 1 ≤ k + l34 - 2)]
      congr 1
      omega
    have h3 := Nat.choose_le_sub_pow (k + l34 - 2) (l34 - 1)
    rw [show k + l34 - 2 + 1 - (l34 - 1) = k by omega] at h3
    omega
  calc (ramseyNumber ![k, l34] : ℝ) ≤ (k : ℝ) ^ (l34 - 1) := by exact_mod_cast hle1
    _ ≤ (k : ℝ) ^ l34 := pow_le_pow_right₀ (by exact_mod_cast hkpos) (by omega)
    _ = (2 : ℝ) ^ ((l34 : ℝ) * Real.logb 2 k) := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hkR,
          Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((k34 : ℝ) * Real.logb 2 k) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hl34lek34) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hkpos)))

end CGMS

end RN34

/-!
### `Far_9_3`

Lean counterpart of Isabelle's `Far_9_3` (`Far_From_Diagonal.thy` lines 608–647, in locale
`Book'`): `card(Step_class{red_step}) ≥ 2k/3`. The proof assembles `choose_ge_two_pow_mul`, `X_7_1`,
`Y_6_2_halted`, `ZZ_8_5` and `RN34_le_2powr_ok` into a lower bound on the number of red steps.
-/

section Far93

namespace CGMS

open SimpleGraph

/-- **`okFun93g γ k`**: `⌈k^(3/4)⌉·log₂k - (okFun71 γ k + okFun94 k) +
1`. Lean counterpart of Isabelle's `ok_fun_93g` (`Far_From_Diagonal.
thy` lines 443–445). -/
@[expose] noncomputable def okFun93g (γ : ℝ) (k : ℕ) : ℝ :=
  (⌈(k : ℝ) ^ ((3 : ℝ) / 4)⌉₊ : ℝ) * Real.logb 2 k - (okFun71 γ k + okFun94 k) + 1

/-- **`okFun93h γ k`**: `(2/(1-γ))·k^(19/20)·(ln γ+2 ln k) +
okFun93g γ k·ln 2`. Lean counterpart of Isabelle's `ok_fun_93h`
(`Far_From_Diagonal.thy` lines 453–455). -/
@[expose] noncomputable def okFun93h (γ : ℝ) (k : ℕ) : ℝ :=
  (2 / (1 - γ)) * (k : ℝ) ^ ((19 : ℝ) / 20) * (Real.log γ + 2 * Real.log k) +
    okFun93g γ k * Real.log 2

/-- **`PhiIneq γ bigbeta`**: `(bigbeta/(1-γ))·ln(γ/bigbeta) ≤
γ/(e·(1-γ))`, i.e. `φ(bigbeta) ≤ φ(γ/e)` for `φ(u):=(u/(1-γ))·
ln(γ/u)` (the right side is `φ(γ/e)` in simplified closed form, since
`ln(γ/(γ/e))=ln e=1`). Lean counterpart of the calculus-derived local
fact `φ` inside Isabelle's `Far_9_3` proof. It is a hypothesis
here and is proved for all `0 < γ < 1`, `0 < β` as `CGMS.phiIneq_of_pos`
(`CGMS/Main/Numerics.lean`). -/
@[expose] def PhiIneq (γ bigbeta : ℝ) : Prop :=
  (bigbeta / (1 - γ)) * Real.log (γ / bigbeta) ≤ γ / (Real.exp 1 * (1 - γ))

/-- **`BigFar93Numeric γ k`**: the numeric threshold `Far_9_3` needs
at its very end, `2/3 ≤ (1-δ/γ)·c(γ)⁻¹ - okFun93h γ k/(γ·c(γ))/k`
where `δ:=min(1/200,γ/20)`, `c(γ):=1+1/(e(1-γ))`. Lean counterpart of
the combined conclusion of Isabelle's local facts `f47`/`f48`/`BIGH`
inside `Far_9_3`'s proof, the former two proved there via
`concave_on`/`f''_le0_imp_concave` (second-derivative-sign concavity)
plus numeric interval verification (Isabelle's `approximation`
tactic) at the domain endpoints. It is a hypothesis here and
is proved uniformly in `γ` as `CGMS.eventually_bigFar93Numeric` (`CGMS/Main/Numerics.lean`). -/
@[expose] def BigFar93Numeric (γ : ℝ) (k : ℕ) : Prop :=
  (2 : ℝ) / 3 ≤ (1 - min (1 / 200) (γ / 20) / γ) * (1 + 1 / (Real.exp 1 * (1 - γ)))⁻¹ -
    (okFun93h γ k / (γ * (1 + 1 / (Real.exp 1 * (1 - γ))))) / k

namespace Book

variable (B : Book)

open Classical in
/-- The bound `exp(-δk)(1-μ)^(t-k)(β/μ)^|S| ≤ 2^okFun93g` from `choose_ge_two_pow_mul`, `X_7_1`,
`Y_6_2_halted` and `RN34_le_2powr_ok`. -/
private theorem far_9_3_pow_bound (mono : MonoLogstir)
    (big53 : BigRed53 B.μ B.l)
    (hbig41 : BigBlue41 B.μ B.l)
    (hk16 : 16 ≤ B.k) (bigY65B : BigY65Bblue B.l)
    (bigX71 : BigX71 B.μ B.l)
    (bigY62_1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (bigY62_2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (hp0eps : 1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)
    (hγeq : B.μ = (B.l : ℝ) / ((B.k : ℝ) + B.l))
    {n : ℝ} (hnge : Real.exp (-(min (1 / 200) (B.μ / 20)) * B.k) *
      ((B.k + B.l).choose B.l : ℝ) ≤ n)
    (hX0ge : n / 2 ≤ (B.X0.card : ℝ)) :
    Real.exp (-(min (1 / 200) (B.μ / 20)) * B.k) *
      (1 - B.μ) ^ (((B.redSteps B.haltedPoint).card : ℝ) - B.k) *
      (B.bigbeta / B.μ) ^ (B.stepClass_dboostStep_finite.toFinset.card) ≤
      (2 : ℝ) ^ okFun93g B.μ B.k := by
  have hlpos : 0 < B.l := B.l_pos
  have hlR : (0 : ℝ) < B.l := by exact_mod_cast hlpos
  have hkpos : 0 < B.k := lt_of_lt_of_le hlpos B.l_le_k
  have hkR : (0 : ℝ) < B.k := by exact_mod_cast hkpos
  have hklR : (0 : ℝ) < (B.k : ℝ) + B.l := by linarith
  have hγpos : 0 < B.μ := by rw [hγeq]; positivity
  have h1minuspos : (0 : ℝ) < 1 - B.μ := by rw [hγeq, sub_pos, div_lt_one hklR]; linarith
  have hbb0 : 0 < B.bigbeta := B.bigbeta_gt0 big53
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  set δ : ℝ := min (1 / 200) (B.μ / 20) with hδdef
  set S := B.stepClass_dboostStep_finite.toFinset with hSdef
  have hf94 := choose_ge_two_pow_mul mono hlpos B.l_le_k
  rw [← hγeq] at hf94
  -- `card (xSeq halted_point) ≤ 2^(⌈k^(3/4)⌉ log₂ k)`, via `Y_6_2_halted` and `RN34_le_2powr_ok`
  have hy62 := B.y_6_2_halted big53 hbig41 bigY65B hk16 bigY62_1 bigY62_2
  have hterm : B.TerminationCondition (B.xSeq B.haltedPoint) (B.ySeq B.haltedPoint) :=
    (B.stepperKind_eq_halted_iff B.haltedPoint).mp
      ((B.mem_stepClass_singleton_iff .halted B.haltedPoint).mp B.haltedPoint_halted)
  have hcardX := hterm.resolve_right (not_le.2 (hp0eps.trans_le hy62))
  have hXle : ((B.xSeq B.haltedPoint).card : ℝ) ≤
      (2 : ℝ) ^ ((⌈(B.k : ℝ) ^ ((3 : ℝ) / 4)⌉₊ : ℝ) * Real.logb 2 B.k) :=
    le_trans (by exact_mod_cast hcardX) (rn34_le_2powr_ok hlpos B.l_le_k hkpos)
  -- `X_7_1` and `card X0 ≥ exp(-δk)·(k+l choose l)/2`
  have hX71 := B.card_xSeq_halted_ge bigX71
  rw [← hSdef, ← htdef] at hX71
  have hX0b : Real.exp (-δ * B.k) * ((B.k + B.l).choose B.l : ℝ) / 2 ≤ (B.X0.card : ℝ) := by
    have : Real.exp (-δ * B.k) * ((B.k + B.l).choose B.l : ℝ) ≤ n := hnge
    linarith
  have hA0 : (0 : ℝ) ≤ 2 ^ okFun71 B.μ B.k * B.μ ^ B.l * (1 - B.μ) ^ t *
      (B.bigbeta / B.μ) ^ S.card := by positivity
  have hmain := (mul_le_mul_of_nonneg_left hX0b hA0).trans (hX71.trans hXle)
  have hf := mul_le_mul_of_nonneg_left hf94
    (by positivity : (0 : ℝ) ≤ 2 ^ okFun71 B.μ B.k * B.μ ^ B.l * (1 - B.μ) ^ t *
      (B.bigbeta / B.μ) ^ S.card * Real.exp (-δ * B.k) / 2)
  have hcancel1 : B.μ ^ (-(B.l : ℝ)) * B.μ ^ B.l = 1 := by
    rw [← Real.rpow_natCast B.μ B.l, ← Real.rpow_add hγpos, neg_add_cancel, Real.rpow_zero]
  have hcancel2 : (1 - B.μ) ^ (-(B.k : ℝ)) * (1 - B.μ) ^ t = (1 - B.μ) ^ ((t : ℝ) - B.k) := by
    rw [← Real.rpow_natCast (1 - B.μ) t, ← Real.rpow_add h1minuspos]
    congr 1; ring
  have hpow2add : (2 : ℝ) ^ okFun71 B.μ B.k * (2 : ℝ) ^ okFun94 B.k =
      (2 : ℝ) ^ (okFun71 B.μ B.k + okFun94 B.k) := (Real.rpow_add (by norm_num) _ _).symm
  have key : 2 ^ (okFun71 B.μ B.k + okFun94 B.k) *
      (Real.exp (-δ * B.k) * (1 - B.μ) ^ ((t : ℝ) - B.k) * (B.bigbeta / B.μ) ^ S.card) / 2 ≤
      (2 : ℝ) ^ ((⌈(B.k : ℝ) ^ ((3 : ℝ) / 4)⌉₊ : ℝ) * Real.logb 2 B.k) :=
    calc _ = 2 ^ (okFun71 B.μ B.k + okFun94 B.k) *
          (Real.exp (-δ * B.k) * ((1 - B.μ) ^ (-(B.k : ℝ)) * (1 - B.μ) ^ t) *
            (B.bigbeta / B.μ) ^ S.card) / 2 * (B.μ ^ (-(B.l : ℝ)) * B.μ ^ B.l) := by
          rw [hcancel1, hcancel2, mul_one]
      _ = 2 ^ okFun71 B.μ B.k * B.μ ^ B.l * (1 - B.μ) ^ t * (B.bigbeta / B.μ) ^ S.card *
          Real.exp (-δ * B.k) / 2 * (2 ^ okFun94 B.k * B.μ ^ (-(B.l : ℝ)) *
            (1 - B.μ) ^ (-(B.k : ℝ))) := by rw [← hpow2add]; ring
      _ ≤ _ := hf
      _ = _ := by ring
      _ ≤ _ := hmain
  -- cancel `2^(okFun71 + okFun94)` and use the definition of `okFun93g`
  have h2g : (2 : ℝ) ^ ((⌈(B.k : ℝ) ^ ((3 : ℝ) / 4)⌉₊ : ℝ) * Real.logb 2 B.k) * 2 =
      (2 : ℝ) ^ (okFun71 B.μ B.k + okFun94 B.k) * (2 : ℝ) ^ okFun93g B.μ B.k := by
    rw [← Real.rpow_add (by norm_num), show okFun71 B.μ B.k + okFun94 B.k + okFun93g B.μ B.k =
      (⌈(B.k : ℝ) ^ ((3 : ℝ) / 4)⌉₊ : ℝ) * Real.logb 2 B.k + 1 by unfold okFun93g; ring,
      Real.rpow_add (by norm_num), Real.rpow_one]
  exact le_of_mul_le_mul_left (by linarith : (2 : ℝ) ^ (okFun71 B.μ B.k + okFun94 B.k) *
    (Real.exp (-δ * B.k) * (1 - B.μ) ^ ((t : ℝ) - B.k) * (B.bigbeta / B.μ) ^ S.card) ≤
    (2 : ℝ) ^ (okFun71 B.μ B.k + okFun94 B.k) * (2 : ℝ) ^ okFun93g B.μ B.k)
    (Real.rpow_pos_of_pos (by norm_num) _)

/-- Log-chain: from the power bound and the `ZZ_8_5` size bound on `S`, derive
`μ(k-t) ≤ (βt/(1-μ))·ln(μ/β) + δk + okFun93h`. -/
private theorem far_9_3_log_chain (μ β δ : ℝ) (k t s : ℕ) (hγpos : 0 < μ)
    (h1minuspos : (0 : ℝ) < 1 - μ) (hkR : (0 : ℝ) < k) (htk : t < k)
    (hbb0 : 0 < β) (hbble : β ≤ μ) (hbbge : 1 / (k : ℝ) ^ 2 ≤ β)
    (hξstep : (s : ℝ) ≤ β * t / (1 - μ) + (2 / (1 - μ)) * (k : ℝ) ^ ((19 : ℝ) / 20))
    (hle2powrg' : Real.exp (-δ * k) * (1 - μ) ^ ((t : ℝ) - k) * (β / μ) ^ s ≤
      (2 : ℝ) ^ okFun93g μ k) :
    μ * ((k : ℝ) - t) ≤ (β * t / (1 - μ)) * Real.log (μ / β) + δ * k + okFun93h μ k := by
  have hlognp : Real.log (β / μ) ≤ 0 :=
    Real.log_nonpos (by positivity) (by rw [div_le_one hγpos]; exact hbble)
  have hlnflip : Real.log (β / μ) = -Real.log (μ / β) := by
    rw [← Real.log_inv, inv_div]
  have hs := mul_le_mul_of_nonpos_right hξstep hlognp
  rw [hlnflip] at hs
  -- `(t-k)·ln(1-μ) ≥ μ(k-t)`, via `ln(1-μ) ≤ -μ`
  have hlog1mu : Real.log (1 - μ) ≤ -μ := by linarith [Real.log_le_sub_one_of_pos h1minuspos]
  have hktnn : (0 : ℝ) ≤ (k : ℝ) - t := by
    have : (t : ℝ) < k := by exact_mod_cast htk
    linarith
  have hP2 := mul_le_mul_of_nonneg_left hlog1mu hktnn
  have hlogeq : ((t : ℝ) - k) * Real.log (1 - μ) - δ * k + (s : ℝ) * Real.log (β / μ) =
      Real.log (Real.exp (-δ * k) * (1 - μ) ^ ((t : ℝ) - k) * (β / μ) ^ s) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_rpow h1minuspos, Real.log_pow]
    ring
  have hlogle : Real.log (Real.exp (-δ * k) * (1 - μ) ^ ((t : ℝ) - k) * (β / μ) ^ s) ≤
      okFun93g μ k * Real.log 2 := by
    have h1 := Real.log_le_log (by positivity) hle2powrg'
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
  -- `ln(μ/β) ≤ ln μ + 2 ln k`
  have hlogXbound : Real.log (μ / β) ≤ Real.log μ + 2 * Real.log k := by
    have h1 : 1 ≤ β * (k : ℝ) ^ 2 := (div_le_iff₀ (by positivity)).1 hbbge
    have h2 : Real.log (μ / β) ≤ Real.log (μ * (k : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) ((div_le_iff₀ hbb0).2
        (by nlinarith [mul_le_mul_of_nonneg_left h1 hγpos.le]))
    rwa [Real.log_mul hγpos.ne' (by positivity), Real.log_pow, Nat.cast_ofNat] at h2
  have hP3 := mul_le_mul_of_nonneg_left hlogXbound
    (by positivity : (0 : ℝ) ≤ (2 / (1 - μ)) * (k : ℝ) ^ ((19 : ℝ) / 20))
  rw [hlnflip] at hlogeq
  unfold okFun93h
  linarith

/-- Final arithmetic: from the log-chain, `PhiIneq` and `BigFar93Numeric`, deduce `2k/3 ≤ t`. -/
private theorem far_9_3_final (μ β δ : ℝ) (k t : ℕ) (hγpos : 0 < μ)
    (h1minuspos : (0 : ℝ) < 1 - μ) (hkR : (0 : ℝ) < k)
    (hδ : δ = min (1 / 200) (μ / 20))
    (hphimono : PhiIneq μ β) (hnum : BigFar93Numeric μ k)
    (hchain3 : μ * ((k : ℝ) - t) ≤
      (β * t / (1 - μ)) * Real.log (μ / β) + δ * k + okFun93h μ k) :
    (2 : ℝ) * k / 3 ≤ t := by
  have hnum0 : (2 : ℝ) / 3 ≤ (1 - δ / μ) * (1 + 1 / (Real.exp 1 * (1 - μ)))⁻¹ -
      (okFun93h μ k / (μ * (1 + 1 / (Real.exp 1 * (1 - μ))))) / k := by
    rw [hδ]; exact hnum
  have hphit := mul_le_mul_of_nonneg_right hphimono (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
  have hc0 : (0 : ℝ) < 1 + 1 / (Real.exp 1 * (1 - μ)) := by positivity
  -- `(μ-δ)k - okFun93h ≤ t·μ·c(μ)`, with `c(μ) := 1+1/(e(1-μ))`
  have hchain5 : (μ - δ) * k - okFun93h μ k ≤
      (t : ℝ) * μ * (1 + 1 / (Real.exp 1 * (1 - μ))) := by
    have e1 : (β * t / (1 - μ)) * Real.log (μ / β) = (β / (1 - μ)) * Real.log (μ / β) * t := by
      ring
    have e2 : (μ / (Real.exp 1 * (1 - μ))) * t = t * μ * (1 / (Real.exp 1 * (1 - μ))) := by
      field_simp
    linarith
  have hμc : (0 : ℝ) < μ * (1 + 1 / (Real.exp 1 * (1 - μ))) := mul_pos hγpos hc0
  have hscaled := mul_le_mul_of_nonneg_right hnum0 hkR.le
  have e : ((1 - δ / μ) * (1 + 1 / (Real.exp 1 * (1 - μ)))⁻¹ -
      (okFun93h μ k / (μ * (1 + 1 / (Real.exp 1 * (1 - μ))))) / k) * k =
      ((μ - δ) * k - okFun93h μ k) / (μ * (1 + 1 / (Real.exp 1 * (1 - μ)))) := by
    field_simp
  rw [e, le_div_iff₀ hμc] at hscaled
  exact le_of_mul_le_mul_right (by linarith) hμc

open Classical in
/-- **`Far_9_3`**: `card(Step_class{red_step}) ≥ 2k/3`. Lean
counterpart of Isabelle's `Far_9_3` (`Far_From_Diagonal.thy` lines
608–647). -/
theorem card_redSteps_ge_far (mono : MonoLogstir)
    (bigX75 : BigX75 B.μ B.l) (big53 : BigRed53 B.μ B.l) (ineq85 : Inequality85 B.k)
    (hbig41 : BigBlue41 B.μ B.l) (bigzz81 : BigZZ81 B.μ B.l) (hub : BigHeightUpperBound B.k)
    (hk16 : 16 ≤ B.k) (big39 : Big39 B.k) (bigY65B : BigY65Bblue B.l)
    (big42a : Big42a B.k) (big42b : Big42b B.k)
    (bigX71 : BigX71 B.μ B.l)
    (bigY62_1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (bigY62_2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (hphimono : PhiIneq B.μ B.bigbeta) (hnum : BigFar93Numeric B.μ B.k)
    (hp0eps : 1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)
    (hγeq : B.μ = (B.l : ℝ) / ((B.k : ℝ) + B.l))
    {n : ℝ} (hnge : Real.exp (-(min (1 / 200) (B.μ / 20)) * B.k) *
      ((B.k + B.l).choose B.l : ℝ) ≤ n)
    (hX0ge : n / 2 ≤ (B.X0.card : ℝ)) :
    (2 : ℝ) * B.k / 3 ≤ (B.redSteps B.haltedPoint).card := by
  have hlpos : 0 < B.l := B.l_pos
  have hkR : (0 : ℝ) < B.k := by exact_mod_cast lt_of_lt_of_le hlpos B.l_le_k
  have hklR : (0 : ℝ) < (B.k : ℝ) + B.l := by positivity
  have hγpos : 0 < B.μ := by rw [hγeq]; positivity
  have h1minuspos : (0 : ℝ) < 1 - B.μ := by rw [hγeq, sub_pos, div_lt_one hklR]; linarith
  have hbb0 : 0 < B.bigbeta := B.bigbeta_gt0 big53
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  have htk : t < B.k := by
    have h := B.red_step_limit
    rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
    omega
  set δ : ℝ := min (1 / 200) (B.μ / 20) with hδdef
  set S := B.stepClass_dboostStep_finite.toFinset with hSdef
  have hle2powrg' := far_9_3_pow_bound B mono big53 hbig41 hk16 bigY65B bigX71 bigY62_1 bigY62_2
    hp0eps hγeq hnge hX0ge
  rw [← htdef, ← hSdef] at hle2powrg'
  -- `ZZ_8_5`, giving `card S ≤ bigbeta·t/(1-μ) + (2/(1-μ))·k^(19/20)`
  have hbble : B.bigbeta ≤ B.μ := B.bigbeta_le big53
  have hzz85 := B.card_dboostSteps_le bigX75 big53 ineq85 hbig41 bigzz81 hub hk16 big39 bigY65B
      big42a big42b
  rw [← hSdef, ← htdef] at hzz85
  have hξstep : (S.card : ℝ) ≤
      B.bigbeta * t / (1 - B.μ) + (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
    have h2 : B.bigbeta / (1 - B.bigbeta) * t ≤ B.bigbeta / (1 - B.μ) * t :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hbb0.le h1minuspos
        (by linarith)) (Nat.cast_nonneg t)
    have heqdiv : B.bigbeta / (1 - B.μ) * t = B.bigbeta * t / (1 - B.μ) := by ring
    linarith
  exact far_9_3_final B.μ B.bigbeta δ B.k t hγpos h1minuspos hkR hδdef hphimono hnum
    (far_9_3_log_chain B.μ B.bigbeta δ B.k t S.card hγpos h1minuspos hkR htk hbb0 hbble
      (B.bigbeta_ge_square big53) hξstep hle2powrg')

end Book

end CGMS

end Far93

/-!
### `choose_sub_le_exp_mul_pow_mul_choose`'s telescoping-product identity

Lean counterpart of the opening `have` block inside Isabelle's `D2` (`Far_From_Diagonal.thy`
lines 362–409): `(k+l-t choose l) / (k+l choose l) = ∏i<t, (k-i)/(k+l-i)`, proved by induction on
`t` via the "absorption" recurrence `Nat.choose_mul_succ_eq` (Mathlib's counterpart of Isabelle's
`binomial_absorb_comp`). As in Isabelle, the statement does not involve a `Book`.
-/

section D2Telescope

namespace CGMS


end CGMS

end D2Telescope

/-!
### `choose_sub_le_exp_mul_pow_mul_choose`

Lean counterpart of Isabelle's `D2` (`Far_From_Diagonal.thy` lines 362–409):
`(k+l-t choose l) ≤ exp(-γ(t-1)²/(2k))·(k/(k+l))^t·(k+l choose l)`, where `γ := l/(k+l)`, for
`0<t≤k`. As in Isabelle, the statement does not involve a `Book`.
-/

section choose_sub_le_exp_mul_pow_mul_choose

namespace CGMS

/-- **`D2`**: `(k+l-t choose l) ≤ exp(-γ(t-1)²/(2k))·(k/(k+l))^t·
(k+l choose l)`, where `γ := l/(k+l)`, for `0<t≤k`. Lean counterpart
of Isabelle's `D2` (`Far_From_Diagonal.thy` lines 362–409). -/
theorem choose_sub_le_exp_mul_pow_mul_choose {k l t : ℕ} (hl : 0 < l) (ht : 0 < t) (htk : t ≤ k) :
    ((k + l - t).choose l : ℝ) ≤
      Real.exp (-(((l : ℝ) / ((k : ℝ) + l)) * ((t : ℝ) - 1) ^ 2) / (2 * k)) *
        ((k : ℝ) / ((k : ℝ) + l)) ^ t * ((k + l).choose l : ℝ) := by
  have hkpos : 0 < k := lt_of_lt_of_le ht htk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hklR : (0 : ℝ) < (k : ℝ) + l := by linarith
  have htkR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
  set γ : ℝ := (l : ℝ) / ((k : ℝ) + l) with hγdef
  have hγpos : 0 < γ := div_pos hlR hklR
  have hklR' : (0 : ℝ) < ((k + l).choose l : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : l ≤ k + l)
  -- for `i < t`: `(k-i)/(k+l-i) = (k/(k+l))·(1 - i·l/(k·(k+l-i)))`
  have hlt : ∀ i ∈ Finset.range t, (i : ℝ) < k := fun i hi =>
    lt_of_lt_of_le (by exact_mod_cast Finset.mem_range.1 hi) htkR
  have hidentity : ∀ i ∈ Finset.range t, ((k : ℝ) - i) / ((k : ℝ) + l - i) =
      ((k : ℝ) / ((k : ℝ) + l)) * (1 - (i : ℝ) * l / ((k : ℝ) * ((k : ℝ) + l - i))) := by
    intro i hi
    have := hlt i hi
    have : (0 : ℝ) < (k : ℝ) + l - i := by linarith
    field_simp
    ring
  have hstep1 : ((k + l - t).choose l : ℝ) / ((k + l).choose l : ℝ) =
      ((k : ℝ) / ((k : ℝ) + l)) ^ t *
        ∏ i ∈ Finset.range t, (1 - (i : ℝ) * l / ((k : ℝ) * ((k : ℝ) + l - i))) := by
    rw [choose_ratio_telescope k l hl t htk, Finset.prod_congr rfl hidentity,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  -- termwise: `0 ≤ 1 - i·l/(k·(k+l-i)) ≤ exp(-(i·γ/k))`
  have hterm_nn :
      ∀ i ∈ Finset.range t, (0 : ℝ) ≤ 1 - (i : ℝ) * l / ((k : ℝ) * ((k : ℝ) + l - i)) := by
    intro i hi
    have := hlt i hi
    have : (0 : ℝ) < (k : ℝ) + l - i := by linarith
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hterm_le : ∀ i ∈ Finset.range t,
      1 - (i : ℝ) * l / ((k : ℝ) * ((k : ℝ) + l - i)) ≤ Real.exp (-((i : ℝ) * γ / k)) := by
    intro i hi
    have := hlt i hi
    have hklipos : (0 : ℝ) < (k : ℝ) + l - i := by linarith
    have hinn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hγeq : γ * ((k : ℝ) + l) = l := by rw [hγdef]; field_simp
    have hxy : (i : ℝ) * γ / k ≤ (i : ℝ) * l / ((k : ℝ) * ((k : ℝ) + l - i)) := by
      rw [div_le_div_iff₀ hkR (mul_pos hkR hklipos)]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : (k : ℝ) + l - i ≤ (k : ℝ) + l)
        (by positivity : (0 : ℝ) ≤ (i : ℝ) * γ * k),
        (by rw [hγeq] : (i : ℝ) * k * (γ * ((k : ℝ) + l)) = (i : ℝ) * k * l)]
    linarith [Real.add_one_le_exp (-((i : ℝ) * l / ((k : ℝ) * ((k : ℝ) + l - i)))),
      Real.exp_le_exp.2 (neg_le_neg hxy)]
  -- Gauss sum: `γ(t-1)²/(2k) ≤ ∑ i<t, i·γ/k`
  have hsum : (∑ i ∈ Finset.range t, (i : ℝ)) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
    have h := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two t)
    push_cast [Nat.cast_sub (show 1 ≤ t by omega)] at h
    linarith
  have hsumeq :
      (∑ i ∈ Finset.range t, (i : ℝ) * γ / k) = γ * (t : ℝ) * ((t : ℝ) - 1) / (2 * k) := by
    rw [show (∑ i ∈ Finset.range t, (i : ℝ) * γ / k) = γ / k * (∑ i ∈ Finset.range t, (i : ℝ)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hsum]
    ring
  have hgauss : γ * ((t : ℝ) - 1) ^ 2 / (2 * k) ≤ ∑ i ∈ Finset.range t, (i : ℝ) * γ / k := by
    rw [hsumeq]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h := mul_le_mul_of_nonneg_left
      (by nlinarith : ((t : ℝ) - 1) ^ 2 ≤ (t : ℝ) * ((t : ℝ) - 1)) hγpos.le
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hstep4 : ∏ i ∈ Finset.range t, (1 - (i : ℝ) * l / ((k : ℝ) * ((k : ℝ) + l - i))) ≤
      Real.exp (-(γ * ((t : ℝ) - 1) ^ 2) / (2 * k)) := by
    refine (Finset.prod_le_prod₀ hterm_nn hterm_le).trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_neg_distrib, neg_div]
    linarith
  have hfinal : ((k + l - t).choose l : ℝ) / ((k + l).choose l : ℝ) ≤
      ((k : ℝ) / ((k : ℝ) + l)) ^ t * Real.exp (-(γ * ((t : ℝ) - 1) ^ 2) / (2 * k)) := by
    rw [hstep1]
    exact mul_le_mul_of_nonneg_left hstep4 (by positivity)
  rw [div_le_iff₀ hklR'] at hfinal
  calc ((k + l - t).choose l : ℝ) ≤
      ((k : ℝ) / ((k : ℝ) + l)) ^ t * Real.exp (-(γ * ((t : ℝ) - 1) ^ 2) / (2 * k)) *
        ((k + l).choose l : ℝ) := hfinal
    _ = _ := by ring

end CGMS

end choose_sub_le_exp_mul_pow_mul_choose
