/-
Copyright (c) 2026 Brian Sanders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Sanders
-/
module

public import LeanPool.CGMS.FarFromDiagonal.RedStepCount
import LeanPool.CGMS.BoundingY.Lemma
import Mathlib.Tactic.Positivity.Finset

/-!
# Lemma 9.2: far from the diagonal

Paulson's Isabelle version of Lemma 9.2 is `Far_9_2`. With the stated size conditions, a colouring
with at least `exp(-γ k / 20) · C(k+l, l)` vertices and red density at least `1-γ-η` has a red
`k`-clique or a blue `l`-clique, where `γ := l/(k+l) ≤ 1/10` and `0 ≤ η ≤ γ/15`.
The proof builds a `Book` inside the colouring (`toBook`) and then derives a
contradiction by combining the bound on the number of red steps (`card_redSteps_ge_far`), the lower
bound on
`card (ySeq halted_point)` (`card_ySeq_halted_ge_far`, which uses the binomial estimate
`exp_mul_choose_le_choose`) and the Ramsey
bound `off_diagonal_conclusion`; this assembly is `far_9_2_aux`, and `false_of_graphDensity_ge_far`
is the final
statement in terms of a `NoCliques` bundle.

This file translates part of the Isabelle theory `Far_From_Diagonal.thy` (lines 411–1156) from
L. C. Paulson's AFP entry *An Exponential Improvement for Diagonal Ramsey*.

## Main declarations

* `CGMS.exp_mul_choose_le_choose`: the binomial estimate `exp(-1)·(1-γ)^(-t)·exp(γt²/(2k))·(k-t+l
  choose l)
  ≤ (k+l choose l)`.
* `CGMS.Book.card_ySeq_halted_ge_far`: Lemma 9.5, a lower bound on `card (ySeq halted_point)`.
* `CGMS.Book.off_diagonal_conclusion`: a large `ySeq halted_point` contradicts the clique bounds.
* `CGMS.Book.far_9_2_aux`: the assembly of Lemmas 9.3 and 9.5 into a contradiction.
* `CGMS.NoCliques.toBook`: builds a `Book` from a `NoCliques` bundle of high enough Red density.
* `CGMS.NoCliques.false_of_graphDensity_ge_far`: Lemma 9.2.
* `CGMS.Book.NumericLogBound`: the numeric inequality taken as a hypothesis in `far_9_2_aux`.

## References

* [M. Campos, S. Griffiths, R. Morris and J. Sahasrabudhe, *An exponential improvement for
  diagonal Ramsey*](https://doi.org/10.4007/annals.2026.203.3.4)
* [L. C. Paulson, *An Exponential Improvement for Diagonal Ramsey*, Archive of Formal Proofs,
  2024](https://isa-afp.org/entries/Diagonal_Ramsey.html)
-/

public section

/-!
### `exp_mul_choose_le_choose`

Lean counterpart of Isabelle's `Far_9_6` (`Far_From_Diagonal.thy` lines 411–442, a corollary of
`choose_sub_le_exp_mul_pow_mul_choose`): `exp(-1)·(1-γ)^(-t)·exp(γt²/(2k))·(k-t+l choose l) ≤ (k+l
choose l)`, where
`γ := l/(k+l)`, for `0<t≤k`. As in Isabelle, the statement does not involve a `Book`.
-/

section Far96

namespace CGMS

/-- **`Far_9_6`**: `exp(-1)·(1-γ)^(-t)·exp(γt²/(2k))·(k-t+l choose l)
≤ (k+l choose l)`, where `γ := l/(k+l)`. Lean counterpart of
Isabelle's `Far_9_6` (`Far_From_Diagonal.thy` lines 411–442). -/
private theorem exp_mul_choose_le_choose {k l t : ℕ} (hl : 0 < l) (ht : 0 < t) (htk : t ≤ k) :
    Real.exp (-1) * (1 - (l : ℝ) / ((k : ℝ) + l)) ^ (-(t : ℝ)) *
        Real.exp ((l : ℝ) / ((k : ℝ) + l) * (t : ℝ) ^ 2 / (2 * k)) *
        ((k - t + l).choose l : ℝ) ≤
      ((k + l).choose l : ℝ) := by
  have hkpos : 0 < k := lt_of_lt_of_le ht htk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hklR : (0 : ℝ) < (k : ℝ) + l := by linarith
  have htkR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  set γ : ℝ := (l : ℝ) / ((k : ℝ) + l) with hγdef
  have hγlt1 : γ < 1 := by rw [hγdef, div_lt_one hklR]; linarith
  have h1γ : 1 - γ = (k : ℝ) / ((k : ℝ) + l) := by rw [hγdef]; field_simp; ring
  have h1γpos : 0 < 1 - γ := by rw [h1γ]; positivity
  -- `exp(-1)·exp(γt²/(2k)) ≤ exp(γ(t-1)²/(2k))`
  have hstar : Real.exp (-1) * Real.exp (γ * (t : ℝ) ^ 2 / (2 * k)) ≤
      Real.exp (γ * ((t : ℝ) - 1) ^ 2 / (2 * k)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← sub_nonneg, show γ * ((t : ℝ) - 1) ^ 2 / (2 * k) - (-1 + γ * (t : ℝ) ^ 2 / (2 * k)) =
      (2 * (k : ℝ) - γ * (2 * (t : ℝ) - 1)) / (2 * k) by field_simp; ring]
    refine div_nonneg ?_ (by positivity)
    nlinarith [mul_lt_mul_of_pos_right hγlt1 (by linarith : (0 : ℝ) < 2 * (t : ℝ) - 1)]
  -- `(k/(k+l))^(-t)·exp(γ(t-1)²/(2k))·(k+l-t choose l) ≤ (k+l choose l)`, from
  -- `choose_sub_le_exp_mul_pow_mul_choose`
  have hD2 := choose_sub_le_exp_mul_pow_mul_choose hl ht htk
  rw [← hγdef] at hD2
  have hq : ((k : ℝ) / ((k : ℝ) + l)) ^ (-(t : ℝ)) * ((k : ℝ) / ((k : ℝ) + l)) ^ t = 1 := by
    rw [← Real.rpow_natCast ((k : ℝ) / ((k : ℝ) + l)) t, ← Real.rpow_add (by positivity),
      neg_add_cancel, Real.rpow_zero]
  have he : Real.exp (γ * ((t : ℝ) - 1) ^ 2 / (2 * k)) *
      Real.exp (-(γ * ((t : ℝ) - 1) ^ 2) / (2 * k)) = 1 := by
    rw [neg_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfact : (1 - γ) ^ (-(t : ℝ)) * Real.exp (γ * ((t : ℝ) - 1) ^ 2 / (2 * k)) *
      ((k - t + l).choose l : ℝ) ≤ ((k + l).choose l : ℝ) := by
    rw [h1γ, show k - t + l = k + l - t by omega]
    calc ((k : ℝ) / ((k : ℝ) + l)) ^ (-(t : ℝ)) * Real.exp (γ * ((t : ℝ) - 1) ^ 2 / (2 * k)) *
          ((k + l - t).choose l : ℝ)
        ≤ ((k : ℝ) / ((k : ℝ) + l)) ^ (-(t : ℝ)) * Real.exp (γ * ((t : ℝ) - 1) ^ 2 / (2 * k)) *
          (Real.exp (-(γ * ((t : ℝ) - 1) ^ 2) / (2 * k)) * ((k : ℝ) / ((k : ℝ) + l)) ^ t *
            ((k + l).choose l : ℝ)) := by gcongr
      _ = (((k : ℝ) / ((k : ℝ) + l)) ^ (-(t : ℝ)) * ((k : ℝ) / ((k : ℝ) + l)) ^ t) *
          (Real.exp (γ * ((t : ℝ) - 1) ^ 2 / (2 * k)) *
            Real.exp (-(γ * ((t : ℝ) - 1) ^ 2) / (2 * k))) * ((k + l).choose l : ℝ) := by ring
      _ = _ := by rw [hq, he]; ring
  calc Real.exp (-1) * (1 - γ) ^ (-(t : ℝ)) * Real.exp (γ * (t : ℝ) ^ 2 / (2 * k)) *
        ((k - t + l).choose l : ℝ)
      = (Real.exp (-1) * Real.exp (γ * (t : ℝ) ^ 2 / (2 * k))) *
        ((1 - γ) ^ (-(t : ℝ)) * ((k - t + l).choose l : ℝ)) := by ring
    _ ≤ Real.exp (γ * ((t : ℝ) - 1) ^ 2 / (2 * k)) *
        ((1 - γ) ^ (-(t : ℝ)) * ((k - t + l).choose l : ℝ)) := by gcongr
    _ = (1 - γ) ^ (-(t : ℝ)) * Real.exp (γ * ((t : ℝ) - 1) ^ 2 / (2 * k)) *
        ((k - t + l).choose l : ℝ) := by ring
    _ ≤ ((k + l).choose l : ℝ) := hfact

end CGMS

end Far96

/-!
### `ok_fun_95a`, `ok_fun_95b`

Lean counterpart of Isabelle's `ok_fun_95a`/`ok_fun_95b` (`Far_From_Diagonal.thy` lines 716–718,
in the `P0_min`-locale context, matched here by taking `p0Min` as an explicit real parameter, as
for `okFun61`): the correction exponents for the bound of `Far_9_5`. Isabelle's facts
`ok_fun_95a`/`ok_fun_95b ∈ o(real)` (`Far_From_Diagonal.thy` lines 720–729) are not stated
separately; the bounds the proof needs are `CGMS.eventually_ok95` (`CGMS/Main/Numerics.lean`).
-/

section OkFun95

namespace CGMS

/-- **`ok_fun_95a`**: `ok_fun_61 p0Min k - (2 + 4·k^(19/20))`. Lean
counterpart of Isabelle's `ok_fun_95a` (`Far_From_Diagonal.thy` line
716). -/
@[expose] noncomputable def okFun95a (p0Min : ℝ) (k : ℕ) : ℝ :=
  okFun61 p0Min k - (2 + 4 * (k : ℝ) ^ ((19 : ℝ) / 20))

/-- **`ok_fun_95b`**: `ln 2 · ok_fun_95a p0Min k - 1`. Lean counterpart
of Isabelle's `ok_fun_95b` (`Far_From_Diagonal.thy` line 718). -/
@[expose] noncomputable def okFun95b (p0Min : ℝ) (k : ℕ) : ℝ :=
  Real.log 2 * okFun95a p0Min k - 1

/-- **`F`** (unnamed in Isabelle, the local fact inside `Far_9_5`'s
proof): `exp (ok_fun_95b p0Min k) = 2 ^ ok_fun_95a p0Min k · exp (-1)`.
Lean counterpart of `Far_From_Diagonal.thy` lines 815–816. -/
private theorem okFun95b_exp (p0Min : ℝ) (k : ℕ) :
    Real.exp (okFun95b p0Min k) = (2 : ℝ) ^ okFun95a p0Min k * Real.exp (-1) := by
  unfold okFun95b
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  rfl

end CGMS

end OkFun95

/-!
### `Far_9_5`

Lean counterpart of Isabelle's `Far_9_5` (`Far_From_Diagonal.thy` lines 744–839, in locale
`Book'`): a lower bound on `card(ySeq halted_point)` combining `ZZ_8_5`, `Y_6_1` and
`exp_mul_choose_le_choose`.
Unlike `Far_9_3`, this lemma is entirely elementary (`rpow`/`exp`/`pow` algebra only, with no
calculus hypotheses).
-/

section Far95

namespace CGMS

namespace Book

variable (B : Book)

/-- `t = 0` / `t > 0` case split for the `exp_mul_choose_le_choose` bound, with `γ = l/(k+l)`. -/
private theorem far_9_5_f96_bound {k l t : ℕ} (hl : 0 < l) (htk : t ≤ k) (μ : ℝ)
    (hγeq : μ = (l : ℝ) / ((k : ℝ) + l)) :
    Real.exp (-1) * (1 - μ) ^ (-(t : ℝ)) * Real.exp (μ * (t : ℝ) ^ 2 / (2 * k)) *
      ((k - t + l).choose l : ℝ) ≤ ((k + l).choose l : ℝ) := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, Nat.sub_zero]
    norm_num
    have hle1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    nlinarith [hle1, (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((k + l).choose l : ℝ))]
  · have hf96 := exp_mul_choose_le_choose hl htpos htk
    rwa [← hγeq] at hf96

/-- Constant absorption: from the `Y_6_1` bound to the `2^ok95a * a^e * n` form. -/
private theorem far_9_5_star_chain (a p0 n Y Y0 c61 c95a K e : ℝ) (m : ℕ)
    (ha : 0 < a) (ha1 : a ≤ 1) (hahalf : (1 : ℝ) / 2 ≤ a) (hap : a ≤ p0)
    (hY0nn : 0 ≤ Y0) (hnnn : 0 ≤ n) (h4nV : n ≤ 4 * Y0)
    (hexpineq : (m : ℝ) - 4 * K ≤ e) (hK : 0 ≤ K)
    (hc : c61 = c95a + (2 + 4 * K))
    (h61 : (2 : ℝ) ^ c61 * p0 ^ m * Y0 ≤ Y) :
    (2 : ℝ) ^ c95a * a ^ e * n ≤ Y := by
  have h1 : a ^ e ≤ a ^ ((m : ℝ) - 4 * K) := Real.rpow_le_rpow_of_exponent_ge ha ha1 hexpineq
  -- `a^(m-4K) ≤ p0^m · 2^(4K)`, since `1/a ≤ 2` and `a ≤ p0`
  have h2 : a ^ ((m : ℝ) - 4 * K) ≤ p0 ^ m * (2 : ℝ) ^ (4 * K) := by
    have hinv : a⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ ha (by norm_num)]; linarith
    rw [Real.rpow_sub ha, div_eq_mul_inv, ← Real.inv_rpow ha.le]
    calc a ^ (m : ℝ) * (a⁻¹) ^ (4 * K) ≤ p0 ^ (m : ℝ) * (2 : ℝ) ^ (4 * K) :=
          mul_le_mul (Real.rpow_le_rpow ha.le hap (by positivity))
            (Real.rpow_le_rpow (by positivity) hinv (by positivity)) (by positivity)
            (Real.rpow_nonneg (ha.le.trans hap) _)
      _ = _ := by rw [Real.rpow_natCast]
  calc (2 : ℝ) ^ c95a * a ^ e * n = (2 : ℝ) ^ c95a * (a ^ e * n) := by ring
    _ ≤ (2 : ℝ) ^ c95a * (a ^ ((m : ℝ) - 4 * K) * (4 * Y0)) := by gcongr
    _ ≤ (2 : ℝ) ^ c95a * ((p0 ^ m * (2 : ℝ) ^ (4 * K)) * (4 * Y0)) := by gcongr
    _ = (2 : ℝ) ^ c61 * p0 ^ m * Y0 := by
        rw [hc, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_two]
        ring
    _ ≤ Y := h61

/-- Final regrouping: from the `2^ok95a * a^e * n` bound to the `Far_9_5` statement. -/
private theorem far_9_5_final (μ δ η n Y o ob : ℝ) (k l t : ℕ)
    (hp0eta_pos : (0 : ℝ) < 1 - μ - η) (h1minuspos : (0 : ℝ) < 1 - μ)
    (hF : Real.exp ob = (2 : ℝ) ^ o * Real.exp (-1))
    (hf96bound : Real.exp (-1) * (1 - μ) ^ (-(t : ℝ)) * Real.exp (μ * (t : ℝ) ^ 2 / (2 * k)) *
      ((k - t + l).choose l : ℝ) ≤ ((k + l).choose l : ℝ))
    (hnV : Real.exp (-δ * k) * ((k + l).choose l : ℝ) ≤ n)
    (hstar : (2 : ℝ) ^ o * (1 - μ - η) ^ ((t : ℝ) + μ * t / (1 - μ)) * n ≤ Y) :
    Real.exp (-δ * k + ob) * (1 - μ - η) ^ (μ * t / (1 - μ)) *
        ((1 - μ - η) / (1 - μ)) ^ t * Real.exp (μ * (t : ℝ) ^ 2 / (2 * k)) *
        ((k - t + l).choose l : ℝ) ≤ Y := by
  have hstep1 : ((1 - μ - η) / (1 - μ)) ^ t = (1 - μ - η) ^ (t : ℝ) * (1 - μ) ^ (-(t : ℝ)) := by
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast (1 - μ - η) t,
      ← Real.rpow_natCast (1 - μ) t, ← Real.rpow_neg h1minuspos.le]
  have hc0 : (0 : ℝ) ≤ (2 : ℝ) ^ o * (1 - μ - η) ^ ((t : ℝ) + μ * t / (1 - μ)) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hp0eta_pos.le _)
  calc _ = (2 : ℝ) ^ o * (1 - μ - η) ^ ((t : ℝ) + μ * t / (1 - μ)) * Real.exp (-δ * k) *
        (Real.exp (-1) * (1 - μ) ^ (-(t : ℝ)) * Real.exp (μ * (t : ℝ) ^ 2 / (2 * k)) *
          ((k - t + l).choose l : ℝ)) := by
        rw [Real.exp_add, hF, hstep1, Real.rpow_add hp0eta_pos]
        ring
    _ ≤ (2 : ℝ) ^ o * (1 - μ - η) ^ ((t : ℝ) + μ * t / (1 - μ)) * Real.exp (-δ * k) *
        ((k + l).choose l : ℝ) := by gcongr
    _ = (2 : ℝ) ^ o * (1 - μ - η) ^ ((t : ℝ) + μ * t / (1 - μ)) *
        (Real.exp (-δ * k) * ((k + l).choose l : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ o * (1 - μ - η) ^ ((t : ℝ) + μ * t / (1 - μ)) * n := by gcongr
    _ ≤ Y := hstar

open Classical in
/-- **`Far_9_5`**: a lower bound on `card(ySeq halted_point)`. Lean
counterpart of Isabelle's `Far_9_5` (`Far_From_Diagonal.thy` lines
744–839). -/
theorem card_ySeq_halted_ge_far (δ η : ℝ)
    (bigX75 : BigX75 B.μ B.l) (big53 : BigRed53 B.μ B.l) (ineq85 : Inequality85 B.k)
    (hbig41 : BigBlue41 B.μ B.l) (bigzz81 : BigZZ81 B.μ B.l) (hub : BigHeightUpperBound B.k)
    (hk16 : 16 ≤ B.k) (big39 : Big39 B.k) (bigY65B : BigY65Bblue B.l)
    (big42a : Big42a B.k) (big42b : Big42b B.k)
    (big1 : (1 + eps B.k) ^ 2 * eps B.k ^ ((1 : ℝ) / 2) ≤ 1)
    (big2 : (1 + eps B.k) ^ (2 * eps B.k ^ ((-1 : ℝ) / 2)) ≤ 2)
    (big13 : eps B.k ^ ((1 : ℝ) / 2) ≤ 1 / 3)
    (hp0Min : 2 * eps B.k ^ ((1 : ℝ) / 2) < B.basis.p0Min)
    (hγeq : B.μ = (B.l : ℝ) / ((B.k : ℝ) + B.l))
    {n : ℝ} (hnV : Real.exp (-δ * B.k) * ((B.k + B.l).choose B.l : ℝ) ≤ n)
    (hY0 : n ≤ 2 * (B.Y0.card : ℝ) + 1)
    (hp0half : (1 : ℝ) / 2 ≤ 1 - B.μ - η) (hp0le : 1 - B.μ - η ≤ B.p0) (hηnn : 0 ≤ η) :
    Real.exp (-δ * B.k + okFun95b B.basis.p0Min B.k) *
        (1 - B.μ - η) ^ (B.μ * (B.redSteps B.haltedPoint).card / (1 - B.μ)) *
        ((1 - B.μ - η) / (1 - B.μ)) ^ (B.redSteps B.haltedPoint).card *
        Real.exp (B.μ * ((B.redSteps B.haltedPoint).card : ℝ) ^ 2 / (2 * B.k)) *
        ((B.k - (B.redSteps B.haltedPoint).card + B.l).choose B.l : ℝ) ≤
      (B.ySeq B.haltedPoint).card := by
  have hlpos : 0 < B.l := B.l_pos
  have hlR : (0 : ℝ) < B.l := by exact_mod_cast hlpos
  have hkR : (0 : ℝ) < B.k := by exact_mod_cast lt_of_lt_of_le hlpos B.l_le_k
  have hklR : (0 : ℝ) < (B.k : ℝ) + B.l := by linarith
  have hγpos : 0 < B.μ := by rw [hγeq]; positivity
  have h1minuspos : (0 : ℝ) < 1 - B.μ := by rw [hγeq, sub_pos, div_lt_one hklR]; linarith
  have hp0eta_pos : (0 : ℝ) < 1 - B.μ - η := by linarith
  have hp0eta_le1 : 1 - B.μ - η ≤ 1 := by linarith
  have hbble : B.bigbeta ≤ B.μ := B.bigbeta_le big53
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  have htk : t < B.k := by
    have h := B.red_step_limit
    rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
    omega
  set S := B.stepClass_dboostStep_finite.toFinset with hSdef
  -- `85`/`D85`: `card S ≤ γ·t/(1-γ) + (2/(1-γ))·k^(19/20)`
  have hzz85 := B.card_dboostSteps_le bigX75 big53 ineq85 hbig41 bigzz81 hub hk16 big39 bigY65B
      big42a big42b
  rw [← hSdef, ← htdef] at hzz85
  have hD85 : (S.card : ℝ) ≤
      B.μ * t / (1 - B.μ) + (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
    have hbbratio : B.bigbeta / (1 - B.bigbeta) ≤ B.μ / (1 - B.μ) := by
      rw [div_le_div_iff₀ (by linarith [B.bigbeta_less1 big53]) h1minuspos]
      nlinarith [hbble]
    have h2 : B.bigbeta / (1 - B.bigbeta) * t ≤ B.μ / (1 - B.μ) * t :=
      mul_le_mul_of_nonneg_right hbbratio (Nat.cast_nonneg t)
    have heqdiv : B.μ / (1 - B.μ) * t = B.μ * t / (1 - B.μ) := by ring
    linarith
  -- `st`: `card (redDboostSteps halted_point) = t + card S`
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
  -- `61`: `2^ok61 · p0^(t+card S) · card Y0 ≤ card (ySeq halted_point)`
  have hy61 := B.card_ySeq_halted_div_ge big53 hbig41 bigY65B hk16 big1 big2 big13 hp0Min
  have h61 : 2 ^ okFun61 B.basis.p0Min B.k * B.p0 ^ (B.redDboostSteps B.haltedPoint).card *
      (B.Y0.card : ℝ) ≤ (B.ySeq B.haltedPoint).card :=
    (le_div_iff₀ (by exact_mod_cast B.card_Y0_pos : (0 : ℝ) < B.Y0.card)).1 hy61
  rw [hSTeq] at h61
  -- `γ ≤ 1/2`, hence `2/(1-γ) ≤ 4`, hence `t + card S - 4k^(19/20) ≤ t + γt/(1-γ)`
  have h22 : 1 / (1 - B.μ) ≤ 2 := by rw [div_le_iff₀ h1minuspos]; linarith
  have h22mul :
      (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((19 : ℝ) / 20) ≤ 4 * (B.k : ℝ) ^ ((19 : ℝ) / 20) := by
    have := mul_le_mul_of_nonneg_right h22 (by positivity : (0 : ℝ) ≤ (B.k : ℝ) ^ ((19 : ℝ) / 20))
    linarith [show (2 / (1 - B.μ)) * (B.k : ℝ) ^ ((19 : ℝ) / 20) =
      2 * ((1 / (1 - B.μ)) * (B.k : ℝ) ^ ((19 : ℝ) / 20)) by ring]
  have hY0ge1 : (1 : ℝ) ≤ (B.Y0.card : ℝ) := by exact_mod_cast B.card_Y0_pos
  have hnnn : (0 : ℝ) ≤ n := le_trans (by positivity) hnV
  have hstar : (2 : ℝ) ^ okFun95a B.basis.p0Min B.k *
      (1 - B.μ - η) ^ ((t : ℝ) + B.μ * t / (1 - B.μ)) * n ≤ (B.ySeq B.haltedPoint).card :=
    far_9_5_star_chain (1 - B.μ - η) B.p0 n _ (B.Y0.card : ℝ)
      (okFun61 B.basis.p0Min B.k) (okFun95a B.basis.p0Min B.k) ((B.k : ℝ) ^ ((19 : ℝ) / 20))
      ((t : ℝ) + B.μ * t / (1 - B.μ)) (t + S.card)
      hp0eta_pos hp0eta_le1 hp0half hp0le (Nat.cast_nonneg _) hnnn (by linarith)
      (by push_cast; linarith) (by positivity) (by unfold okFun95a; ring) h61
  exact far_9_5_final B.μ δ η n _ _ _ B.k B.l t hp0eta_pos h1minuspos (okFun95b_exp _ _)
    (far_9_5_f96_bound hlpos (by omega : t ≤ B.k) B.μ hγeq) hnV hstar

end Book

end CGMS

end Far95

/-!
### `ramseyNumber ![k, l] ≤ (k+l choose l)`

Lean counterpart of the classical bound that Isabelle's AFP entry calls `RN_le_choose` (external
to this AFP entry, from the base `Ramsey_Bounds` entry), used for instance as the
trivial fallback bound inside `Closer_10_1_unconditional` (`Closer_To_Diagonal.thy` line 860,
`RN_le_choose'`) whenever the `Big_Closer_10_1` side condition fails.
-/

section RamseyLeAddChoose

namespace CGMS

open SimpleGraph

/-- **`ramseyNumber ![k, l] ≤ (k+l choose l)`**, given `k > 0` and `l > 0`
(so `k+l ≥ 2`, needed for the Pascal-rule bookkeeping below). Lean
counterpart of Isabelle's `RN_le_choose` / `RN_le_choose'`. -/
theorem ramseyNumber_le_add_choose (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    ramseyNumber ![k, l] ≤ (k + l).choose l := by
  have h1 := ramseyNumber_le_binomialBound k l
  unfold ramseyBinomialBound Combinatorics.Ramsey.binomialBound at h1
  have hstep₁ : ∀ n r : ℕ, n.choose r ≤ (n + 1).choose (r + 1) := fun n r => by
    rw [Nat.choose_succ_succ']; omega
  have hstep₂ : ∀ n r : ℕ, n.choose (r + 1) ≤ (n + 1).choose (r + 1) := fun n r => by
    rw [Nat.choose_succ_succ']; omega
  have h2 := hstep₁ (k + l - 2) (k - 1)
  have h3 := hstep₂ (k + l - 1) (k - 1)
  rw [show k + l - 2 + 1 = k + l - 1 by omega, show k - 1 + 1 = k by omega] at h2
  rw [show k + l - 1 + 1 = k + l by omega, show k - 1 + 1 = k by omega] at h3
  have hsymm : (k + l).choose k = (k + l).choose l := by
    simpa using Nat.choose_symm (show l ≤ k + l by omega)
  omega

end CGMS

end RamseyLeAddChoose

/-!
### `Off_diagonal_conclusion`

Lean counterpart of Isabelle's `Off_diagonal_conclusion` (`Far_From_Diagonal.thy` lines 878–934,
in locale `Book'`): if `card(ySeq halted_point) ≥ (k-t+l choose l)` (where
`t := card(Step_class {red_step})`), the no-clique hypotheses of the `Book` are contradicted. It is
used both here (`Far_9_2`) and in the `Far_9_2`/Lemma 10.2 analogue in `The_Proof.thy`.
-/

section OffDiagonalConclusion

namespace CGMS

open SimpleGraph

namespace Book

variable (B : Book)

/-- **`Off_diagonal_conclusion`**: `card(Yseq halted_point) ≥
(k-t+l choose l)` is impossible. Lean counterpart of Isabelle's
`Off_diagonal_conclusion` (`Far_From_Diagonal.thy` lines 878–934). -/
theorem off_diagonal_conclusion
    (hY : ((B.k - (B.redSteps B.haltedPoint).card + B.l).choose B.l : ℕ) ≤
      (B.ySeq B.haltedPoint).card) : False := by
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  have htk : t < B.k := by
    have h := B.red_step_limit
    rw [B.stepClass_redStep_eq, Set.ncard_coe_finset] at h
    omega
  -- `RN (k-t) l ≤ (k-t+l choose l) ≤ card (ySeq halted_point)`
  obtain ⟨K, hKsub, hKred | hKblue⟩ := B.red_blue_ramsey
    ((ramseyNumber_le_add_choose (B.k - t) B.l (by omega) B.l_pos).trans hY)
  · -- a Red `(k-t)`-clique in `Yseq` extends `Aseq` (a Red `t`-clique) to a Red `k`-clique
    have hvalid := B.validState_stepper B.haltedPoint
    have hKA : AllEdgesBetween B.Red (↑K : Set B.V)
        (↑(B.aSeq B.haltedPoint) : Set B.V) :=
      fun x hx y hy hxy =>
        hvalid.2.2.1.symm x (Or.inr (hKsub hx)) y hy hxy
    have hAcard : (B.aSeq B.haltedPoint).card = t := by
      rw [← B.red_step_eq_aSeq, B.stepClass_redStep_eq, Set.ncard_coe_finset, ← htdef]
    have hdisj : Disjoint K (B.aSeq B.haltedPoint) := hvalid.1.2.2.2.1.mono_left hKsub
    refine B.noRedClique ⟨K ∪ B.aSeq B.haltedPoint, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact isClique_union hKred.isClique (B.aRedClique hvalid) hKA
    · rw [Finset.card_union_of_disjoint hdisj, hKred.card_eq, hAcard]
      omega
  · exact B.noBlueClique ⟨K, hKblue⟩

end Book

end CGMS

end OffDiagonalConclusion

/-!
### `Far_9_2_aux`

Lean counterpart of Isabelle's `Far_9_2_aux` (`Far_From_Diagonal.thy` lines 939–1063, in locale
`Book'`): the capstone assembly of `Far_9_3`, `Far_9_5` and `Off_diagonal_conclusion` into a single
contradiction from a density hypothesis. The proof is elementary except for one isolated numeric
fact (`hnumlog`, Isabelle's `approximation 9` call), which is needed only in the short chain
deriving the local fact `A`.
-/

section Far92Aux

namespace CGMS

namespace Book

variable (B : Book)

/-- **`NumericLogBound`**: `exp(-1/3+1/5) ≤ exp(10/9·ln(134/150))`, a
concrete, free-variable-free numeric inequality (`≈ -0.1333 ≤
-0.1254`). Lean counterpart of the `approximation 9` call inside
Isabelle's `Far_9_2_aux` proof (`Far_From_Diagonal.thy` line 974),
It is a hypothesis here and is proved as `CGMS.numericLogBound` (`CGMS/Main/Numerics.lean`). -/
@[expose] def NumericLogBound : Prop :=
  Real.exp (-1 / 3 + 1 / 5 : ℝ) ≤ Real.exp (10 / 9 * Real.log (134 / 150))

/-- Fact `A`: `exp(-1/3+1/5) ≤ (1-γ-η)^(1/(1-γ))`. -/
private theorem far_9_2_aux_factA (μ η : ℝ) (hγ110 : μ ≤ 1 / 10) (hη : η ≤ μ / 15)
    (hγpos : 0 < μ) (hnumlog : NumericLogBound) :
    Real.exp (-1 / 3 + 1 / 5 : ℝ) ≤ (1 - μ - η) ^ ((1 : ℝ) / (1 - μ)) := by
  have h1minuspos : (0 : ℝ) < 1 - μ := by linarith
  have hp0eta_pos : (0 : ℝ) < 1 - μ - η := by linarith
  have hcoef : (1 : ℝ) / (1 - μ) ≤ 10 / 9 := by
    rw [div_le_div_iff₀ h1minuspos (by norm_num : (0 : ℝ) < 9)]
    nlinarith
  have hlog : Real.log (134 / 150 : ℝ) ≤ Real.log (1 - μ - η) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hneg : Real.log (134 / 150 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  calc Real.exp (-1 / 3 + 1 / 5 : ℝ) ≤ Real.exp ((10 : ℝ) / 9 * Real.log (134 / 150)) := hnumlog
    _ ≤ Real.exp (1 / (1 - μ) * Real.log (134 / 150)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hcoef hneg.le)
    _ ≤ Real.exp (1 / (1 - μ) * Real.log (1 - μ - η)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = _ := by
        rw [Real.rpow_def_of_pos hp0eta_pos]
        congr 1
        ring

/-- Fact `B`: `exp(3γt²/(10k)) ≤ (1-γ-η)^(γt/(1-γ)) · exp(γt²/(2k))`. -/
private theorem far_9_2_aux_factB (μ η : ℝ) (k t : ℕ) (hkR : (0 : ℝ) < k) (hγpos : 0 < μ)
    (hγ110 : μ ≤ 1 / 10) (hη : η ≤ μ / 15) (t23 : (2 : ℝ) * k / 3 ≤ (t : ℝ))
    (hA : Real.exp (-1 / 3 + 1 / 5 : ℝ) ≤ (1 - μ - η) ^ ((1 : ℝ) / (1 - μ))) :
    Real.exp (3 * μ * (t : ℝ) ^ 2 / (10 * k)) ≤
      (1 - μ - η) ^ (μ * (t : ℝ) / (1 - μ)) * Real.exp (μ * (t : ℝ) ^ 2 / (2 * k)) := by
  have hp0eta_pos : (0 : ℝ) < 1 - μ - η := by linarith
  have hstep : 3 * μ * (t : ℝ) ^ 2 / (10 * k) ≤
      μ * t * (-1 / 3 + 1 / 5) + μ * (t : ℝ) ^ 2 / (2 * k) := by
    have h1 : (2 : ℝ) / 15 ≤ (t : ℝ) / (5 * k) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h0 : 3 * (t : ℝ) / (10 * k) ≤ (-1 / 3 + 1 / 5) + (t : ℝ) / (2 * k) := by
      linarith [show 3 * (t : ℝ) / (10 * k) =
        (-1) * ((t : ℝ) / (5 * k)) + (t : ℝ) / (2 * k) by ring]
    have := mul_le_mul_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ μ * t)
    calc 3 * μ * (t : ℝ) ^ 2 / (10 * k) = 3 * (t : ℝ) / (10 * k) * (μ * t) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  calc Real.exp (3 * μ * (t : ℝ) ^ 2 / (10 * k))
      ≤ Real.exp (μ * t * (-1 / 3 + 1 / 5) + μ * (t : ℝ) ^ 2 / (2 * k)) := Real.exp_le_exp.2 hstep
    _ = Real.exp (-1 / 3 + 1 / 5 : ℝ) ^ (μ * (t : ℝ)) * Real.exp (μ * (t : ℝ) ^ 2 / (2 * k)) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.exp_add]
        congr 2
        ring
    _ ≤ ((1 - μ - η) ^ ((1 : ℝ) / (1 - μ))) ^ (μ * (t : ℝ)) *
          Real.exp (μ * (t : ℝ) ^ 2 / (2 * k)) := by gcongr
    _ = _ := by
        rw [← Real.rpow_mul hp0eta_pos.le]
        congr 2
        ring

/-- Fact `D`: `exp(-3γt²/(20k)) ≤ ((1-γ-η)/(1-γ))^t`. -/
private theorem far_9_2_aux_factD (μ η : ℝ) (k t : ℕ) (hkR : (0 : ℝ) < k) (hγpos : 0 < μ)
    (hγ110 : μ ≤ 1 / 10) (hη : η ≤ μ / 15) (hηnn : 0 ≤ η) (t23 : (2 : ℝ) * k / 3 ≤ (t : ℝ)) :
    Real.exp (-(3 * μ * (t : ℝ) ^ 2 / (20 * k))) ≤ ((1 - μ - η) / (1 - μ)) ^ t := by
  have h1minuspos : (0 : ℝ) < 1 - μ := by linarith
  have hetaB : η ≤ μ * (t : ℝ) / (10 * k) := hη.trans (by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith)
  have hpos1 : (0 : ℝ) < 1 + 3 * η / 2 := by positivity
  have hexpD : Real.exp (-(3 * μ * (t : ℝ) / (20 * k))) ≤ (1 - μ - η) / (1 - μ) :=
    calc Real.exp (-(3 * μ * (t : ℝ) / (20 * k))) ≤ Real.exp (-(3 * η / 2)) :=
          Real.exp_le_exp.2 (by
            linarith [show (3 : ℝ) * μ * (t : ℝ) / (20 * k) = 3 * (μ * (t : ℝ) / (10 * k)) / 2 by
              ring])
      _ ≤ 1 / (1 + 3 * η / 2) := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ hpos1 (by linarith [Real.add_one_le_exp (3 * η / 2)])
      _ ≤ (1 - μ - η) / (1 - μ) := by
          rw [div_le_div_iff₀ hpos1 h1minuspos]
          nlinarith
  calc Real.exp (-(3 * μ * (t : ℝ) ^ 2 / (20 * k)))
      = Real.exp (-(3 * μ * (t : ℝ) / (20 * k))) ^ t := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hexpD t

open Classical in
/-- **`Far_9_2_aux`**: a density hypothesis on `X0`/`Y0`/`p0` is
impossible. Lean counterpart of Isabelle's `Far_9_2_aux`
(`Far_From_Diagonal.thy` lines 939–1063). -/
theorem far_9_2_aux (η : ℝ)
    -- `Far_9_3`'s hypotheses:
    (hbook : BookSizeConditions B.basis B.k) (bigX75 : BigX75 B.μ B.l) (big53 : BigRed53 B.μ B.l)
    (hbig41 : BigBlue41 B.μ B.l) (bigzz81 : BigZZ81 B.μ B.l)
    (bigY65B : BigY65Bblue B.l)
    (bigX71 : BigX71 B.μ B.l)
    (hphimono : PhiIneq B.μ B.bigbeta) (hnum93 : BigFar93Numeric B.μ B.k)
    (hp0eps : 1 / (B.k : ℝ) < B.p0 - 3 * eps B.k)
    -- `Far_9_5`'s extra hypotheses:
    -- the `ok_fun_95b` numeric threshold (from `Big_Far_9_2`, threaded directly):
    (hok95b : 0 ≤ okFun95b B.basis.p0Min B.k + B.μ * B.k / 60)
    -- the isolated numeric gap:
    (hnumlog : NumericLogBound)
    -- `Far_9_2_aux`'s own hypotheses:
    (hγeq : B.μ = (B.l : ℝ) / ((B.k : ℝ) + B.l))
    {n : ℝ} (hX0 : n / 2 ≤ (B.X0.card : ℝ)) (hY0 : n ≤ 2 * (B.Y0.card : ℝ) + 1)
    (hp0ge : 1 - B.μ - η ≤ B.p0) (hγ110 : B.μ ≤ 1 / 10) (hηnn : 0 ≤ η) (hη : η ≤ B.μ / 15)
    (hnV : Real.exp (-(B.μ / 20) * B.k) * ((B.k + B.l).choose B.l : ℝ) ≤ n) :
    False := by
  have ⟨mono, ineq85, hub, hk16, big39, big42a, big42b, bigY62_1, bigY62_2, big13,
    hp0Min⟩ := hbook
  have hlpos : 0 < B.l := B.l_pos
  have hkR : (0 : ℝ) < B.k := by exact_mod_cast lt_of_lt_of_le hlpos B.l_le_k
  have hγpos : 0 < B.μ := by
    rw [hγeq]
    have : (0 : ℝ) < B.l := by exact_mod_cast hlpos
    positivity
  set t : ℕ := (B.redSteps B.haltedPoint).card with htdef
  -- `t23`: `2k/3 ≤ t`, via `Far_9_3` (its own `δ := min(1/200, μ/20)` equals `μ/20` here)
  have hnge93 :
      Real.exp (-(min (1 / 200) (B.μ / 20)) * B.k) * ((B.k + B.l).choose B.l : ℝ) ≤ n := by
    rw [min_eq_right (by linarith)]; exact hnV
  have t23 : (2 : ℝ) * B.k / 3 ≤ (t : ℝ) :=
    B.card_redSteps_ge_far mono bigX75 big53 ineq85 hbig41 bigzz81 hub hk16 big39 bigY65B big42a
        big42b
      bigX71 bigY62_1 bigY62_2 hphimono hnum93 hp0eps
      hγeq hnge93 hX0
  have hA := far_9_2_aux_factA B.μ η hγ110 hη hγpos hnumlog
  have hB := far_9_2_aux_factB B.μ η B.k t hkR hγpos hγ110 hη t23 hA
  have hD := far_9_2_aux_factD B.μ η B.k t hkR hγpos hγ110 hη hηnn t23
  -- fact `C`: `δk + γk/60 ≤ 3γt²/(20k)`
  have hC : B.μ / 20 * B.k + B.μ * B.k / 60 ≤ 3 * B.μ * (t : ℝ) ^ 2 / (20 * B.k) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 20 * B.k)]
    nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (B.k : ℝ) / 3) t23 2]
  -- `(k-t+l choose l) ≤ card (ySeq halted_point)`
  have hp0half : (1 : ℝ) / 2 ≤ 1 - B.μ - η := by linarith
  have hq0 : (0 : ℝ) < 1 - B.μ - η := by linarith
  have hq1 : (0 : ℝ) < 1 - B.μ := by linarith
  have hstepY7 := B.card_ySeq_halted_ge_far (B.μ / 20) η bigX75 big53 ineq85 hbig41 bigzz81 hub
      hk16 big39 bigY65B
    big42a big42b bigY62_1 bigY62_2 big13 hp0Min hγeq hnV hY0 hp0half hp0ge hηnn
  have hY : ((B.k - t + B.l).choose B.l : ℝ) ≤ (B.ySeq B.haltedPoint).card :=
    calc ((B.k - t + B.l).choose B.l : ℝ) = 1 * ((B.k - t + B.l).choose B.l : ℝ) := (one_mul _).symm
      _ ≤ Real.exp (okFun95b B.basis.p0Min B.k + B.μ * B.k / 60) *
          ((B.k - t + B.l).choose B.l : ℝ) := by gcongr; exact Real.one_le_exp hok95b
      _ ≤ Real.exp (3 * B.μ * (t : ℝ) ^ 2 / (20 * B.k) + -(B.μ / 20) * B.k +
          okFun95b B.basis.p0Min B.k) * ((B.k - t + B.l).choose B.l : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (Nat.cast_nonneg _)
      _ = (Real.exp (3 * B.μ * (t : ℝ) ^ 2 / (10 * B.k)) *
          Real.exp (-(B.μ / 20) * B.k + okFun95b B.basis.p0Min B.k) *
          Real.exp (-(3 * B.μ * (t : ℝ) ^ 2 / (20 * B.k)))) * ((B.k - t + B.l).choose B.l : ℝ) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
      _ ≤ (Real.exp (3 * B.μ * (t : ℝ) ^ 2 / (10 * B.k)) *
          Real.exp (-(B.μ / 20) * B.k + okFun95b B.basis.p0Min B.k) *
          ((1 - B.μ - η) / (1 - B.μ)) ^ t) * ((B.k - t + B.l).choose B.l : ℝ) := by gcongr
      _ ≤ ((1 - B.μ - η) ^ (B.μ * (t : ℝ) / (1 - B.μ)) *
          Real.exp (B.μ * (t : ℝ) ^ 2 / (2 * B.k)) *
          Real.exp (-(B.μ / 20) * B.k + okFun95b B.basis.p0Min B.k) *
          ((1 - B.μ - η) / (1 - B.μ)) ^ t) * ((B.k - t + B.l).choose B.l : ℝ) := by gcongr
      _ = _ := by ring
      _ ≤ (B.ySeq B.haltedPoint).card := hstepY7
  exact B.off_diagonal_conclusion (by exact_mod_cast hY)

end Book

end CGMS

end Far92Aux

/-!
### `to_Book`

Lean counterpart of Isabelle's `to_Book` (`Far_From_Diagonal.thy` lines 1067–1104, in locale
`No_Cliques`): given a `NoCliques` bundle whose Red graph density already meets the `p0Min`
threshold of a `BookBasis`, and a chosen `μ ∈ (0,1)`, it builds a concrete `Book` instance
witnessing that threshold, via `existsDensityEdgeDensity`.
-/

section ToBook

namespace CGMS

open SimpleGraph

namespace NoCliques

variable (P : NoCliques)

open Classical in
/-- **`toBook`**: builds a `Book` instance from a `NoCliques` bundle whose
red density meets a `BookBasis`'s threshold. Lean counterpart of Isabelle's
`to_Book` (`Far_From_Diagonal.thy` lines 1067–1104). -/
theorem toBook (basis : BookBasis) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hgd : basis.p0Min ≤ graphDensity P.Red) :
    ∃ B : Book, B.toNoCliques = P ∧ B.basis = basis ∧ B.μ = μ ∧
      2 ≤ P.l ∧ (P.n : ℝ) / 2 ≤ (B.X0.card : ℝ) ∧ B.Y0.card = P.n / 2 ∧
      B.X0 = B.Y0ᶜ ∧ graphDensity P.Red ≤ genDensity B.Red B.X0 B.Y0 := by
  classical
  have hgdpos : 0 < graphDensity P.Red := lt_of_lt_of_le basis.p0Min_pos hgd
  -- `Red ≠ ∅ → gorder ≥ 2`: with fewer than `2` vertices, `n.choose 2 = 0`,
  -- forcing `graphDensity = 0` (division by zero), contradicting `hgdpos`.
  have hn2 : 2 ≤ P.n := by
    by_contra hlt
    have : graphDensity P.Red = 0 := by
      unfold graphDensity
      rw [Nat.choose_eq_zero_of_lt (not_le.1 hlt)]
      simp
    linarith
  have hk1 : 1 ≤ P.n / 2 := by omega
  have hkn : P.n / 2 < P.n := by omega
  obtain ⟨Y0, hY0card, hY0density⟩ := existsDensityEdgeDensity P.Red hk1 hkn
  have hgd_le : graphDensity P.Red ≤ genDensity P.Red Y0ᶜ Y0 := by
    rw [genDensity_comm P.Red Y0ᶜ Y0]
    exact hY0density
  have hX0card : (P.n : ℝ) / 2 ≤ ((Y0ᶜ).card : ℝ) := by
    rw [Finset.card_compl, hY0card]
    have hnat : P.n ≤ 2 * (P.n - P.n / 2) := by omega
    have hcast : (P.n : ℝ) ≤ 2 * ((P.n - P.n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  -- `l ≥ 2`: `l = 1` would make any singleton a blue `1`-clique.
  have hl2 : 2 ≤ P.l := by
    by_contra hcon
    have hl1 : P.l = 1 := by have := P.l_pos; omega
    apply P.noBlueClique
    rw [hl1]
    obtain ⟨v⟩ : Nonempty P.V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by norm_num) hn2)
    exact ⟨{v}, by simp⟩
  have hdisj : Disjoint (Y0ᶜ) Y0 := disjoint_compl_left
  have hdensityfull : basis.p0Min ≤ genDensity P.Red Y0ᶜ Y0 := le_trans hgd hgd_le
  let B : Book :=
    { toNoCliques := P
      basis := basis
      μ := μ
      mu_pos := hμ0
      mu_lt_one := hμ1
      X0 := Y0ᶜ
      Y0 := Y0
      disjoint_X0Y0 := hdisj
      density_ge_p0Min := hdensityfull }
  refine ⟨B, rfl, rfl, rfl, hl2, hX0card, hY0card, rfl, hgd_le⟩

end NoCliques

end CGMS

end ToBook

/-!
### `Far_9_2`

Lean counterpart of Isabelle's `Far_9_2` (`Far_From_Diagonal.thy` lines 1129–1156, in locale
`No_Cliques`): the capstone theorem, assembling `toBook` and `far_9_2_aux` into a single
contradiction from a density hypothesis stated directly on the ambient `NoCliques` bundle, with no
`Book`/`Book'` interpretation left over. Isabelle's `to_Book'` (a thin `γ := l/(k+l)`-fixing
wrapper around `to_Book`) gets no separate Lean lemma, in keeping with the `Book'`-as-hypothesis
convention: `μ := l/(k+l)` is simply the value with which `toBook` is called here.
-/

section Far92

namespace CGMS

namespace NoCliques

variable (P : NoCliques)

open Classical in
/-- **`Far_9_2`**: a density hypothesis on `Red` (relative to the forbidden
clique sizes `k`,`l`) is impossible. Lean counterpart of Isabelle's
`Far_9_2` (`Far_From_Diagonal.thy` lines 1129–1156). -/
theorem false_of_graphDensity_ge_far (basis : BookBasis) (η : ℝ)
    -- `Far_9_2_aux`'s hypotheses, restated over `P.k`/`P.l`/`γ := l/(k+l)`:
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
    (hok95b : 0 ≤ okFun95b basis.p0Min P.k + ((P.l : ℝ) / ((P.k : ℝ) + P.l)) * P.k / 60)
    (hnumlog : Book.NumericLogBound)
    -- `Far_9_2`'s own hypotheses:
    (gd : 1 - (P.l : ℝ) / ((P.k : ℝ) + P.l) - η ≤ graphDensity P.Red)
    (hp0MinOK : basis.p0Min ≤ 1 - (P.l : ℝ) / ((P.k : ℝ) + P.l) - η)
    (hγ110 : (P.l : ℝ) / ((P.k : ℝ) + P.l) ≤ 1 / 10) (hηnn : 0 ≤ η)
    (hη : η ≤ ((P.l : ℝ) / ((P.k : ℝ) + P.l)) / 15)
    (hnV : Real.exp (-(((P.l : ℝ) / ((P.k : ℝ) + P.l)) / 20) * P.k) *
        ((P.k + P.l).choose P.l : ℝ) ≤ (P.n : ℝ)) :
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
    P.toBook basis _ (div_pos hlR hklR) hμ1 (le_trans hp0MinOK gd)
  have hBk : B.k = P.k := by rw [hBP]
  have hBl : B.l = P.l := by rw [hBP]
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
  have hok95b' : 0 ≤ okFun95b B.basis.p0Min B.k + B.μ * B.k / 60 := by rwa [hBk, hBμ, hBbasis]
  have hγeq : B.μ = (B.l : ℝ) / ((B.k : ℝ) + B.l) := by rwa [hBk, hBl]
  have hY0 : (P.n : ℝ) ≤ 2 * (B.Y0.card : ℝ) + 1 := by
    have hnat : P.n ≤ 2 * (P.n / 2) + 1 := by omega
    rw [← hBY0] at hnat
    exact_mod_cast hnat
  -- `B.p0 = genDensity B.Red B.X0 B.Y0 ≥ graphDensity P.Red ≥ 1-γ-η`
  have hp0ge : 1 - B.μ - η ≤ B.p0 := by
    rw [hBμ]
    exact gd.trans hBgdle
  have hγ110' : B.μ ≤ 1 / 10 := by rwa [hBμ]
  have hη' : η ≤ B.μ / 15 := by rwa [hBμ]
  have hnV' : Real.exp (-(B.μ / 20) * B.k) * ((B.k + B.l).choose B.l : ℝ) ≤ (P.n : ℝ) := by
    rw [hBμ, hBk, hBl]; exact hnV
  have hbook' : BookSizeConditions B.basis B.k :=
    { mono, ineq85 := ineq85', hub := hub', hk16 := hk16', big39 := big39', big42a := big42a',
      big42b := big42b', bigY62_1 := bigY62_1', bigY62_2 := bigY62_2', big13 := big13',
      hp0Min := hp0Min' }
  exact B.far_9_2_aux η hbook' bigX75' big53' hbig41' bigzz81'
    bigY65B' bigX71' hphimono hnum93' hp0eps
    hok95b' hnumlog hγeq hBX0 hY0 hp0ge hγ110' hηnn hη' hnV'

end NoCliques

end CGMS

end Far92
