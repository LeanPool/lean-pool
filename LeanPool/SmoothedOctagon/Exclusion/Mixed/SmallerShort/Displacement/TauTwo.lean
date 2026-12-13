/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

-- Modified by Lean Pool contributors for the Lean and Mathlib port.

module

public import LeanPool.SmoothedOctagon.Exclusion.Mixed.SmallerShort.Envelope

/-!
# Smaller-short window, displacement: the `τ = 2` continuation

On the domain `2 ≤ x ≤ 13/6`, `11/10 ≤ α ≤ x ≤ β`, `1/3 ≤ r_A`, `3/4 ≤ u ≤ 19/25`,
`0 < D < 3α²`, the weighted face value
`G*_2(q) = ssF x β α u q 2 (log(2q/r_A)) (4(4 - 6q/r_A)/(5α - 1))` is strictly increasing in the
scale `q ∈ (0, 1/7]`.

The proof: `G*_2(q)` is a cubic polynomial in `q` plus `log(2q/r_A)`, and
`q(G*_2)'(q) = 1 - K₁q + K₂q² - 3NA₂q³`. In the Bernstein basis of `[0, 1/7]` its coefficients
are `1, B₁, B₂, B₃`; `B₁ > 0` is the direct bound `K₁ < 21`. Each of `B₂, B₃` is affine in `u`
and in `v = 1/r_A` and a convex quadratic in `Δ = D/α²`, so it is positive once its
`Δ`-discriminant is negative at the four corners `u ∈ {3/4, 19/25}`, `v ∈ {1 + 2/α, 3}`
(`p = r_A ∈ {α/(α + 2), 1/3}`). Each corner discriminant,
cleared of `S²α⁴(5α - 1)²` (`S²α⁶(5α - 1)²` at `v = 1 + 2/α`), is an integer polynomial `P(α, S)`
with a positive Bernstein form in `S ∈ [3, 19/6]` whose coefficients are polynomials in
`10α - 11 ≥ 0` with nonnegative coefficients.

## Main API

* `dspf_tau2_cont`: the statement of `dsp_tau2_cont` (the displacement bound).
-/

@[expose] public section

namespace SmoothedOctagon

open Set Real

/-- `H = S(1 - u) - 1/S`. -/
private noncomputable def dspfcH (S u : ℝ) : ℝ := S * (1 - u) - 1 / S

/-- `B = 2e + Sb`, `b = 1/a²`, `e = 1 - b`. -/
private noncomputable def dspfcB (a S : ℝ) : ℝ := 2 * (1 - 1 / a ^ 2) + S / a ^ 2

/-- `A = e² + eSb + S²b²`. -/
private noncomputable def dspfcA (a S : ℝ) : ℝ :=
  (1 - 1 / a ^ 2) ^ 2 + (1 - 1 / a ^ 2) * (S / a ^ 2) + (S / a ^ 2) ^ 2

/-- `K = eH + (2S - 1)b`. -/
private noncomputable def dspfcK (a S u : ℝ) : ℝ :=
  (1 - 1 / a ^ 2) * dspfcH S u + (2 * S - 1) / a ^ 2

/-! ### The Bernstein coefficients `B₂`, `B₃`

The coefficients of `B_i = c₀ + c₁A₁ + c₂A₂ + c₃A₃`, with
`M = 16/k`, `N = 24v/k`, `k = 5a - 1`, `v = 1/r_A`. -/

private noncomputable def t2c0 (a v : ℝ) : ℝ := 1 - 2 * (1 + 6 * v / (5 * a - 1)) / 21
private noncomputable def t2c1 (a v : ℝ) : ℝ :=
  -2 * (2 + 16 / (5 * a - 1)) / 21 + 48 / 147 * (v / (5 * a - 1))
private noncomputable def t2c2 (a : ℝ) : ℝ := (4 + 32 / (5 * a - 1)) / 147
private noncomputable def t3c0 (a v : ℝ) : ℝ := 1 - (1 + 6 * v / (5 * a - 1)) / 7
private noncomputable def t3c1 (a v : ℝ) : ℝ :=
  -(2 + 16 / (5 * a - 1)) / 7 + 48 / 49 * (v / (5 * a - 1))
private noncomputable def t3c2 (a v : ℝ) : ℝ :=
  (4 + 32 / (5 * a - 1)) / 49 - 72 / 343 * (v / (5 * a - 1))

/-- A coefficient `B_i = c₀ + c₁A₁ + c₂A₂ + c₃A₃` of the Bernstein form, with
`A₁ = B - ΔH`, `A₂ = A - ΔK + uΔ²`, `A₃ = 2uΔ - K`. -/
private noncomputable def qB (c0 c1 c2 c3 a S u Δ : ℝ) : ℝ :=
  c0 + c1 * (dspfcB a S - Δ * dspfcH S u) + c2 * (dspfcA a S - Δ * dspfcK a S u + u * Δ ^ 2) +
    c3 * (2 * u * Δ - dspfcK a S u)

/-- The `Δ`-discriminant of `qB`, sign-reversed: `4β₂β₀ - β₁²`. -/
private noncomputable def qDisc (c0 c1 c2 c3 a S u : ℝ) : ℝ :=
  4 * (c2 * u) * (c0 + c1 * dspfcB a S + c2 * dspfcA a S - c3 * dspfcK a S u) -
    (-c1 * dspfcH S u - c2 * dspfcK a S u + 2 * u * c3) ^ 2

/-- The discriminant of `B₂` at `(u, v)`. -/
private noncomputable def disc2 (a S u v : ℝ) : ℝ :=
  qDisc (t2c0 a v) (t2c1 a v) (t2c2 a) (-2 / 21) a S u

/-- The discriminant of `B₃` at `(u, v)`. -/
private noncomputable def disc3 (a S u v : ℝ) : ℝ :=
  qDisc (t3c0 a v) (t3c1 a v) (t3c2 a v) (-1 / 7) a S u

/-! ### The eight corner discriminants

For each corner, `P` is the discriminant cleared of its positive denominator, and
`P_pos` writes a positive multiple of `P` in the Bernstein basis
`(S - 3)^i (19 - 6S)^(4-i)` of `S ∈ [3, 19/6]`, with coefficients polynomials in `10a - 11 ≥ 0`
with nonnegative integer coefficients, plus a positive constant. Explicit natural exponents
keep elaboration of the certificate equalities from repeating power instance search. -/


/-- The corner polynomial `b2_34_3` (`B_2` at `u = 3/4`, `p = 1/3`). -/
private noncomputable def P_b2_34_3 (a S : ℝ) : ℝ :=
    -900 * a ^ (6 : ℕ) * S ^ (4 : ℕ) + 7350 * a ^ (6 : ℕ) * S ^ (3 : ℕ)
    + 20475 * a ^ (6 : ℕ) * S ^ (2 : ℕ) - 29400 * a ^ (6 : ℕ) * S - 14400 * a ^ (6 : ℕ)
    - 360 * a ^ (5 : ℕ) * S ^ (4 : ℕ) + 1260 * a ^ (5 : ℕ) * S ^ (3 : ℕ)
    + 13650 * a ^ (5 : ℕ) * S ^ (2 : ℕ) - 5040 * a ^ (5 : ℕ) * S - 5760 * a ^ (5 : ℕ)
    + 2064 * a ^ (4 : ℕ) * S ^ (4 : ℕ) - 8946 * a ^ (4 : ℕ) * S ^ (3 : ℕ)
    - 31677 * a ^ (4 : ℕ) * S ^ (2 : ℕ) + 6984 * a ^ (4 : ℕ) * S - 5376 * a ^ (4 : ℕ)
    + 3360 * a ^ (3 : ℕ) * S ^ (4 : ℕ) - 13440 * a ^ (3 : ℕ) * S ^ (3 : ℕ)
    + 11520 * a ^ (3 : ℕ) * S ^ (2 : ℕ) + 7680 * a ^ (3 : ℕ) * S - 7680 * a ^ (3 : ℕ)
    + 563 * a ^ (2 : ℕ) * S ^ (4 : ℕ) - 2152 * a ^ (2 : ℕ) * S ^ (3 : ℕ)
    + 1416 * a ^ (2 : ℕ) * S ^ (2 : ℕ) + 2144 * a ^ (2 : ℕ) * S - 1744 * a ^ (2 : ℕ)
    - 70 * a * S ^ (4 : ℕ) + 560 * a * S ^ (3 : ℕ) - 1680 * a * S ^ (2 : ℕ) + 2240 * a * S
    - 1120 * a - 49 * S ^ (4 : ℕ) + 392 * S ^ (3 : ℕ) - 1176 * S ^ (2 : ℕ) + 1568 * S - 784

private theorem P_b2_34_3_pos {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < P_b2_34_3 a S := by
  let left := S - 3
  let right := 19 - 6 * S
  let shape := 10 * a - 11
  have hleft : 0 ≤ left := by dsimp only [left]; linarith only [hS]
  have hright : 0 ≤ right := by dsimp only [right]; linarith only [hS2]
  have hshape : 0 ≤ shape := by dsimp only [shape]; linarith only [ha]
  have e : 40000 * P_b2_34_3 a S =
      3169182160 + 1 * right ^ (4 : ℕ) + 11336686580 * left * right ^ (3 : ℕ)
        + 211475011185 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 1315456747010 * left ^ (3 : ℕ) * right
        + 2728599383540 * left ^ (4 : ℕ)
      + (4269063694 * right ^ (4 : ℕ) + 109027258216 * left * right ^ (3 : ℕ)
        + 1043142823950 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 4431784716652 * left ^ (3 : ℕ) * right
        + 7054799952952 * left ^ (4 : ℕ)) * shape
      + (1429893455 * right ^ (4 : ℕ) + 35932084508 * left * right ^ (3 : ℕ)
        + 338382003039 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 1415383526702 * left ^ (3 : ℕ) * right
        + 2218738218332 * left ^ (4 : ℕ)) * shape ^ (2 : ℕ)
      + (212969700 * right ^ (4 : ℕ) + 5321008752 * left * right ^ (3 : ℕ)
        + 49822628196 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 207207119208 * left ^ (3 : ℕ) * right
        + 322956624528 * left ^ (4 : ℕ)) * shape ^ (3 : ℕ)
      + (16019295 * right ^ (4 : ℕ) + 399375468 * left * right ^ (3 : ℕ)
        + 3731470479 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 15485511582 * left ^ (3 : ℕ) * right
        + 24084162012 * left ^ (4 : ℕ)) * shape ^ (4 : ℕ)
      + (589806 * right ^ (4 : ℕ) + 14698152 * left * right ^ (3 : ℕ)
        + 137271246 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 569436588 * left ^ (3 : ℕ) * right
        + 885264408 * left ^ (4 : ℕ)) * shape ^ (5 : ℕ)
      + (8289 * right ^ (4 : ℕ) + 206724 * left * right ^ (3 : ℕ)
        + 1932129 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 8020914 * left ^ (3 : ℕ) * right
        + 12478644 * left ^ (4 : ℕ)) * shape ^ (6 : ℕ) := by
    dsimp only [left, right, shape]
    unfold P_b2_34_3
    ring
  have : 0 < 40000 * P_b2_34_3 a S := by
    rw [e]
    clear e
    positivity
  exact pos_of_mul_pos_right this (by norm_num)

/-- Corner discriminant `b2_34_3`: `P_b2_34_3` is the cleared discriminant. -/
private theorem disc_b2_34_3 {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < disc2 a S (3 / 4) 3 := by
  have ha0 : 0 < a := by linarith
  have hk : 0 < 5 * a - 1 := by linarith
  have hS0 : 0 < S := by linarith
  have key : disc2 a S (3 / 4) 3 * (S ^ 2 * a ^ 4 * (5 * a - 1) ^ 2) =
      1 / 21609 * P_b2_34_3 a S := by
    unfold disc2 qDisc t2c0 t2c1 t2c2 dspfcK dspfcH dspfcB dspfcA P_b2_34_3
    field_simp
    ring
  have h : 0 < 1 / 21609 * P_b2_34_3 a S := mul_pos (by norm_num) (P_b2_34_3_pos ha hS hS2)
  rw [← key] at h
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h

/-- The corner polynomial `b2_34_a` (`B_2` at `u = 3/4`, `p = a/(a + 2)`). -/
private noncomputable def P_b2_34_a (a S : ℝ) : ℝ :=
    -900 * a ^ (8 : ℕ) * S ^ (4 : ℕ) + 7350 * a ^ (8 : ℕ) * S ^ (3 : ℕ)
    + 20475 * a ^ (8 : ℕ) * S ^ (2 : ℕ) - 29400 * a ^ (8 : ℕ) * S - 14400 * a ^ (8 : ℕ)
    - 1800 * a ^ (7 : ℕ) * S ^ (4 : ℕ) + 6300 * a ^ (7 : ℕ) * S ^ (3 : ℕ)
    + 23730 * a ^ (7 : ℕ) * S ^ (2 : ℕ) - 25200 * a ^ (7 : ℕ) * S - 28800 * a ^ (7 : ℕ)
    + 2640 * a ^ (6 : ℕ) * S ^ (4 : ℕ) - 14994 * a ^ (6 : ℕ) * S ^ (3 : ℕ)
    - 36861 * a ^ (6 : ℕ) * S ^ (2 : ℕ) + 31176 * a ^ (6 : ℕ) * S + 3840 * a ^ (6 : ℕ)
    + 6480 * a ^ (5 : ℕ) * S ^ (4 : ℕ) - 19152 * a ^ (5 : ℕ) * S ^ (3 : ℕ)
    + 7776 * a ^ (5 : ℕ) * S ^ (2 : ℕ) + 7488 * a ^ (5 : ℕ) * S + 11520 * a ^ (5 : ℕ)
    + 659 * a ^ (4 : ℕ) * S ^ (4 : ℕ) - 4840 * a ^ (4 : ℕ) * S ^ (3 : ℕ)
    + 8328 * a ^ (4 : ℕ) * S ^ (2 : ℕ) + 3680 * a ^ (4 : ℕ) * S - 12496 * a ^ (4 : ℕ)
    - 2422 * a ^ (3 : ℕ) * S ^ (4 : ℕ) + 9968 * a ^ (3 : ℕ) * S ^ (3 : ℕ)
    - 9744 * a ^ (3 : ℕ) * S ^ (2 : ℕ) - 3136 * a ^ (3 : ℕ) * S + 4256 * a ^ (3 : ℕ)
    - 49 * a ^ (2 : ℕ) * S ^ (4 : ℕ) + 392 * a ^ (2 : ℕ) * S ^ (3 : ℕ)
    - 1176 * a ^ (2 : ℕ) * S ^ (2 : ℕ) + 1568 * a ^ (2 : ℕ) * S - 784 * a ^ (2 : ℕ)

private theorem P_b2_34_a_pos {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < P_b2_34_a a S := by
  let left := S - 3
  let right := 19 - 6 * S
  let shape := 10 * a - 11
  have hleft : 0 ≤ left := by dsimp only [left]; linarith only [hS]
  have hright : 0 ≤ right := by dsimp only [right]; linarith only [hS2]
  have hshape : 0 ≤ shape := by dsimp only [shape]; linarith only [ha]
  have e : 4000000 * P_b2_34_a a S =
      394285360000 + 3241 * right ^ (4 : ℕ) + 1401762294452 * left * right ^ (3 : ℕ)
        + 26143764051465 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 162597148443794 * left ^ (3 : ℕ) * right + 337217468111444 * left ^ (4 : ℕ)
      + (600285298932 * right ^ (4 : ℕ) + 15487118321664 * left * right ^ (3 : ℕ)
        + 149616775460724 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 641556362370264 * left ^ (3 : ℕ) * right + 1030394549196144 * left ^ (4 : ℕ)) * shape
      + (273808271420 * right ^ (4 : ℕ) + 6928568852096 * left * right ^ (3 : ℕ)
        + 65690772127788 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 276590855745704 * left ^ (3 : ℕ) * right
        + 436394108137664 * left ^ (4 : ℕ)) * shape ^ (2 : ℕ)
      + (62082686844 * right ^ (4 : ℕ) + 1557429308064 * left * right ^ (3 : ℕ)
        + 14639806057884 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 61114959117864 * left ^ (3 : ℕ) * right
        + 95602208032944 * left ^ (4 : ℕ)) * shape ^ (3 : ℕ)
      + (8138290670 * right ^ (4 : ℕ) + 203301701480 * left * right ^ (3 : ℕ)
        + 1903001706990 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 7910744635820 * left ^ (3 : ℕ) * right
        + 12322312424120 * left ^ (4 : ℕ)) * shape ^ (4 : ℕ)
      + (645657516 * right ^ (4 : ℕ) + 16098382272 * left * right ^ (3 : ℕ)
        + 150404873580 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 624062203944 * left ^ (3 : ℕ) * right
        + 970272648144 * left ^ (4 : ℕ)) * shape ^ (5 : ℕ)
      + (30492492 * right ^ (4 : ℕ) + 759827424 * left * right ^ (3 : ℕ)
        + 7095035004 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 29423699304 * left ^ (3 : ℕ) * right
        + 45725222784 * left ^ (4 : ℕ)) * shape ^ (6 : ℕ)
      + (782820 * right ^ (4 : ℕ) + 19510176 * left * right ^ (3 : ℕ)
        + 182221188 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 755893464 * left ^ (3 : ℕ) * right
        + 1175057424 * left ^ (4 : ℕ)) * shape ^ (7 : ℕ)
      + (8289 * right ^ (4 : ℕ) + 206724 * left * right ^ (3 : ℕ)
        + 1932129 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 8020914 * left ^ (3 : ℕ) * right
        + 12478644 * left ^ (4 : ℕ)) * shape ^ (8 : ℕ) := by
    dsimp only [left, right, shape]
    unfold P_b2_34_a
    ring
  have : 0 < 4000000 * P_b2_34_a a S := by
    rw [e]
    clear e
    positivity
  exact pos_of_mul_pos_right this (by norm_num)

/-- Corner discriminant `b2_34_a`: `P_b2_34_a` is the cleared discriminant. -/
private theorem disc_b2_34_a {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < disc2 a S (3 / 4) (1 + 2 / a) := by
  have ha0 : 0 < a := by linarith
  have hk : 0 < 5 * a - 1 := by linarith
  have hS0 : 0 < S := by linarith
  have key : disc2 a S (3 / 4) (1 + 2 / a) * (S ^ 2 * a ^ 6 * (5 * a - 1) ^ 2) =
      1 / 21609 * P_b2_34_a a S := by
    unfold disc2 qDisc t2c0 t2c1 t2c2 dspfcK dspfcH dspfcB dspfcA P_b2_34_a
    field_simp
    ring
  have h : 0 < 1 / 21609 * P_b2_34_a a S := mul_pos (by norm_num) (P_b2_34_a_pos ha hS hS2)
  rw [← key] at h
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h

/-- The corner polynomial `b2_19_3` (`B_2` at `u = 19/25`, `p = 1/3`). -/
private noncomputable def P_b2_19_3 (a S : ℝ) : ℝ :=
    -32400 * a ^ (6 : ℕ) * S ^ (4 : ℕ) + 279300 * a ^ (6 : ℕ) * S ^ (3 : ℕ)
    + 789650 * a ^ (6 : ℕ) * S ^ (2 : ℕ) - 1163750 * a ^ (6 : ℕ) * S - 562500 * a ^ (6 : ℕ)
    - 12960 * a ^ (5 : ℕ) * S ^ (4 : ℕ) + 47880 * a ^ (5 : ℕ) * S ^ (3 : ℕ)
    + 536640 * a ^ (5 : ℕ) * S ^ (2 : ℕ) - 199500 * a ^ (5 : ℕ) * S - 225000 * a ^ (5 : ℕ)
    + 77904 * a ^ (4 : ℕ) * S ^ (4 : ℕ) - 350748 * a ^ (4 : ℕ) * S ^ (3 : ℕ)
    - 1254714 * a ^ (4 : ℕ) * S ^ (2 : ℕ) + 273950 * a ^ (4 : ℕ) * S - 210000 * a ^ (4 : ℕ)
    + 126720 * a ^ (3 : ℕ) * S ^ (4 : ℕ) - 528000 * a ^ (3 : ℕ) * S ^ (3 : ℕ)
    + 456000 * a ^ (3 : ℕ) * S ^ (2 : ℕ) + 300000 * a ^ (3 : ℕ) * S - 300000 * a ^ (3 : ℕ)
    + 21276 * a ^ (2 : ℕ) * S ^ (4 : ℕ) - 84900 * a ^ (2 : ℕ) * S ^ (3 : ℕ)
    + 56675 * a ^ (2 : ℕ) * S ^ (2 : ℕ) + 83750 * a ^ (2 : ℕ) * S - 68125 * a ^ (2 : ℕ)
    - 2520 * a * S ^ (4 : ℕ) + 21000 * a * S ^ (3 : ℕ) - 64750 * a * S ^ (2 : ℕ) + 87500 * a * S
    - 43750 * a - 1764 * S ^ (4 : ℕ) + 14700 * S ^ (3 : ℕ) - 45325 * S ^ (2 : ℕ) + 61250 * S
    - 30625

private theorem P_b2_19_3_pos {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < P_b2_19_3 a S := by
  let left := S - 3
  let right := 19 - 6 * S
  let shape := 10 * a - 11
  have hleft : 0 ≤ left := by dsimp only [left]; linarith only [hS]
  have hright : 0 ≤ right := by dsimp only [right]; linarith only [hS2]
  have hshape : 0 ≤ shape := by dsimp only [shape]; linarith only [ha]
  have e : 20000 * P_b2_19_3 a S =
      35898958660 + 12 * right ^ (4 : ℕ) + 196134093817 * left * right ^ (3 : ℕ)
        + 3666152140673 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 22851315765090 * left ^ (3 : ℕ) * right
        + 47495894990040 * left ^ (4 : ℕ)
      + (74580501332 * right ^ (4 : ℕ) + 1911059721310 * left * right ^ (3 : ℕ)
        + 18341864639498 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 78155944151964 * left ^ (3 : ℕ) * right + 124762130136288 * left ^ (4 : ℕ)) * shape
      + (26715789364 * right ^ (4 : ℕ) + 672032284495 * left * right ^ (3 : ℕ)
        + 6334979938891 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 26523484395198 * left ^ (3 : ℕ) * right
        + 41616963203256 * left ^ (4 : ℕ)) * shape ^ (2 : ℕ)
      + (4067720616 * right ^ (4 : ℕ) + 101703083620 * left * right ^ (3 : ℕ)
        + 952952787004 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 3965997932232 * left ^ (3 : ℕ) * right
        + 6185776408704 * left ^ (4 : ℕ)) * shape ^ (3 : ℕ)
      + (308364504 * right ^ (4 : ℕ) + 7692636535 * left * right ^ (3 : ℕ)
        + 71919661551 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 298654133598 * left ^ (3 : ℕ) * right
        + 464784917256 * left ^ (4 : ℕ)) * shape ^ (4 : ℕ)
      + (11369988 * right ^ (4 : ℕ) + 283515582 * left * right ^ (3 : ℕ)
        + 2649467562 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 10997431452 * left ^ (3 : ℕ) * right
        + 17107572384 * left ^ (4 : ℕ)) * shape ^ (5 : ℕ)
      + (159396 * right ^ (4 : ℕ) + 3977825 * left * right ^ (3 : ℕ)
        + 37202389 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 154539522 * left ^ (3 : ℕ) * right
        + 240583464 * left ^ (4 : ℕ)) * shape ^ (6 : ℕ) := by
    dsimp only [left, right, shape]
    unfold P_b2_19_3
    ring
  have : 0 < 20000 * P_b2_19_3 a S := by
    rw [e]
    clear e
    positivity
  exact pos_of_mul_pos_right this (by norm_num)

/-- Corner discriminant `b2_19_3`: `P_b2_19_3` is the cleared discriminant. -/
private theorem disc_b2_19_3 {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < disc2 a S (19 / 25) 3 := by
  have ha0 : 0 < a := by linarith
  have hk : 0 < 5 * a - 1 := by linarith
  have hS0 : 0 < S := by linarith
  have key : disc2 a S (19 / 25) 3 * (S ^ 2 * a ^ 4 * (5 * a - 1) ^ 2) =
      16 / 13505625 * P_b2_19_3 a S := by
    unfold disc2 qDisc t2c0 t2c1 t2c2 dspfcK dspfcH dspfcB dspfcA P_b2_19_3
    field_simp
    ring
  have h : 0 < 16 / 13505625 * P_b2_19_3 a S := mul_pos (by norm_num) (P_b2_19_3_pos ha hS hS2)
  rw [← key] at h
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h

/-- The corner polynomial `b2_19_a` (`B_2` at `u = 19/25`, `p = a/(a + 2)`). -/
private noncomputable def P_b2_19_a (a S : ℝ) : ℝ :=
    -32400 * a ^ (8 : ℕ) * S ^ (4 : ℕ) + 279300 * a ^ (8 : ℕ) * S ^ (3 : ℕ)
    + 789650 * a ^ (8 : ℕ) * S ^ (2 : ℕ) - 1163750 * a ^ (8 : ℕ) * S - 562500 * a ^ (8 : ℕ)
    - 64800 * a ^ (7 : ℕ) * S ^ (4 : ℕ) + 239400 * a ^ (7 : ℕ) * S ^ (3 : ℕ)
    + 911640 * a ^ (7 : ℕ) * S ^ (2 : ℕ) - 997500 * a ^ (7 : ℕ) * S - 1125000 * a ^ (7 : ℕ)
    + 98640 * a ^ (6 : ℕ) * S ^ (4 : ℕ) - 580572 * a ^ (6 : ℕ) * S ^ (3 : ℕ)
    - 1450314 * a ^ (6 : ℕ) * S ^ (2 : ℕ) + 1231550 * a ^ (6 : ℕ) * S + 150000 * a ^ (6 : ℕ)
    + 241920 * a ^ (5 : ℕ) * S ^ (4 : ℕ) - 753696 * a ^ (5 : ℕ) * S ^ (3 : ℕ)
    + 331800 * a ^ (5 : ℕ) * S ^ (2 : ℕ) + 290400 * a ^ (5 : ℕ) * S + 450000 * a ^ (5 : ℕ)
    + 25884 * a ^ (4 : ℕ) * S ^ (4 : ℕ) - 190500 * a ^ (4 : ℕ) * S ^ (3 : ℕ)
    + 320675 * a ^ (4 : ℕ) * S ^ (2 : ℕ) + 143750 * a ^ (4 : ℕ) * S - 488125 * a ^ (4 : ℕ)
    - 91224 * a ^ (3 : ℕ) * S ^ (4 : ℕ) + 390600 * a ^ (3 : ℕ) * S ^ (3 : ℕ)
    - 383950 * a ^ (3 : ℕ) * S ^ (2 : ℕ) - 122500 * a ^ (3 : ℕ) * S + 166250 * a ^ (3 : ℕ)
    - 1764 * a ^ (2 : ℕ) * S ^ (4 : ℕ) + 14700 * a ^ (2 : ℕ) * S ^ (3 : ℕ)
    - 45325 * a ^ (2 : ℕ) * S ^ (2 : ℕ) + 61250 * a ^ (2 : ℕ) * S - 30625 * a ^ (2 : ℕ)

private theorem P_b2_19_a_pos {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < P_b2_19_a a S := by
  let left := S - 3
  let right := 19 - 6 * S
  let shape := 10 * a - 11
  have hleft : 0 ≤ left := by dsimp only [left]; linarith only [hS]
  have hright : 0 ≤ right := by dsimp only [right]; linarith only [hS2]
  have hshape : 0 ≤ shape := by dsimp only [shape]; linarith only [ha]
  have e : 2000000 * P_b2_19_a a S =
      4451457190000 + 1368 * right ^ (4 : ℕ) + 24250789423825 * left * right ^ (3 : ℕ)
        + 453220798595681 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 2824519012184850 * left ^ (3 : ℕ) * right + 5869901788220088 * left ^ (4 : ℕ)
      + (9958055655372 * right ^ (4 : ℕ) + 258603629996756 * left * right ^ (3 : ℕ)
        + 2513467657071448 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 10838429985929832 * left ^ (3 : ℕ) * right + 17498731857854544 * left ^ (4 : ℕ)) * shape
      + (4954136037460 * right ^ (4 : ℕ) + 125621488407876 * left * right ^ (3 : ℕ)
        + 1193391631479416 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 5034287586838104 * left ^ (3 : ℕ) * right
        + 7957337431523760 * left ^ (4 : ℕ)) * shape ^ (2 : ℕ)
      + (1164627929196 * right ^ (4 : ℕ) + 29252381308140 * left * right ^ (3 : ℕ)
        + 275303764228384 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 1150635382857912 * left ^ (3 : ℕ) * right
        + 1802032017258384 * left ^ (4 : ℕ)) * shape ^ (3 : ℕ)
      + (155301815140 * right ^ (4 : ℕ) + 3883500960870 * left * right ^ (3 : ℕ)
        + 36388016877890 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 151416185749020 * left ^ (3 : ℕ) * right
        + 236092923511200 * left ^ (4 : ℕ)) * shape ^ (4 : ℕ)
      + (12416432388 * right ^ (4 : ℕ) + 309861079340 * left * right ^ (3 : ℕ)
        + 2897600397496 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 12033691634520 * left ^ (3 : ℕ) * right
        + 18726768888048 * left ^ (4 : ℕ)) * shape ^ (5 : ℕ)
      + (587900892 * right ^ (4 : ℕ) + 14661340836 * left * right ^ (3 : ℕ)
        + 137013459088 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 568668567672 * left ^ (3 : ℕ) * right
        + 884453947344 * left ^ (4 : ℕ)) * shape ^ (6 : ℕ)
      + (15087300 * right ^ (4 : ℕ) + 376286996 * left * right ^ (3 : ℕ)
        + 3516957136 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 14599616904 * left ^ (3 : ℕ) * right
        + 22712024880 * left ^ (4 : ℕ)) * shape ^ (7 : ℕ)
      + (159396 * right ^ (4 : ℕ) + 3977825 * left * right ^ (3 : ℕ)
        + 37202389 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 154539522 * left ^ (3 : ℕ) * right
        + 240583464 * left ^ (4 : ℕ)) * shape ^ (8 : ℕ) := by
    dsimp only [left, right, shape]
    unfold P_b2_19_a
    ring
  have : 0 < 2000000 * P_b2_19_a a S := by
    rw [e]
    clear e
    positivity
  exact pos_of_mul_pos_right this (by norm_num)

/-- Corner discriminant `b2_19_a`: `P_b2_19_a` is the cleared discriminant. -/
private theorem disc_b2_19_a {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < disc2 a S (19 / 25) (1 + 2 / a) := by
  have ha0 : 0 < a := by linarith
  have hk : 0 < 5 * a - 1 := by linarith
  have hS0 : 0 < S := by linarith
  have key : disc2 a S (19 / 25) (1 + 2 / a) * (S ^ 2 * a ^ 6 * (5 * a - 1) ^ 2) =
      16 / 13505625 * P_b2_19_a a S := by
    unfold disc2 qDisc t2c0 t2c1 t2c2 dspfcK dspfcH dspfcB dspfcA P_b2_19_a
    field_simp
    ring
  have h : 0 < 16 / 13505625 * P_b2_19_a a S := mul_pos (by norm_num) (P_b2_19_a_pos ha hS hS2)
  rw [← key] at h
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h

/-- The corner polynomial `b3_34_3` (`B_3` at `u = 3/4`, `p = 1/3`). -/
private noncomputable def P_b3_34_3 (a S : ℝ) : ℝ :=
    -30625 * a ^ (6 : ℕ) * S ^ (4 : ℕ) + 360150 * a ^ (6 : ℕ) * S ^ (3 : ℕ)
    + 763175 * a ^ (6 : ℕ) * S ^ (2 : ℕ) - 1440600 * a ^ (6 : ℕ) * S - 490000 * a ^ (6 : ℕ)
    + 52850 * a ^ (5 : ℕ) * S ^ (4 : ℕ) - 308700 * a ^ (5 : ℕ) * S ^ (3 : ℕ)
    - 1285270 * a ^ (5 : ℕ) * S ^ (2 : ℕ) + 1234800 * a ^ (5 : ℕ) * S + 845600 * a ^ (5 : ℕ)
    + 148699 * a ^ (4 : ℕ) * S ^ (4 : ℕ) - 638666 * a ^ (4 : ℕ) * S ^ (3 : ℕ)
    + 881279 * a ^ (4 : ℕ) * S ^ (2 : ℕ) + 202664 * a ^ (4 : ℕ) * S - 756816 * a ^ (4 : ℕ)
    - 172480 * a ^ (3 : ℕ) * S ^ (4 : ℕ) + 689920 * a ^ (3 : ℕ) * S ^ (3 : ℕ)
    - 591360 * a ^ (3 : ℕ) * S ^ (2 : ℕ) - 394240 * a ^ (3 : ℕ) * S + 394240 * a ^ (3 : ℕ)
    + 16240 * a ^ (2 : ℕ) * S ^ (4 : ℕ) - 45360 * a ^ (2 : ℕ) * S ^ (3 : ℕ)
    - 45120 * a ^ (2 : ℕ) * S ^ (2 : ℕ) + 205120 * a ^ (2 : ℕ) * S - 126720 * a ^ (2 : ℕ)
    + 1400 * a * S ^ (4 : ℕ) - 11200 * a * S ^ (3 : ℕ) + 33600 * a * S ^ (2 : ℕ) - 44800 * a * S
    + 22400 * a - 100 * S ^ (4 : ℕ) + 800 * S ^ (3 : ℕ) - 2400 * S ^ (2 : ℕ) + 3200 * S - 1600

private theorem P_b3_34_3_pos {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < P_b3_34_3 a S := by
  let left := S - 3
  let right := 19 - 6 * S
  let shape := 10 * a - 11
  have hleft : 0 ≤ left := by dsimp only [left]; linarith only [hS]
  have hright : 0 ≤ right := by dsimp only [right]; linarith only [hS2]
  have hshape : 0 ≤ shape := by dsimp only [shape]; linarith only [ha]
  have e : 40000 * P_b3_34_3 a S =
      28141650600 + 32 * right ^ (4 : ℕ) + 155555393272 * left * right ^ (3 : ℕ)
        + 2897963846591 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 17997134264238 * left ^ (3 : ℕ) * right
        + 37257675658383 * left ^ (4 : ℕ)
      + (70714821792 * right ^ (4 : ℕ) + 1838452661776 * left * right ^ (3 : ℕ)
        + 17890642835618 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 77247381975844 * left ^ (3 : ℕ) * right + 124881690299154 * left ^ (4 : ℕ)) * shape
      + (28406299096 * right ^ (4 : ℕ) + 724704415816 * left * right ^ (3 : ℕ)
        + 6927605376961 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 29409464025426 * left ^ (3 : ℕ) * right
        + 46784803759121 * left ^ (4 : ℕ)) * shape ^ (2 : ℕ)
      + (4940771264 * right ^ (4 : ℕ) + 124946510304 * left * right ^ (3 : ℕ)
        + 1184157070844 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 4984784278584 * left ^ (3 : ℕ) * right
        + 7864270030364 * left ^ (4 : ℕ)) * shape ^ (3 : ℕ)
      + (441955256 * right ^ (4 : ℕ) + 11117556296 * left * right ^ (3 : ℕ)
        + 104810383681 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 438889075666 * left ^ (3 : ℕ) * right
        + 688778323761 * left ^ (4 : ℕ)) * shape ^ (4 : ℕ)
      + (20123936 * right ^ (4 : ℕ) + 504558096 * left * right ^ (3 : ℕ)
        + 4740997730 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 19786889892 * left ^ (3 : ℕ) * right
        + 30949289042 * left ^ (4 : ℕ)) * shape ^ (5 : ℕ)
      + (372008 * right ^ (4 : ℕ) + 9310392 * left * right ^ (3 : ℕ)
        + 87327359 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 363820590 * left ^ (3 : ℕ) * right
        + 568059695 * left ^ (4 : ℕ)) * shape ^ (6 : ℕ) := by
    dsimp only [left, right, shape]
    unfold P_b3_34_3
    ring
  have : 0 < 40000 * P_b3_34_3 a S := by
    rw [e]
    clear e
    positivity
  exact pos_of_mul_pos_right this (by norm_num)

/-- Corner discriminant `b3_34_3`: `P_b3_34_3` is the cleared discriminant. -/
private theorem disc_b3_34_3 {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < disc3 a S (3 / 4) 3 := by
  have ha0 : 0 < a := by linarith
  have hk : 0 < 5 * a - 1 := by linarith
  have hS0 : 0 < S := by linarith
  have key : disc3 a S (3 / 4) 3 * (S ^ 2 * a ^ 4 * (5 * a - 1) ^ 2) =
      1 / 470596 * P_b3_34_3 a S := by
    unfold disc3 qDisc t3c0 t3c1 t3c2 dspfcK dspfcH dspfcB dspfcA P_b3_34_3
    field_simp
    ring
  have h : 0 < 1 / 470596 * P_b3_34_3 a S := mul_pos (by norm_num) (P_b3_34_3_pos ha hS hS2)
  rw [← key] at h
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h

/-- The corner polynomial `b3_34_a` (`B_3` at `u = 3/4`, `p = a/(a + 2)`). -/
private noncomputable def P_b3_34_a (a S : ℝ) : ℝ :=
    -30625 * a ^ (8 : ℕ) * S ^ (4 : ℕ) + 360150 * a ^ (8 : ℕ) * S ^ (3 : ℕ)
    + 763175 * a ^ (8 : ℕ) * S ^ (2 : ℕ) - 1440600 * a ^ (8 : ℕ) * S - 490000 * a ^ (8 : ℕ)
    - 39550 * a ^ (7 : ℕ) * S ^ (4 : ℕ) + 185220 * a ^ (7 : ℕ) * S ^ (3 : ℕ)
    - 485590 * a ^ (7 : ℕ) * S ^ (2 : ℕ) - 740880 * a ^ (7 : ℕ) * S - 632800 * a ^ (7 : ℕ)
    + 251131 * a ^ (6 : ℕ) * S ^ (4 : ℕ) - 1231370 * a ^ (6 : ℕ) * S ^ (3 : ℕ)
    - 1863169 * a ^ (6 : ℕ) * S ^ (2 : ℕ) + 2573480 * a ^ (6 : ℕ) * S + 882096 * a ^ (6 : ℕ)
    + 322304 * a ^ (5 : ℕ) * S ^ (4 : ℕ) - 951776 * a ^ (5 : ℕ) * S ^ (3 : ℕ)
    + 3345216 * a ^ (5 : ℕ) * S ^ (2 : ℕ) + 205184 * a ^ (5 : ℕ) * S + 354304 * a ^ (5 : ℕ)
    - 411632 * a ^ (4 : ℕ) * S ^ (4 : ℕ) + 1387344 * a ^ (4 : ℕ) * S ^ (3 : ℕ)
    - 1773120 * a ^ (4 : ℕ) * S ^ (2 : ℕ) - 613568 * a ^ (4 : ℕ) * S - 423168 * a ^ (4 : ℕ)
    - 351736 * a ^ (3 : ℕ) * S ^ (4 : ℕ) + 1441664 * a ^ (3 : ℕ) * S ^ (3 : ℕ)
    - 1384512 * a ^ (3 : ℕ) * S ^ (2 : ℕ) - 506368 * a ^ (3 : ℕ) * S + 645248 * a ^ (3 : ℕ)
    + 272348 * a ^ (2 : ℕ) * S ^ (4 : ℕ) - 1114336 * a ^ (2 : ℕ) * S ^ (3 : ℕ)
    + 1062048 * a ^ (2 : ℕ) * S ^ (2 : ℕ) + 408704 * a ^ (2 : ℕ) * S - 508480 * a ^ (2 : ℕ)
    + 8928 * a * S ^ (4 : ℕ) - 71424 * a * S ^ (3 : ℕ) + 214272 * a * S ^ (2 : ℕ) - 285696 * a * S
    + 142848 * a - 5184 * S ^ (4 : ℕ) + 41472 * S ^ (3 : ℕ) - 124416 * S ^ (2 : ℕ) + 165888 * S
    - 82944

private theorem P_b3_34_a_pos {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < P_b3_34_a a S := by
  let left := S - 3
  let right := 19 - 6 * S
  let shape := 10 * a - 11
  have hleft : 0 ≤ left := by dsimp only [left]; linarith only [hS]
  have hright : 0 ≤ right := by dsimp only [right]; linarith only [hS2]
  have hshape : 0 ≤ shape := by dsimp only [shape]; linarith only [ha]
  have e : 4000000 * P_b3_34_a a S =
      3798344172000 + 2888 * right ^ (4 : ℕ) + 24882304689976 * left * right ^ (3 : ℕ)
        + 464488399031687 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 2890565611749630 * left ^ (3 : ℕ) * right + 5996727496187895 * left ^ (4 : ℕ)
      + (9550604862320 * right ^ (4 : ℕ) + 258493057249952 * left * right ^ (3 : ℕ)
        + 2607725562548476 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 11631434230796728 * left ^ (3 : ℕ) * right + 19367784793919148 * left ^ (4 : ℕ)) * shape
      + (4972658059200 * right ^ (4 : ℕ) + 130956048068448 * left * right ^ (3 : ℕ)
        + 1289423684790308 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 5627607260617288 * left ^ (3 : ℕ) * right
        + 9188455310431748 * left ^ (4 : ℕ)) * shape ^ (2 : ℕ)
      + (1262768252688 * right ^ (4 : ℕ) + 32655069756512 * left * right ^ (3 : ℕ)
        + 316108711541204 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 1357784069171560 * left ^ (3 : ℕ) * right
        + 2183752744923940 * left ^ (4 : ℕ)) * shape ^ (3 : ℕ)
      + (190755372080 * right ^ (4 : ℕ) + 4865741589840 * left * right ^ (3 : ℕ)
        + 46485442225570 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 197150095671460 * left ^ (3 : ℕ) * right
        + 313206250284610 * left ^ (4 : ℕ)) * shape ^ (4 : ℕ)
      + (17907181968 * right ^ (4 : ℕ) + 452573853536 * left * right ^ (3 : ℕ)
        + 4285066650212 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 18014899937800 * left ^ (3 : ℕ) * right
        + 28375192437940 * left ^ (4 : ℕ)) * shape ^ (5 : ℕ)
      + (1008884160 * right ^ (4 : ℕ) + 25359105632 * left * right ^ (3 : ℕ)
        + 238836569396 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 998928558568 * left ^ (3 : ℕ) * right
        + 1565503434388 * left ^ (4 : ℕ)) * shape ^ (6 : ℕ)
      + (30565360 * right ^ (4 : ℕ) + 766032288 * left * right ^ (3 : ℕ)
        + 7194356428 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 30009119448 * left ^ (3 : ℕ) * right
        + 46908029308 * left ^ (4 : ℕ)) * shape ^ (7 : ℕ)
      + (372008 * right ^ (4 : ℕ) + 9310392 * left * right ^ (3 : ℕ)
        + 87327359 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 363820590 * left ^ (3 : ℕ) * right
        + 568059695 * left ^ (4 : ℕ)) * shape ^ (8 : ℕ) := by
    dsimp only [left, right, shape]
    unfold P_b3_34_a
    ring
  have : 0 < 4000000 * P_b3_34_a a S := by
    rw [e]
    clear e
    positivity
  exact pos_of_mul_pos_right this (by norm_num)

/-- Corner discriminant `b3_34_a`: `P_b3_34_a` is the cleared discriminant. -/
private theorem disc_b3_34_a {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < disc3 a S (3 / 4) (1 + 2 / a) := by
  have ha0 : 0 < a := by linarith
  have hk : 0 < 5 * a - 1 := by linarith
  have hS0 : 0 < S := by linarith
  have key : disc3 a S (3 / 4) (1 + 2 / a) * (S ^ 2 * a ^ 6 * (5 * a - 1) ^ 2) =
      1 / 470596 * P_b3_34_a a S := by
    unfold disc3 qDisc t3c0 t3c1 t3c2 dspfcK dspfcH dspfcB dspfcA P_b3_34_a
    field_simp
    ring
  have h : 0 < 1 / 470596 * P_b3_34_a a S := mul_pos (by norm_num) (P_b3_34_a_pos ha hS hS2)
  rw [← key] at h
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h

/-- The corner polynomial `b3_19_3` (`B_3` at `u = 19/25`, `p = 1/3`). -/
private noncomputable def P_b3_19_3 (a S : ℝ) : ℝ :=
    -1102500 * a ^ (6 : ℕ) * S ^ (4 : ℕ) + 13685700 * a ^ (6 : ℕ) * S ^ (3 : ℕ)
    + 29413475 * a ^ (6 : ℕ) * S ^ (2 : ℕ) - 57023750 * a ^ (6 : ℕ) * S - 19140625 * a ^ (6 : ℕ)
    + 1902600 * a ^ (5 : ℕ) * S ^ (4 : ℕ) - 11730600 * a ^ (5 : ℕ) * S ^ (3 : ℕ)
    - 49880390 * a ^ (5 : ℕ) * S ^ (2 : ℕ) + 48877500 * a ^ (5 : ℕ) * S + 33031250 * a ^ (5 : ℕ)
    + 5647164 * a ^ (4 : ℕ) * S ^ (4 : ℕ) - 25151308 * a ^ (4 : ℕ) * S ^ (3 : ℕ)
    + 34492539 * a ^ (4 : ℕ) * S ^ (2 : ℕ) + 7817950 * a ^ (4 : ℕ) * S - 29563125 * a ^ (4 : ℕ)
    - 6504960 * a ^ (3 : ℕ) * S ^ (4 : ℕ) + 27104000 * a ^ (3 : ℕ) * S ^ (3 : ℕ)
    - 23408000 * a ^ (3 : ℕ) * S ^ (2 : ℕ) - 15400000 * a ^ (3 : ℕ) * S + 15400000 * a ^ (3 : ℕ)
    + 620880 * a ^ (2 : ℕ) * S ^ (4 : ℕ) - 1852000 * a ^ (2 : ℕ) * S ^ (3 : ℕ)
    - 1663500 * a ^ (2 : ℕ) * S ^ (2 : ℕ) + 8012500 * a ^ (2 : ℕ) * S - 4950000 * a ^ (2 : ℕ)
    + 50400 * a * S ^ (4 : ℕ) - 420000 * a * S ^ (3 : ℕ) + 1295000 * a * S ^ (2 : ℕ)
    - 1750000 * a * S + 875000 * a - 3600 * S ^ (4 : ℕ) + 30000 * S ^ (3 : ℕ) - 92500 * S ^ (2 : ℕ)
    + 125000 * S - 62500

private theorem P_b3_19_3_pos {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < P_b3_19_3 a S := by
  let left := S - 3
  let right := 19 - 6 * S
  let shape := 10 * a - 11
  have hleft : 0 ≤ left := by dsimp only [left]; linarith only [hS]
  have hright : 0 ≤ right := by dsimp only [right]; linarith only [hS2]
  have hshape : 0 ≤ shape := by dsimp only [shape]; linarith only [ha]
  have e : 40000 * P_b3_19_3 a S =
      422892225800 + 24 * right ^ (4 : ℕ) + 5436448482040 * left * right ^ (3 : ℕ)
        + 101460770859303 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 631201597945640 * left ^ (3 : ℕ) * right + 1308955669875504 * left ^ (4 : ℕ)
      + (2332779184896 * right ^ (4 : ℕ) + 61090005944144 * left * right ^ (3 : ℕ)
        + 598437203200930 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 2599607327965680 * left ^ (3 : ℕ) * right + 4226108686038432 * left ^ (4 : ℕ)) * shape
      + (1010310843616 * right ^ (4 : ℕ) + 25833188720344 * left * right ^ (3 : ℕ)
        + 247468882298633 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 1052672608517528 * left ^ (3 : ℕ) * right
        + 1677770304212304 * left ^ (4 : ℕ)) * shape ^ (2 : ℕ)
      + (181764306944 * right ^ (4 : ℕ) + 4601734566176 * left * right ^ (3 : ℕ)
        + 43658369110972 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 183968777263392 * left ^ (3 : ℕ) * right
        + 290519980698816 * left ^ (4 : ℕ)) * shape ^ (3 : ℕ)
      + (16582106336 * right ^ (4 : ℕ) + 417451385704 * left * right ^ (3 : ℕ)
        + 3938437959673 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 16503893490008 * left ^ (3 : ℕ) * right
        + 25918668296784 * left ^ (4 : ℕ)) * shape ^ (4 : ℕ)
      + (763712768 * right ^ (4 : ℕ) + 19160984976 * left * right ^ (3 : ℕ)
        + 180160336930 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 752391140592 * left ^ (3 : ℕ) * right
        + 1177573572000 * left ^ (4 : ℕ)) * shape ^ (5 : ℕ)
      + (14188832 * right ^ (4 : ℕ) + 355328008 * left * right ^ (3 : ℕ)
        + 3334838423 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 13901805288 * left ^ (3 : ℕ) * right
        + 21718727856 * left ^ (4 : ℕ)) * shape ^ (6 : ℕ) := by
    dsimp only [left, right, shape]
    unfold P_b3_19_3
    ring
  have : 0 < 40000 * P_b3_19_3 a S := by
    rw [e]
    clear e
    positivity
  exact pos_of_mul_pos_right this (by norm_num)

/-- Corner discriminant `b3_19_3`: `P_b3_19_3` is the cleared discriminant. -/
private theorem disc_b3_19_3 {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < disc3 a S (19 / 25) 3 := by
  have ha0 : 0 < a := by linarith
  have hk : 0 < 5 * a - 1 := by linarith
  have hS0 : 0 < S := by linarith
  have key : disc3 a S (19 / 25) 3 * (S ^ 2 * a ^ 4 * (5 * a - 1) ^ 2) =
      4 / 73530625 * P_b3_19_3 a S := by
    unfold disc3 qDisc t3c0 t3c1 t3c2 dspfcK dspfcH dspfcB dspfcA P_b3_19_3
    field_simp
    ring
  have h : 0 < 4 / 73530625 * P_b3_19_3 a S := mul_pos (by norm_num) (P_b3_19_3_pos ha hS hS2)
  rw [← key] at h
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h

/-- The corner polynomial `b3_19_a` (`B_3` at `u = 19/25`, `p = a/(a + 2)`). -/
private noncomputable def P_b3_19_a (a S : ℝ) : ℝ :=
    -1102500 * a ^ (8 : ℕ) * S ^ (4 : ℕ) + 13685700 * a ^ (8 : ℕ) * S ^ (3 : ℕ)
    + 29413475 * a ^ (8 : ℕ) * S ^ (2 : ℕ) - 57023750 * a ^ (8 : ℕ) * S - 19140625 * a ^ (8 : ℕ)
    - 1423800 * a ^ (7 : ℕ) * S ^ (4 : ℕ) + 7038360 * a ^ (7 : ℕ) * S ^ (3 : ℕ)
    - 19766390 * a ^ (7 : ℕ) * S ^ (2 : ℕ) - 29326500 * a ^ (7 : ℕ) * S - 24718750 * a ^ (7 : ℕ)
    + 9334716 * a ^ (6 : ℕ) * S ^ (4 : ℕ) - 47674060 * a ^ (6 : ℕ) * S ^ (3 : ℕ)
    - 72434661 * a ^ (6 : ℕ) * S ^ (2 : ℕ) + 101662750 * a ^ (6 : ℕ) * S + 34456875 * a ^ (6 : ℕ)
    + 12053184 * a ^ (5 : ℕ) * S ^ (4 : ℕ) - 37518208 * a ^ (5 : ℕ) * S ^ (3 : ℕ)
    + 133409200 * a ^ (5 : ℕ) * S ^ (2 : ℕ) + 7809200 * a ^ (5 : ℕ) * S + 13840000 * a ^ (5 : ℕ)
    - 15396528 * a ^ (4 : ℕ) * S ^ (4 : ℕ) + 54432800 * a ^ (4 : ℕ) * S ^ (3 : ℕ)
    - 71225100 * a ^ (4 : ℕ) * S ^ (2 : ℕ) - 23967500 * a ^ (4 : ℕ) * S - 16530000 * a ^ (4 : ℕ)
    - 13250592 * a ^ (3 : ℕ) * S ^ (4 : ℕ) + 56512800 * a ^ (3 : ℕ) * S ^ (3 : ℕ)
    - 54586600 * a ^ (3 : ℕ) * S ^ (2 : ℕ) - 19780000 * a ^ (3 : ℕ) * S + 25205000 * a ^ (3 : ℕ)
    + 10260720 * a ^ (2 : ℕ) * S ^ (4 : ℕ) - 43688400 * a ^ (2 : ℕ) * S ^ (3 : ℕ)
    + 41883500 * a ^ (2 : ℕ) * S ^ (2 : ℕ) + 15965000 * a ^ (2 : ℕ) * S - 19862500 * a ^ (2 : ℕ)
    + 321408 * a * S ^ (4 : ℕ) - 2678400 * a * S ^ (3 : ℕ) + 8258400 * a * S ^ (2 : ℕ)
    - 11160000 * a * S + 5580000 * a - 186624 * S ^ (4 : ℕ) + 1555200 * S ^ (3 : ℕ)
    - 4795200 * S ^ (2 : ℕ) + 6480000 * S - 3240000

private theorem P_b3_19_a_pos {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < P_b3_19_a a S := by
  let left := S - 3
  let right := 19 - 6 * S
  let shape := 10 * a - 11
  have hleft : 0 ≤ left := by dsimp only [left]; linarith only [hS]
  have hright : 0 ≤ right := by dsimp only [right]; linarith only [hS2]
  have hshape : 0 ≤ shape := by dsimp only [shape]; linarith only [ha]
  have e : 4000000 * P_b3_19_a a S =
      36989762720000 + 3744 * right ^ (4 : ℕ) + 862443500922616 * left * right ^ (3 : ℕ)
        + 16132665791768847 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 100597720879521512 * left ^ (3 : ℕ) * right + 209111011781918256 * left ^ (4 : ℕ)
      + (262652033951552 * right ^ (4 : ℕ) + 7336782336012960 * left * right ^ (3 : ℕ)
        + 75982370320987468 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 346506695459531744 * left ^ (3 : ℕ) * right + 588037356722248128 * left ^ (4 : ℕ)) * shape
      + (155725920712320 * right ^ (4 : ℕ) + 4154093114600752 * left * right ^ (3 : ℕ)
        + 41370215513354484 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 182400392118071200 * left ^ (3 : ℕ) * right
        + 300542607546366528 * left ^ (4 : ℕ)) * shape ^ (2 : ℕ)
      + (42822509971392 * right ^ (4 : ℕ) + 1113874095283328 * left * right ^ (3 : ℕ)
        + 10840392744351268 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 46792396323791648 * left ^ (3 : ℕ) * right
        + 75599634584252736 * left ^ (4 : ℕ)) * shape ^ (3 : ℕ)
      + (6834679035200 * right ^ (4 : ℕ) + 174828217109440 * left * right ^ (3 : ℕ)
        + 1674647307114370 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 7119965045593840 * left ^ (3 : ℕ) * right
        + 11337654484041120 * left ^ (4 : ℕ)) * shape ^ (4 : ℕ)
      + (663502674624 * right ^ (4 : ℕ) + 16795724944416 * left * right ^ (3 : ℕ)
        + 159268585112532 * left ^ (2 : ℕ) * right ^ (2 : ℕ)
        + 670563456084512 * left ^ (3 : ℕ) * right
        + 1057687006441536 * left ^ (4 : ℕ)) * shape ^ (5 : ℕ)
      + (38048199552 * right ^ (4 : ℕ) + 957398677520 * left * right ^ (3 : ℕ)
        + 9026359655908 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 37790912783264 * left ^ (3 : ℕ) * right
        + 59284020886848 * left ^ (4 : ℕ)) * shape ^ (6 : ℕ)
      + (1162262080 * right ^ (4 : ℕ) + 29151677632 * left * right ^ (3 : ℕ)
        + 273995800764 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 1143760447200 * left ^ (3 : ℕ) * right
        + 1789180118208 * left ^ (4 : ℕ)) * shape ^ (7 : ℕ)
      + (14188832 * right ^ (4 : ℕ) + 355328008 * left * right ^ (3 : ℕ)
        + 3334838423 * left ^ (2 : ℕ) * right ^ (2 : ℕ) + 13901805288 * left ^ (3 : ℕ) * right
        + 21718727856 * left ^ (4 : ℕ)) * shape ^ (8 : ℕ) := by
    dsimp only [left, right, shape]
    unfold P_b3_19_a
    ring
  have : 0 < 4000000 * P_b3_19_a a S := by
    rw [e]
    clear e
    positivity
  exact pos_of_mul_pos_right this (by norm_num)

/-- Corner discriminant `b3_19_a`: `P_b3_19_a` is the cleared discriminant. -/
private theorem disc_b3_19_a {a S : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6) :
    0 < disc3 a S (19 / 25) (1 + 2 / a) := by
  have ha0 : 0 < a := by linarith
  have hk : 0 < 5 * a - 1 := by linarith
  have hS0 : 0 < S := by linarith
  have key : disc3 a S (19 / 25) (1 + 2 / a) * (S ^ 2 * a ^ 6 * (5 * a - 1) ^ 2) =
      4 / 73530625 * P_b3_19_a a S := by
    unfold disc3 qDisc t3c0 t3c1 t3c2 dspfcK dspfcH dspfcB dspfcA P_b3_19_a
    field_simp
    ring
  have h : 0 < 4 / 73530625 * P_b3_19_a a S := mul_pos (by norm_num) (P_b3_19_a_pos ha hS hS2)
  rw [← key] at h
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h

/-! ### The quadratic in `Δ` and the corner reduction -/

/-- A convex quadratic in `Δ` with negative discriminant is positive for every real `Δ`. -/
private theorem qB_pos {c0 c1 c2 c3 a S u Δ : ℝ} (h2 : 0 < c2 * u)
    (hd : 0 < qDisc c0 c1 c2 c3 a S u) : 0 < qB c0 c1 c2 c3 a S u Δ := by
  have e : 4 * (c2 * u) * qB c0 c1 c2 c3 a S u Δ =
      (2 * (c2 * u) * Δ + (-c1 * dspfcH S u - c2 * dspfcK a S u + 2 * u * c3)) ^ 2 +
        qDisc c0 c1 c2 c3 a S u := by
    unfold qB qDisc; ring
  have h : 0 < 4 * (c2 * u) * qB c0 c1 c2 c3 a S u Δ := by
    rw [e]; positivity
  exact pos_of_mul_pos_right h (by positivity)

/-- A positive combination of two positive values. -/
private theorem comb_pos {p s A B X : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hps : 0 < p + s)
    (hA : 0 < A) (hB : 0 < B) (h : (p + s) * X = p * A + s * B) : 0 < X := by
  have h1 : 0 < p * A + s * B := by
    rcases hp.lt_or_eq with hp' | hp'
    · have := mul_pos hp' hA
      have := mul_nonneg hs hB.le
      linarith
    · subst hp'
      have hs' : 0 < s := by linarith
      have := mul_pos hs' hB
      linarith
  rw [← h] at h1
  exact pos_of_mul_pos_right h1 hps.le

/-- **Bilinear corner reduction**: a function affine in each of `u`, `v` that is positive at
the four corners of a rectangle is positive on it. -/
private theorem bilin_pos {f : ℝ → ℝ → ℝ} {u₁ u₂ v₁ v₂ u v : ℝ} (hu₁ : u₁ ≤ u) (hu₂ : u ≤ u₂)
    (hv₁ : v₁ ≤ v) (hv₂ : v ≤ v₂) (hu12 : u₁ < u₂) (hv12 : v₁ < v₂)
    (hau : (u₂ - u₁) * f u v = (u₂ - u) * f u₁ v + (u - u₁) * f u₂ v)
    (hav₁ : (v₂ - v₁) * f u₁ v = (v₂ - v) * f u₁ v₁ + (v - v₁) * f u₁ v₂)
    (hav₂ : (v₂ - v₁) * f u₂ v = (v₂ - v) * f u₂ v₁ + (v - v₁) * f u₂ v₂)
    (h11 : 0 < f u₁ v₁) (h12 : 0 < f u₁ v₂) (h21 : 0 < f u₂ v₁) (h22 : 0 < f u₂ v₂) :
    0 < f u v := by
  have e₁ : v₂ - v₁ = (v₂ - v) + (v - v₁) := by ring
  have e₂ : u₂ - u₁ = (u₂ - u) + (u - u₁) := by ring
  have g₁ : 0 < f u₁ v :=
    comb_pos (by linarith) (by linarith) (by linarith) h11 h12 (e₁ ▸ hav₁)
  have g₂ : 0 < f u₂ v :=
    comb_pos (by linarith) (by linarith) (by linarith) h21 h22 (e₁ ▸ hav₂)
  exact comb_pos (by linarith) (by linarith) (by linarith) g₁ g₂ (e₂ ▸ hau)

/-- **`B₂ > 0`** on `a ≥ 11/10`, `3 ≤ S ≤ 19/6`, `3/4 ≤ u ≤ 19/25`, `1 + 2/a ≤ v ≤ 3`, every `Δ`. -/
private theorem B2_pos {a S u v Δ : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6)
    (hu : 3 / 4 ≤ u) (hu' : u ≤ 19 / 25) (hv : 1 + 2 / a ≤ v) (hv' : v ≤ 3) :
    0 < qB (t2c0 a v) (t2c1 a v) (t2c2 a) (-2 / 21) a S u Δ := by
  have ha0 : 0 < a := by linarith
  have hk : 0 < 5 * a - 1 := by linarith
  have hc2 : 0 < t2c2 a := by unfold t2c2; positivity
  have hv12 : 1 + 2 / a < 3 := by
    have : 2 / a < 2 := by rw [div_lt_iff₀ ha0]; linarith
    linarith
  refine bilin_pos (f := fun u v => qB (t2c0 a v) (t2c1 a v) (t2c2 a) (-2 / 21) a S u Δ)
    hu hu' hv hv' (by norm_num) hv12 ?_ ?_ ?_
    (qB_pos (by positivity) (disc_b2_34_a ha hS hS2))
    (qB_pos (by positivity) (disc_b2_34_3 ha hS hS2))
    (qB_pos (by positivity) (disc_b2_19_a ha hS hS2))
    (qB_pos (by positivity) (disc_b2_19_3 ha hS hS2))
  all_goals (unfold qB t2c0 t2c1 dspfcK dspfcH; ring)

/-- **`B₃ > 0`** on the same domain. -/
private theorem B3_pos {a S u v Δ : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6)
    (hu : 3 / 4 ≤ u) (hu' : u ≤ 19 / 25) (hv : 1 + 2 / a ≤ v) (hv' : v ≤ 3) :
    0 < qB (t3c0 a v) (t3c1 a v) (t3c2 a v) (-1 / 7) a S u Δ := by
  have ha0 : 0 < a := by linarith
  have hk : 9 / 2 ≤ 5 * a - 1 := by linarith
  have hc2 : ∀ w, w ≤ 3 → 0 < t3c2 a w := by
    intro w hw
    unfold t3c2
    have hk0 : 0 < 5 * a - 1 := by linarith
    have e : (4 + 32 / (5 * a - 1)) / 49 - 72 / 343 * (w / (5 * a - 1)) =
        (28 * (5 * a - 1) + 224 - 72 * w) / (343 * (5 * a - 1)) := by
      field_simp; ring
    rw [e]
    apply div_pos _ (by positivity)
    linarith
  have hv12 : 1 + 2 / a < 3 := by
    have : 2 / a < 2 := by rw [div_lt_iff₀ ha0]; linarith
    linarith
  have hva : 1 + 2 / a ≤ 3 := hv12.le
  refine bilin_pos (f := fun u v => qB (t3c0 a v) (t3c1 a v) (t3c2 a v) (-1 / 7) a S u Δ)
    hu hu' hv hv' (by norm_num) hv12 ?_ ?_ ?_
    (qB_pos (mul_pos (hc2 _ hva) (by norm_num)) (disc_b3_34_a ha hS hS2))
    (qB_pos (mul_pos (hc2 _ le_rfl) (by norm_num)) (disc_b3_34_3 ha hS hS2))
    (qB_pos (mul_pos (hc2 _ hva) (by norm_num)) (disc_b3_19_a ha hS hS2))
    (qB_pos (mul_pos (hc2 _ le_rfl) (by norm_num)) (disc_b3_19_3 ha hS hS2))
  all_goals (unfold qB t3c0 t3c1 t3c2 dspfcK dspfcH; ring)

/-- **`B₁ > 0`** (from `K₁ < 21`). -/
private theorem B1_pos {a S u v Δ : ℝ} (ha : 11 / 10 ≤ a) (hS : 3 ≤ S) (hS2 : S ≤ 19 / 6)
    (hu' : u ≤ 19 / 25) (hv' : v ≤ 3) (hΔ : 0 < Δ) (hΔ3 : Δ < 3) :
    0 < 1 + -((2 + 16 / (5 * a - 1)) * (dspfcB a S - Δ * dspfcH S u) + 1 +
      (2 * u * Δ - dspfcK a S u) + 6 * v / (5 * a - 1)) / 21 := by
  have ha0 : 0 < a := by linarith
  have hk : 9 / 2 ≤ 5 * a - 1 := by linarith
  have hk0 : 0 < 5 * a - 1 := by linarith
  have hS0 : 0 < S := by linarith
  set b := 1 / a ^ 2 with hb
  set H := dspfcH S u with hH
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 100 / 121 := by
    rw [hb, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (11 / 10) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha 2
    linarith
  have he : 0 ≤ 1 - b := by linarith
  have hiS : 1 / S ≤ 1 / 3 := by rw [div_le_div_iff₀ hS0 (by norm_num)]; linarith
  have hH0 : 29 / 75 ≤ H := by
    have : 3 * (6 / 25) ≤ S * (1 - u) :=
      mul_le_mul hS (by linarith) (by norm_num) hS0.le
    rw [hH]; unfold dspfcH; linarith
  have hHu : 2 * u - 2 * H ≤ 56 / 75 := by
    have : 0 ≤ (19 / 25 - u) * (1 + S) := mul_nonneg (by linarith) (by linarith)
    rw [hH]; unfold dspfcH; linarith
  set M := 16 / (5 * a - 1) with hM
  have hM0 : 0 < M := by positivity
  have hM1 : M ≤ 32 / 9 := by rw [hM, div_le_iff₀ hk0]; linarith
  have i1 : 2 * M + 6 * v / (5 * a - 1) ≤ 100 / 9 := by
    have e : 2 * M + 6 * v / (5 * a - 1) = (32 + 6 * v) / (5 * a - 1) := by rw [hM]; ring
    rw [e, div_le_iff₀ hk0]; linarith
  have i2 : b * (M * (S - 2) - 3) ≤ 3100 / 3267 := by
    have hMS : M * (S - 2) ≤ 32 / 9 * (7 / 6) :=
      mul_le_mul hM1 (by linarith) (by linarith) (by norm_num)
    have : b * (M * (S - 2) - 3) ≤ b * (31 / 27) :=
      mul_le_mul_of_nonneg_left (by linarith) hb0.le
    have : b * (31 / 27) ≤ 100 / 121 * (31 / 27) :=
      mul_le_mul_of_nonneg_right hb1 (by norm_num)
    linarith
  have i3 : 0 ≤ (1 - b) * H := mul_nonneg he (by linarith)
  have i4 : Δ * (2 * u - (2 + M) * H) ≤ 56 / 25 := by
    have hMH : 0 ≤ M * H := mul_nonneg hM0.le (by linarith)
    have : 2 * u - (2 + M) * H ≤ 56 / 75 := by linarith
    have : Δ * (2 * u - (2 + M) * H) ≤ Δ * (56 / 75) := mul_le_mul_of_nonneg_left this hΔ.le
    linarith
  have e : (2 + M) * (dspfcB a S - Δ * H) + 1 + (2 * u * Δ - dspfcK a S u) +
      6 * v / (5 * a - 1) = 5 + (2 * M + 6 * v / (5 * a - 1)) + b * (M * (S - 2) - 3) -
      (1 - b) * H + Δ * (2 * u - (2 + M) * H) := by
    rw [hb, hH]; unfold dspfcB dspfcK; ring
  rw [e]
  linarith

/-! ### The τ = 2 face -/

/-- The cubic `q(G*₂)'(q) = 1 + c₁q + 2c₂q² + 3c₃q³` is positive on `(0, 1/7]` when its
Bernstein coefficients `B₁, B₂, B₃` are. -/
private theorem cubic_pos {c1 c2 c3 z : ℝ} (hz : 0 < z) (hz7 : z ≤ 1 / 7)
    (hB1 : 0 < 1 + c1 / 21) (hB2 : 0 < 1 + 2 * c1 / 21 + 2 * c2 / 147)
    (hB3 : 0 < 1 + c1 / 7 + 2 * c2 / 49 + 3 * c3 / 343) :
    0 < 1 + c1 * z + 2 * c2 * z ^ 2 + 3 * c3 * z ^ 3 := by
  have e : 1 + c1 * z + 2 * c2 * z ^ 2 + 3 * c3 * z ^ 3 =
      (1 - 7 * z) ^ 3 + 3 * (1 + c1 / 21) * (7 * z) * (1 - 7 * z) ^ 2 +
        3 * (1 + 2 * c1 / 21 + 2 * c2 / 147) * (7 * z) ^ 2 * (1 - 7 * z) +
        (1 + c1 / 7 + 2 * c2 / 49 + 3 * c3 / 343) * (7 * z) ^ 3 := by ring
  rw [e]
  have h7 : 0 ≤ 1 - 7 * z := by linarith
  positivity

/-- **The `τ = 2` continuation**: for `2 ≤ x ≤ 13/6`,
`11/10 ≤ α ≤ x ≤ β`, `1/3 ≤ r_A`, `3/4 ≤ u ≤ 19/25`, `0 < D < 3α²`,
`G*_2(q) = R*_2(q) + m(2q/r_A)(w_*(q) - 3/4)` is strictly increasing on `(0, 1/7]`.
The cubic `q(G*₂)'` is written in the Bernstein basis of `[0, 1/7]`; `B₂, B₃` are affine
in `u` and in `1/r_A` and convex quadratics in `Δ`, so their positivity reduces to a negative
`Δ`-discriminant at the four corners `u ∈ {3/4, 19/25}`, `r_A ∈ {1/3, α/(α + 2)}` (eight
two-variable polynomials, each with a positive Bernstein form in `S` on `[3, 19/6]`). -/
theorem dspf_tau2_cont {x be al u q₁ q₂ : ℝ} (hx : 2 ≤ x) (hx2 : x ≤ 13 / 6) (hal : 11 / 10 ≤ al)
    (hax : al ≤ x) (hxb : x ≤ be) (hrA : 1 / 3 ≤ ssRA al be) (hu : 3 / 4 ≤ u) (hu' : u ≤ 19 / 25)
    (hD : 0 < ssDg x be al) (hD3 : ssDg x be al < 3 * al ^ 2) (hq₁ : 0 < q₁) (hq : q₁ < q₂)
    (hq₂ : q₂ ≤ 1 / 7) :
    ssF x be al u q₁ 2 (log (2 * q₁ / ssRA al be))
        (4 * (4 - 3 * (2 * q₁ / ssRA al be)) / (5 * al - 1)) <
      ssF x be al u q₂ 2 (log (2 * q₂ / ssRA al be))
        (4 * (4 - 3 * (2 * q₂ / ssRA al be)) / (5 * al - 1)) := by
  have _hal2 : al ≤ 13 / 6 := hax.trans hx2
  have hal0 : 0 < al := by linarith
  have hbe0 : 0 < be := by linarith
  have hk0 : 0 < 5 * al - 1 := by linarith
  have hr0 : 0 < ssRA al be := by unfold ssRA; positivity
  -- the domain of the corner reduction
  have hv3 : 1 / ssRA al be ≤ 3 := by
    rw [div_le_iff₀ hr0]; linarith
  have hva : 1 + 2 / al ≤ 1 / ssRA al be := by
    have e : 1 / ssRA al be = 1 + be / al := by unfold ssRA; field_simp
    rw [e]
    have : 2 / al ≤ be / al := div_le_div_of_nonneg_right (by linarith) hal0.le
    linarith
  have hΔ : 0 < ssDg x be al / al ^ 2 := by positivity
  have hΔ3 : ssDg x be al / al ^ 2 < 3 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hS : 3 ≤ 1 + x := by linarith
  have hS2 : 1 + x ≤ 19 / 6 := by linarith
  -- the coefficients in the variables `B`, `A`, `H`, `K`, `Δ`
  have hA1 : ssA1 x be al u = dspfcB al (1 + x) - ssDg x be al / al ^ 2 * dspfcH (1 + x) u := by
    unfold ssA1 ssE0 dspfcB dspfcH; ring
  have hA2 : ssA2 x be al u = dspfcA al (1 + x) - ssDg x be al / al ^ 2 * dspfcK al (1 + x) u +
      u * (ssDg x be al / al ^ 2) ^ 2 := by
    unfold ssA2 ssE0 dspfcA dspfcK dspfcH; ring
  have hA3 : ssA3 x be al u = 2 * u * (ssDg x be al / al ^ 2) - dspfcK al (1 + x) u := by
    unfold ssA3 ssE0 dspfcK dspfcH; ring
  -- the cubic coefficients
  obtain ⟨c1, hc1⟩ : ∃ c, c = -((2 + 16 / (5 * al - 1)) * ssA1 x be al u + 1 + ssA3 x be al u +
      6 * (1 / ssRA al be) / (5 * al - 1)) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c, c = (2 + 16 / (5 * al - 1)) * ssA2 x be al u +
      24 * (1 / ssRA al be) / (5 * al - 1) * ssA1 x be al u := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c, c = -(24 * (1 / ssRA al be) / (5 * al - 1)) * ssA2 x be al u :=
    ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c, c = 1 / 2 + (u - 1) / ssRA al be + ssRA al be + 1 + ssE0 x u +
      4 / (5 * al - 1) := ⟨_, rfl⟩
  have hB1 : 0 < 1 + c1 / 21 := by
    rw [hc1, hA1, hA3]
    exact B1_pos hal hS hS2 hu' hv3 hΔ hΔ3
  have hB2 : 0 < 1 + 2 * c1 / 21 + 2 * c2 / 147 := by
    have := B2_pos (Δ := ssDg x be al / al ^ 2) hal hS hS2 hu hu' hva hv3
    convert this using 1
    rw [hc1, hc2, hA1, hA2, hA3]; unfold qB t2c0 t2c1 t2c2; ring
  have hB3 : 0 < 1 + c1 / 7 + 2 * c2 / 49 + 3 * c3 / 343 := by
    have := B3_pos (Δ := ssDg x be al / al ^ 2) hal hS hS2 hu hu' hva hv3
    convert this using 1
    rw [hc1, hc2, hc3, hA1, hA2, hA3]; unfold qB t3c0 t3c1 t3c2; ring
  -- the face value as a cubic plus a logarithm
  have hG : ∀ q, ssF x be al u q 2 (log (2 * q / ssRA al be))
      (4 * (4 - 3 * (2 * q / ssRA al be)) / (5 * al - 1)) =
      c0 + c1 * q + c2 * q ^ 2 + c3 * q ^ 3 + log (2 * q / ssRA al be) := by
    intro q
    rw [hc0, hc1, hc2, hc3]
    unfold ssF ssWs ssELs
    ring
  refine ss_lt_of_deriv (f := fun q => ssF x be al u q 2 (log (2 * q / ssRA al be))
      (4 * (4 - 3 * (2 * q / ssRA al be)) / (5 * al - 1)))
    (f' := fun z => c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 1 / z) hq ?_ ?_
  · intro z hz
    have hz0 : 0 < z := by linarith [hz.1]
    have hfun : (fun q => ssF x be al u q 2 (log (2 * q / ssRA al be))
        (4 * (4 - 3 * (2 * q / ssRA al be)) / (5 * al - 1))) =
        fun q => (c0 + c1 * q + c2 * q ^ 2 + c3 * q ^ 3) + log (2 * q / ssRA al be) :=
      funext hG
    rw [hfun]
    have hp : HasDerivAt (fun q => c0 + c1 * q + c2 * q ^ 2 + c3 * q ^ 3)
        (c1 + 2 * c2 * z + 3 * c3 * z ^ 2) z := by
      have := (((hasDerivAt_id z).const_mul c1).const_add c0).add
        (((hasDerivAt_pow 2 z).const_mul c2).add ((hasDerivAt_pow 3 z).const_mul c3))
      convert this using 1
      · funext q; simp only [Pi.add_apply, id]; ring
      · push_cast; ring
    have hl : HasDerivAt (fun q => log (2 * q / ssRA al be)) (1 / z) z := by
      have h2 : HasDerivAt (fun q => 2 * q / ssRA al be) (2 * 1 / ssRA al be) z :=
        ((hasDerivAt_id z).const_mul 2).div_const _
      have := h2.log (by positivity)
      convert this using 1
      field_simp
    exact hp.add hl
  · intro z hz
    have hz0 : 0 < z := by linarith [hz.1]
    have hz7 : z ≤ 1 / 7 := by linarith [hz.2]
    have hc := cubic_pos hz0 hz7 hB1 hB2 hB3
    have e : c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 1 / z =
        (1 + c1 * z + 2 * c2 * z ^ 2 + 3 * c3 * z ^ 3) / z := by
      field_simp; ring
    change 0 < c1 + 2 * c2 * z + 3 * c3 * z ^ 2 + 1 / z
    rw [e]; positivity

end SmoothedOctagon
