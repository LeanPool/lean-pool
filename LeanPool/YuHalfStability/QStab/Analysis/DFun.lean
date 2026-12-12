/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.QStab.Basic.Defs
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The scalar functions `D`, `φ`, `ω` (blueprint F3, A6)

Contracts: elementary properties of `D(t) = √(1 + √(1 - t²))`, the series bounds for `φ = 1 - D/√2`
((M) Lemma 7.1), and the quadratic minorant of `ω(t) = √(1 + √(1 - t))` ((M) Lemma 7.7) with the
numerical
constant `κ(1/16) ≤ 27/100` ((C) `scalar_checks.py`: `κ(1/16) < 0.262147831353`).

## Proof notes

* **Series bounds.** Instead of the binomial series we use the algebraic description of `w = φ(x)`:
  for `|x| ≤ 1` put `u = √(1 - x²)` and `v = D(x)/√2 = √((1+u)/2) = 1 - w`. Then `u = 2v² - 1` and
  `x² = 1 - u² = 4w(2-w)(1-w)² =: y(w)`, with `0 ≤ w ≤ 1 - 1/√2 < 3/10` (`phi_facts`).
  With `P(y) = c₁y + c₂y² + c₃y³` one has the polynomial identities
  `w - P(y(w)) = w⁴ R(w)` and `P(y(w)) + τ₃ y(w)³ - w = w³ (A(w) - 32√2 M(w))`, where
  `M = (2-w)³(1-w)⁶`, `A = (835/16) M - w R` and `τ₃ = 835/1024 - √2/2`. The lower bound is `R ≥ 0`
  on
  `[0, 3/10]`. For the upper bound, `A² - 2048 M² = (2(1-w)² - 1) Q(w)` with `2(1-w)² - 1 = u ≥ 0`,
  so
  `A ≥ 0` and `Q ≥ 0` on `[0, 3/10]` give `A ≥ 32√2 M`. The positivity of `R`, `A`, `Q` on `[0,
  3/10]`
  is certified by their Bernstein expansions (all coefficients positive), checked by `ring`.
* **Quadratic minorant.** With `a = √(1-μ)`, `b = √(1-t)`, `A = √(1+a) = ω(μ)`, `B = √(1+b) = ω(t)`:
  `4aA (ω(t) - [ω(μ) + ω'(μ)(t-μ) - κ(t-μ)²]) = (A - B)² F` with
  `F = 4κ aA (A+B)²(a+b)² - (3A² + 2AB + B² - 2)`, and `F ≥ 0` for `a ≥ 121/125` (which follows from
  `μ ≤ 1/16`) and
  `κ = 27/100` (`omega_key_poly`; at `t = 1` the condition `F ≥ 0` is exactly `κ(μ) ≤ κ`).
-/

@[expose] public section

namespace QStab

open Real

/-! ## `D` -/

theorem D_neg (t : ℝ) : Spec.D (-t) = Spec.D t := by
  simp only [Spec.D, neg_sq]

theorem D_abs (t : ℝ) : Spec.D |t| = Spec.D t := by
  simp only [Spec.D, sq_abs]

theorem D_zero : Spec.D 0 = Real.sqrt 2 := by
  norm_num [Spec.D]

theorem D_nonneg (t : ℝ) : 0 ≤ Spec.D t := by
  exact Real.sqrt_nonneg _

theorem D_le_sqrt_two (t : ℝ) : Spec.D t ≤ Real.sqrt 2 := by
  unfold Spec.D
  apply Real.sqrt_le_sqrt
  have : Real.sqrt (1 - t ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg t]
  linarith

/-- `D(t) < √2` for `0 < |t| ≤ 1`. -/
theorem D_lt_sqrt_two {t : ℝ} (h0 : 0 < |t|) (h1 : |t| ≤ 1) : Spec.D t < Real.sqrt 2 := by
  unfold Spec.D
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  have ht2' : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  apply Real.sqrt_lt_sqrt (by positivity)
  have : Real.sqrt (1 - t ^ 2) < 1 := by
    calc Real.sqrt (1 - t ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt ht2' (by linarith)
      _ = 1 := Real.sqrt_one
  linarith

/-- `D(t) = √((1+t)/2) + √((1-t)/2)` on `[-1, 1]`. -/
theorem D_eq_add_sqrt {t : ℝ} (h1 : |t| ≤ 1) :
    Spec.D t = Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2) := by
  obtain ⟨hl, hr⟩ := abs_le.mp h1
  have ha : 0 ≤ (1 + t) / 2 := by linarith
  have hb : 0 ≤ (1 - t) / 2 := by linarith
  have hA := Real.sq_sqrt ha
  have hB := Real.sq_sqrt hb
  have hP : Real.sqrt ((1 + t) / 2) * Real.sqrt ((1 - t) / 2) = Real.sqrt (1 - t ^ 2) / 2 := by
    rw [← Real.sqrt_mul ha, show (1 + t) / 2 * ((1 - t) / 2) = (1 - t ^ 2) / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  unfold Spec.D
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  linear_combination (-1 : ℝ) * hA + (-1 : ℝ) * hB + (-2 : ℝ) * hP

/-- `D` is strictly concave on `[-1, 1]`. -/
theorem D_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc (-1) 1) Spec.D := by
  -- `t ↦ √((1 + c t)/2)` is strictly concave on `[-1, 1]` for `c = ±1` (`√` composed with an
  -- injective affine map), and `D` is the sum of the two on `[-1, 1]`.
  have key : ∀ c : ℝ, (c = 1 ∨ c = -1) →
      StrictConcaveOn ℝ (Set.Icc (-1) 1) (fun t : ℝ => Real.sqrt ((1 + c * t) / 2)) := by
    intro c hc
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have hcx : 0 ≤ (1 + c * x) / 2 := by
      rcases hc with rfl | rfl <;> linarith [hx.1, hx.2]
    have hcy : 0 ≤ (1 + c * y) / 2 := by
      rcases hc with rfl | rfl <;> linarith [hy.1, hy.2]
    have hne : (1 + c * x) / 2 ≠ (1 + c * y) / 2 := by
      intro h
      apply hxy
      rcases hc with rfl | rfl <;> linarith
    have := Real.strictConcaveOn_sqrt.2 (Set.mem_Ici.2 hcx) (Set.mem_Ici.2 hcy) hne ha hb hab
    simp only [smul_eq_mul] at this ⊢
    have e : (1 + c * (a * x + b * y)) / 2 = a * ((1 + c * x) / 2) + b * ((1 + c * y) / 2) := by
      linear_combination (-1 / 2 : ℝ) * hab
    rw [e]
    exact this
  have h := (key 1 (Or.inl rfl)).add (key (-1) (Or.inr rfl))
  refine h.congr ?_
  intro t ht
  simp only [Pi.add_apply, one_mul, neg_one_mul, ← sub_eq_add_neg]
  exact (D_eq_add_sqrt (abs_le.mpr ⟨ht.1, ht.2⟩)).symm

/-- `D` is antitone on `[0, 1]`. -/
theorem D_antitoneOn : AntitoneOn Spec.D (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold Spec.D
  apply Real.sqrt_le_sqrt
  have : Real.sqrt (1 - b ^ 2) ≤ Real.sqrt (1 - a ^ 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (add_nonneg ha.1 hb.1)]
  linarith

/-- `D(x) = ω(x²)`. -/
theorem D_eq_omega_sq (x : ℝ) : Spec.D x = omega (x ^ 2) := by
  rfl

/-! ## Series bounds for `φ` ((M) Lemma 7.1) -/

/-- Algebraic description of `w = φ(x)` for `|x| ≤ 1`: `0 ≤ w ≤ 3/10`, `x² = 4w(2-w)(1-w)²`, and
`2(1-w)² - 1 = √(1 - x²) ≥ 0`. -/
private lemma phi_facts {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ phi x ∧ phi x ≤ 3 / 10 ∧ x ^ 2 = 4 * phi x * (2 - phi x) * (1 - phi x) ^ 2 ∧
      0 ≤ 2 * (1 - phi x) ^ 2 - 1 := by
  have hx2 : x ^ 2 ≤ 1 := by
    nlinarith [sq_abs x, abs_nonneg x]
  have hu0 : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
  have hu2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  have hu1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hv0 : 0 ≤ Spec.D x / Real.sqrt 2 := by unfold Spec.D; positivity
  have hv2 : (Spec.D x / Real.sqrt 2) ^ 2 = (1 + Real.sqrt (1 - x ^ 2)) / 2 := by
    rw [div_pow, hs2]
    unfold Spec.D
    rw [Real.sq_sqrt (by positivity)]
  have hphi : phi x = 1 - Spec.D x / Real.sqrt 2 := rfl
  rw [hphi]
  generalize Real.sqrt (1 - x ^ 2) = u at hu0 hu2 hu1 hv2
  generalize Spec.D x / Real.sqrt 2 = v at hv0 hv2
  have hv1 : v ≤ 1 := by nlinarith
  have hv7 : 7 / 10 ≤ v := by nlinarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have hu : u = 2 * v ^ 2 - 1 := by linarith
    subst hu
    linear_combination hu2
  · nlinarith

/-- `R(w) ≥ 0` on `[0, 3/10]`, where `w - P(y(w)) = w⁴ R(w)` (Bernstein expansion on `[0, 3/10]`).
-/
private lemma phi_R_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (429/8 : ℝ) - (1859/8 : ℝ) * w + (7657/16 : ℝ) * w ^ 2 - (1187/2 : ℝ) * w ^ 3 +
      (7613/16 : ℝ) * w ^ 4 - (1995/8 : ℝ) * w ^ 5 + (1323/16 : ℝ) * w ^ 6 - (63/4 : ℝ) * w ^ 7 +
      (21/16 : ℝ) * w ^ 8 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (429/8 : ℝ) - (1859/8 : ℝ) * w + (7657/16 : ℝ) * w ^ 2 - (1187/2 : ℝ) * w ^ 3 +
      (7613/16 : ℝ) * w ^ 4 - (1995/8 : ℝ) * w ^ 5 + (1323/16 : ℝ) * w ^ 6 - (63/4 : ℝ) * w ^ 7 +
      (21/16 : ℝ) * w ^ 8 =
      (1787500000/2187 : ℝ) * (3/10 - w) ^ 8 +
      (11976250000/2187 : ℝ) * w * (3/10 - w) ^ 7 +
      (11739812500/729 : ℝ) * w ^ 2 * (3/10 - w) ^ 6 +
      (59381225000/2187 : ℝ) * w ^ 3 * (3/10 - w) ^ 5 +
      (62786781875/2187 : ℝ) * w ^ 4 * (3/10 - w) ^ 4 +
      (14211559375/729 : ℝ) * w ^ 5 * (3/10 - w) ^ 3 +
      (72629159725/8748 : ℝ) * w ^ 6 * (3/10 - w) ^ 2 +
      (4434308170/2187 : ℝ) * w ^ 7 * (3/10 - w) +
      (845253083/3888 : ℝ) * w ^ 8 := by ring
  rw [key]
  generalize 3 / 10 - w = z at hb ⊢
  positivity

/-- `A(w) ≥ 0` on `[0, 3/10]`, where `A = (835/16) M - w R` (Bernstein expansion on `[0, 3/10]`). -/
private lemma phi_A_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (835/2 : ℝ) - (25479/8 : ℝ) * w + (21131/2 : ℝ) * w ^ 2 - (80613/4 : ℝ) * w ^ 3 +
      (24391 : ℝ) * w ^ 4 - (155359/8 : ℝ) * w ^ 5 + (10165 : ℝ) * w ^ 6 - (6741/2 : ℝ) * w ^ 7 +
      (642 : ℝ) * w ^ 8 - (107/2 : ℝ) * w ^ 9 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (835/2 : ℝ) - (25479/8 : ℝ) * w + (21131/2 : ℝ) * w ^ 2 - (80613/4 : ℝ) * w ^ 3 +
      (24391 : ℝ) * w ^ 4 - (155359/8 : ℝ) * w ^ 5 + (10165 : ℝ) * w ^ 6 - (6741/2 : ℝ) * w ^ 7 +
      (642 : ℝ) * w ^ 8 - (107/2 : ℝ) * w ^ 9 =
      (417500000000/19683 : ℝ) * (3/10 - w) ^ 9 +
      (311337500000/2187 : ℝ) * w * (3/10 - w) ^ 8 +
      (308785000000/729 : ℝ) * w ^ 2 * (3/10 - w) ^ 7 +
      (4809725750000/6561 : ℝ) * w ^ 3 * (3/10 - w) ^ 6 +
      (1777848400000/2187 : ℝ) * w ^ 4 * (3/10 - w) ^ 5 +
      (436389961250/729 : ℝ) * w ^ 5 * (3/10 - w) ^ 4 +
      (1918996700000/6561 : ℝ) * w ^ 6 * (3/10 - w) ^ 3 +
      (199755744350/2187 : ℝ) * w ^ 7 * (3/10 - w) ^ 2 +
      (12041167960/729 : ℝ) * w ^ 8 * (3/10 - w) +
      (51771557959/39366 : ℝ) * w ^ 9 := by ring
  rw [key]
  generalize 3 / 10 - w = z at hb ⊢
  positivity

/-- `Q(w) ≥ 0` on `[0, 3/10]`, where `A² - 2048 M² = (2(1-w)² - 1) Q` (Bernstein expansion on
`[0, 3/10]`). -/
private lemma phi_Q_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 3 / 10) :
    0 ≤ (172937/4 : ℝ) - (4162829/8 : ℝ) * w + (187959953/64 : ℝ) * w ^ 2 -
      (165205393/16 : ℝ) * w ^ 3 + (809882325/32 : ℝ) * w ^ 4 - (366729351/8 : ℝ) * w ^ 5 +
      (2029704625/32 : ℝ) * w ^ 6 - (136676881/2 : ℝ) * w ^ 7 + (57897459 : ℝ) * w ^ 8 -
      (154682901/4 : ℝ) * w ^ 9 + (1297945209/64 : ℝ) * w ^ 10 - (132123603/16 : ℝ) * w ^ 11 +
      (81844083/32 : ℝ) * w ^ 12 - (2328755/4 : ℝ) * w ^ 13 + (1468907/16 : ℝ) * w ^ 14 -
      (35827/4 : ℝ) * w ^ 15 + (3257/8 : ℝ) * w ^ 16 := by
  have hb : 0 ≤ 3 / 10 - w := by linarith
  have key : (172937/4 : ℝ) - (4162829/8 : ℝ) * w + (187959953/64 : ℝ) * w ^ 2 -
      (165205393/16 : ℝ) * w ^ 3 + (809882325/32 : ℝ) * w ^ 4 - (366729351/8 : ℝ) * w ^ 5 +
      (2029704625/32 : ℝ) * w ^ 6 - (136676881/2 : ℝ) * w ^ 7 + (57897459 : ℝ) * w ^ 8 -
      (154682901/4 : ℝ) * w ^ 9 + (1297945209/64 : ℝ) * w ^ 10 - (132123603/16 : ℝ) * w ^ 11 +
      (81844083/32 : ℝ) * w ^ 12 - (2328755/4 : ℝ) * w ^ 13 + (1468907/16 : ℝ) * w ^ 14 -
      (35827/4 : ℝ) * w ^ 15 + (3257/8 : ℝ) * w ^ 16 =
      (432342500000000000000/43046721 : ℝ) * (3/10 - w) ^ 16 +
      (5356419125000000000000/43046721 : ℝ) * w * (3/10 - w) ^ 15 +
      (10369457904687500000000/14348907 : ℝ) * w ^ 2 * (3/10 - w) ^ 14 +
      (112417182865000000000000/43046721 : ℝ) * w ^ 3 * (3/10 - w) ^ 13 +
      (282918735775468750000000/43046721 : ℝ) * w ^ 4 * (3/10 - w) ^ 12 +
      (175259530575237500000000/14348907 : ℝ) * w ^ 5 * (3/10 - w) ^ 11 +
      (746350443875220312500000/43046721 : ℝ) * w ^ 6 * (3/10 - w) ^ 10 +
      (825453214724892125000000/43046721 : ℝ) * w ^ 7 * (3/10 - w) ^ 9 +
      (79868616538645412500000/4782969 : ℝ) * w ^ 8 * (3/10 - w) ^ 8 +
      (494467699787564742500000/43046721 : ℝ) * w ^ 9 * (3/10 - w) ^ 7 +
      (267776585787323470015625/43046721 : ℝ) * w ^ 10 * (3/10 - w) ^ 6 +
      (37650600804518582862500/14348907 : ℝ) * w ^ 11 * (3/10 - w) ^ 5 +
      (72753261120075681408125/86093442 : ℝ) * w ^ 12 * (3/10 - w) ^ 4 +
      (8645750485199775287500/43046721 : ℝ) * w ^ 13 * (3/10 - w) ^ 3 +
      (1906581766625535079025/57395628 : ℝ) * w ^ 14 * (3/10 - w) ^ 2 +
      (147012786720223500815/43046721 : ℝ) * w ^ 15 * (3/10 - w) +
      (56612230175225945167/344373768 : ℝ) * w ^ 16 := by ring
  rw [key]
  generalize 3 / 10 - w = z at hb ⊢
  positivity

/-- From `A² - 2048 M² = m Q` with `A, m, Q ≥ 0`: `32 √2 M ≤ A`. -/
private lemma phi_sqrt_two_step {Ap Mp m Qp : ℝ} (hA : 0 ≤ Ap) (hm : 0 ≤ m) (hQ : 0 ≤ Qp)
    (hid : Ap ^ 2 - 2048 * Mp ^ 2 = m * Qp) : 32 * Real.sqrt 2 * Mp ≤ Ap := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (32 * Real.sqrt 2 * Mp) ^ 2 ≤ Ap ^ 2 := by
    have : (32 * Real.sqrt 2 * Mp) ^ 2 = 2048 * Mp ^ 2 := by
      rw [mul_pow, mul_pow, hs2]; ring
    rw [this]
    nlinarith [mul_nonneg hm hQ]
  exact le_of_sq_le_sq hsq hA

/-- `τ₃ = 835/1024 - √2/2`. -/
theorem tau3_eq_sqrt_two : tau3 = 835 / 1024 - Real.sqrt 2 / 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have h12 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff hs0.ne' two_ne_zero]
    nlinarith [hs2]
  unfold tau3
  rw [h12]
  simp only [c1, c2, c3]
  push_cast
  ring

/-- Lower bound by the first three (positive) terms of the series `φ(x) = Σ_k c_k x^{2k}`. -/
theorem phi_ge_partial {x : ℝ} (hx : |x| ≤ 1) :
    (c1 : ℝ) * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6 ≤ phi x := by
  obtain ⟨hw0, hw1, hxw, -⟩ := phi_facts hx
  have hR := phi_R_nonneg hw0 hw1
  have h4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have h6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
  rw [h4, h6, hxw]
  generalize phi x = w at hw0 hw1 hR ⊢
  simp only [c1, c2, c3]
  push_cast
  -- `w - P(y(w)) = w⁴ R(w)`
  linear_combination mul_nonneg (pow_nonneg hw0 4) hR

/-- Upper bound with the tail `Σ_{k ≥ 4} c_k x^{2k} ≤ τ₃ x⁶`. -/
theorem phi_le_partial_add_tail {x : ℝ} (hx : |x| ≤ 1) :
    phi x ≤ (c1 : ℝ) * x ^ 2 + c2 * x ^ 4 + c3 * x ^ 6 + tau3 * x ^ 6 := by
  obtain ⟨hw0, hw1, hxw, hm⟩ := phi_facts hx
  have hA := phi_A_nonneg hw0 hw1
  have hQ := phi_Q_nonneg hw0 hw1
  have h4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have h6 : x ^ 6 = (x ^ 2) ^ 3 := by ring
  rw [h4, h6, hxw, tau3_eq_sqrt_two]
  generalize phi x = w at hw0 hw1 hA hQ hm ⊢
  simp only [c1, c2, c3]
  push_cast
  have hK := phi_sqrt_two_step (Mp := (2 - w) ^ 3 * (1 - w) ^ 6) hA hm hQ (by ring)
  -- `P(y(w)) + τ₃ y(w)³ - w = w³ (A(w) - 32√2 M(w))`
  linear_combination mul_nonneg (pow_nonneg hw0 3) (sub_nonneg.2 hK)

/-- `0 ≤ τ₃ ≤ tauU`. -/
theorem tau3_nonneg_le_tauU : 0 ≤ tau3 ∧ tau3 ≤ tauU := by
  have hlo : (14142135 / 10 ^ 7 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hhi : Real.sqrt 2 ≤ 835 / 512 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  rw [tau3_eq_sqrt_two]
  constructor
  · linarith
  · simp only [tauU, c1, c2, c3]
    push_cast
    linarith

/-! ## The quadratic minorant of `ω` ((M) Lemma 7.7) -/

/-- `ω` decreases with slope at least `1/(4√2)`: for `0 ≤ μ ≤ ν ≤ 1`, `ω(μ) - ω(ν) ≥ (ν - μ)/(4√2)`.
-/
theorem omega_sub_ge {μ ν : ℝ} (hμ : 0 ≤ μ) (hμν : μ ≤ ν) (hν : ν ≤ 1) :
    (ν - μ) / (4 * Real.sqrt 2) ≤ omega μ - omega ν := by
  -- With `a = √(1-μ) ≥ b = √(1-ν)`, `A = √(1+a)`, `B = √(1+b)`:
  -- `ν - μ = (A - B)(A + B)(a + b)` and `(A + B)(a + b) ≤ 2√2 · 2`.
  unfold omega
  have ha2 : Real.sqrt (1 - μ) ^ 2 = 1 - μ := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt (1 - ν) ^ 2 = 1 - ν := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ Real.sqrt (1 - μ) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ Real.sqrt (1 - ν) := Real.sqrt_nonneg _
  have hba : Real.sqrt (1 - ν) ≤ Real.sqrt (1 - μ) := Real.sqrt_le_sqrt (by linarith)
  have ha1 : Real.sqrt (1 - μ) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
  generalize Real.sqrt (1 - μ) = a at *
  generalize Real.sqrt (1 - ν) = b at *
  have hA2 : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have hB2 : Real.sqrt (1 + b) ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
  have hA0 : 0 ≤ Real.sqrt (1 + a) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ Real.sqrt (1 + b) := Real.sqrt_nonneg _
  have hBA : Real.sqrt (1 + b) ≤ Real.sqrt (1 + a) := Real.sqrt_le_sqrt (by linarith)
  have hAs : Real.sqrt (1 + a) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  generalize Real.sqrt (1 + a) = A at *
  generalize Real.sqrt (1 + b) = B at *
  rw [div_le_iff₀ (by positivity)]
  have hdiff : ν - μ = (A - B) * ((A + B) * (a + b)) := by
    have e1 : ν - μ = a ^ 2 - b ^ 2 := by linarith
    have e2 : a = A ^ 2 - 1 := by linarith
    have e3 : b = B ^ 2 - 1 := by linarith
    rw [e1, e2, e3]; ring
  rw [hdiff]
  have h1 : (A + B) * (a + b) ≤ 4 * Real.sqrt 2 := by
    have hAB : A + B ≤ 2 * Real.sqrt 2 := by linarith
    have hab : a + b ≤ 2 := by linarith
    calc (A + B) * (a + b) ≤ (2 * Real.sqrt 2) * (a + b) :=
          mul_le_mul_of_nonneg_right hAB (by linarith)
      _ ≤ (2 * Real.sqrt 2) * 2 := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = 4 * Real.sqrt 2 := by ring
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

/-- The key polynomial inequality behind the quadratic minorant: with `a ≥ 121/125`, `b = B² - 1 ≥
0`,
`A ≥ 7/5`, `4κ a A (A+B)² (a+b)² ≥ 3A² + 2AB + B² - 2` for `κ = 27/100`. -/
private lemma omega_key_poly {a b A B : ℝ} (ha_low : 121 / 125 ≤ a) (hb0 : 0 ≤ b)
    (hA0 : 0 ≤ A) (hA_low : 7 / 5 ≤ A) (hB1 : 1 ≤ B) (eb : b = B ^ 2 - 1) :
    0 ≤ 4 * (27 / 100) * a * A * (A + B) ^ 2 * (a + b) ^ 2 - (3 * A ^ 2 + 2 * A * B + B ^ 2 - 2) :=
      by
  have ha0 : 0 ≤ a := by linarith
  have ha3 : (121 / 125 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha_low 3
  have ha2 : (121 / 125 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha_low 2
  -- first bracket: the `t = 1` endpoint, i.e. `κ(μ) ≤ 27/100`
  have k1 : 0 ≤ 4 * (27 / 100) * a ^ 3 * A * (A + 1) - (3 * A - 1) := by
    have h := mul_le_mul_of_nonneg_right ha3 (by positivity : (0 : ℝ) ≤ 4 * (27 / 100) * A * (A +
      1))
    nlinarith [mul_nonneg (sub_nonneg.2 hA_low) (sub_nonneg.2 hA_low)]
  -- second bracket
  have k2 : 0 ≤ 4 * (27 / 100) * a ^ 3 * A * (2 * A + B + 1) - 2 * A := by
    have h1 : (24 / 5 : ℝ) ≤ 2 * A + B + 1 := by linarith
    have h2 : (121 / 125 : ℝ) ^ 3 * (24 / 5) ≤ a ^ 3 * (2 * A + B + 1) :=
      mul_le_mul ha3 h1 (by norm_num) (by positivity)
    have h3 : 0 ≤ 4 * (27 / 100) * (a ^ 3 * (2 * A + B + 1)) - 2 := by nlinarith
    have h4 := mul_nonneg hA0 h3
    linarith
  -- third bracket
  have k3 : 0 ≤ 8 * (27 / 100) * a ^ 2 * A * (A + B) ^ 2 - 1 := by
    have hAB : (12 / 5 : ℝ) ≤ A + B := by linarith
    have hAB2 : (12 / 5 : ℝ) ^ 2 ≤ (A + B) ^ 2 := pow_le_pow_left₀ (by norm_num) hAB 2
    have h1 : (121 / 125 : ℝ) ^ 2 * (7 / 5) ≤ a ^ 2 * A :=
      mul_le_mul ha2 hA_low (by norm_num) (by positivity)
    have h2 : (121 / 125 : ℝ) ^ 2 * (7 / 5) * (12 / 5) ^ 2 ≤ a ^ 2 * A * (A + B) ^ 2 :=
      mul_le_mul h1 hAB2 (by norm_num) (by positivity)
    nlinarith
  have dec : 4 * (27 / 100) * a * A * (A + B) ^ 2 * (a + b) ^ 2 - (3 * A ^ 2 + 2 * A * B + B ^ 2 -
    2) =
      (A + 1) * (4 * (27 / 100) * a ^ 3 * A * (A + 1) - (3 * A - 1)) +
      (B - 1) * (4 * (27 / 100) * a ^ 3 * A * (2 * A + B + 1) - 2 * A) +
      b * (8 * (27 / 100) * a ^ 2 * A * (A + B) ^ 2 - 1) +
      4 * (27 / 100) * a * A * (A + B) ^ 2 * b ^ 2 := by
    rw [eb]; ring
  rw [dec]
  have t1 := mul_nonneg (by linarith : (0 : ℝ) ≤ A + 1) k1
  have t2 := mul_nonneg (by linarith : (0 : ℝ) ≤ B - 1) k2
  have t3 := mul_nonneg hb0 k3
  have t4 : 0 ≤ 4 * (27 / 100) * a * A * (A + B) ^ 2 * b ^ 2 := by positivity
  linarith

/-- The quadratic minorant with `κ(1/16) ≤ 27/100`: for `0 ≤ μ ≤ 1/16` and `0 ≤ t ≤ 1`,
`ω(t) ≥ ω(μ) + ω'(μ)(t - μ) - (27/100)(t - μ)²`. -/
theorem omega_quadratic_minorant {μ t : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 16) (ht0 : 0 ≤ t) (ht1 : t
  ≤ 1) :
    omega μ + omegaDeriv μ * (t - μ) - 27 / 100 * (t - μ) ^ 2 ≤ omega t := by
  -- (`0 ≤ μ` and `0 ≤ t` are not needed by the argument below.)
  have _hnn := And.intro hμ0 ht0
  unfold omega omegaDeriv
  have ha2 : Real.sqrt (1 - μ) ^ 2 = 1 - μ := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hb0 : 0 ≤ Real.sqrt (1 - t) := Real.sqrt_nonneg _
  have ha_low : 121 / 125 ≤ Real.sqrt (1 - μ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  generalize Real.sqrt (1 - μ) = a at *
  generalize Real.sqrt (1 - t) = b at *
  have hA2 : Real.sqrt (1 + a) ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have hB2 : Real.sqrt (1 + b) ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
  have hA0 : 0 ≤ Real.sqrt (1 + a) := Real.sqrt_nonneg _
  have hB0 : 0 ≤ Real.sqrt (1 + b) := Real.sqrt_nonneg _
  generalize Real.sqrt (1 + a) = A at *
  generalize Real.sqrt (1 + b) = B at *
  have hA_low : 7 / 5 ≤ A := by nlinarith
  have hB1 : 1 ≤ B := by nlinarith
  have ea : a = A ^ 2 - 1 := by linarith
  have eb : b = B ^ 2 - 1 := by linarith
  have hF := omega_key_poly ha_low hb0 hA0 hA_low hB1 eb
  have htm : t - μ = a ^ 2 - b ^ 2 := by linarith
  rw [htm]
  have hpos : 0 < 4 * a * A := by
    have : 0 < a := by linarith
    have : 0 < A := by linarith
    positivity
  -- `4aA (ω(t) - minorant) = (A - B)² F`
  have key : 4 * a * A * (B - (A + -1 / (4 * a * A) * (a ^ 2 - b ^ 2) -
      27 / 100 * (a ^ 2 - b ^ 2) ^ 2)) =
      (A - B) ^ 2 * (4 * (27 / 100) * a * A * (A + B) ^ 2 * (a + b) ^ 2 -
        (3 * A ^ 2 + 2 * A * B + B ^ 2 - 2)) := by
    field_simp
    rw [ea, eb]
    ring
  have h := mul_nonneg (sq_nonneg (A - B)) hF
  rw [← key] at h
  have h' := nonneg_of_mul_nonneg_right h hpos
  linarith

end QStab
