/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Gaussian

/-!
# Gaussian upper bound (paper, Theorem A(c), upper bound)
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

/-- Adds the Davies–Gaffney estimate (paper, Lemma `Davies-Gaffney`, [Sturm95, Thm 1.8]),
in the averaged form implied by (ana-Davies-Gaffney): if `c ≤ p_s` on `E × F` and
`D ≤ d(z,w)` for `z ∈ E`, `w ∈ F`, then `c μ(E) μ(F) ≤ √(μ(E) μ(F)) e^{-D²/(4s)}`. -/
structure GaussianKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends GradientKernel X where
  davies_gaffney : ∀ (E F : Set X), MeasurableSet E → MeasurableSet F → μ E < ⊤ → μ F < ⊤ →
    ∀ s > 0, ∀ D ≥ 0, (∀ z ∈ E, ∀ w ∈ F, D ≤ dist z w) →
    ∀ c : ℝ, (∀ z ∈ E, ∀ w ∈ F, c ≤ p s z w) →
    c * (μ E).toReal * (μ F).toReal ≤
      Real.sqrt ((μ E).toReal * (μ F).toReal) * Real.exp (-D ^ 2 / (4 * s))

namespace GaussianKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [GeodesicSpace X] (G : GaussianKernel X)

/-- Harnack in both variables: for `z ∈ B(x,√t)`, `w ∈ B(y,√t)`,
`p_t(x,y) ≤ (1+2η)^{A/δ} e^{2Ληt/δ + δ/(2η)} p_{(1+2η)t}(z,w)`. -/
lemma harnack_both {A Λ δ : ℝ} (_hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ) {η : ℝ}
    (hη : 0 < η) {t : ℝ} (ht : 0 < t) {x y z w : X}
    (hz : z ∈ ball x (Real.sqrt t)) (hw : w ∈ ball y (Real.sqrt t)) :
    G.p t x y ≤ (1 + 2 * η) ^ (A / δ) * Real.exp (2 * Λ * η * t / δ + δ / (2 * η)) *
      G.p ((1 + 2 * η) * t) z w := by
  set t1 := (1 + η) * t; set t2 := (1 + 2 * η) * t
  have hηt : 0 < η * t := mul_pos hη ht
  have ht1 : 0 < t1 := by positivity
  have ht2 : 0 < t2 := by positivity
  have hrr : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hd1 : dist x z ^ 2 ≤ t := by
    have := mem_ball.mp hz; rw [dist_comm] at this
    rw [← hrr]; exact pow_le_pow_left₀ dist_nonneg this.le 2
  have hd2 : dist y w ^ 2 ≤ t := by
    have := mem_ball.mp hw; rw [dist_comm] at this
    rw [← hrr]; exact pow_le_pow_left₀ dist_nonneg this.le 2
  have h1 :=
    G.kernel_harnack_of_LY hδ hLY (s := t) (t := t1) ht (by simp only [t1]; nlinarith) x z y
  have h2 :=
    G.kernel_harnack_of_LY hδ hLY (s := t1) (t := t2) ht1 (by simp only [t1, t2]; nlinarith)
    y w z
  rw [G.symm t1 y z, G.symm t2 w z] at h2
  have e1 : t1 - t = η * t := by simp only [t1]; ring
  have e2 : t2 - t1 = η * t := by simp only [t1, t2]; ring
  rw [e1] at h1; rw [e2] at h2
  set a := A / δ
  set K1 := (t1 / t) ^ a; set K2 := (t2 / t1) ^ a
  have hK1 : 0 ≤ K1 := Real.rpow_nonneg (by positivity) _
  have hK2 : 0 ≤ K2 := Real.rpow_nonneg (by positivity) _
  have hB1 : Λ * (η * t) / δ + δ * dist x z ^ 2 / (4 * (η * t)) ≤ Λ * η * t / δ + δ / (4 * η) := by
    have : δ * dist x z ^ 2 / (4 * (η * t)) ≤ δ * t / (4 * (η * t)) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have e : δ * t / (4 * (η * t)) = δ / (4 * η) := by field_simp
    have e' : Λ * (η * t) / δ = Λ * η * t / δ := by ring
    linarith
  have hB2 : Λ * (η * t) / δ + δ * dist y w ^ 2 / (4 * (η * t)) ≤ Λ * η * t / δ + δ / (4 * η) := by
    have : δ * dist y w ^ 2 / (4 * (η * t)) ≤ δ * t / (4 * (η * t)) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have e : δ * t / (4 * (η * t)) = δ / (4 * η) := by field_simp
    have e' : Λ * (η * t) / δ = Λ * η * t / δ := by ring
    linarith
  set E1 := Real.exp (Λ * η * t / δ + δ / (4 * η))
  have h1' : G.p t x y ≤ G.p t1 z y * K1 * E1 :=
    h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB1)
      (mul_nonneg (G.pos _ ht1 _ _).le hK1))
  have h2' : G.p t1 z y ≤ G.p t2 z w * K2 * E1 :=
    h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB2)
      (mul_nonneg (G.pos _ ht2 _ _).le hK2))
  have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
  have hcomb : G.p t x y ≤ G.p t2 z w * (K2 * K1) * (E1 * E1) := by
    have := mul_le_mul_of_nonneg_right h2' (mul_nonneg hK1 hE1)
    nlinarith [h1', this]
  have hK : K2 * K1 = (1 + 2 * η) ^ a := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; simp only [t1, t2]; field_simp
  have hE : E1 * E1 = Real.exp (2 * Λ * η * t / δ + δ / (2 * η)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [hK, hE] at hcomb
  linarith [hcomb]

/-- Paper, Theorem A(c), Gaussian upper bound (explicit form, for every `η > 0`):
`p_t(x,y) ≤ (1+2η)^{A/δ} e^{2Ληt/δ + δ/(2η)} / √(V(x,√t) V(y,√t)) ·
  exp(-(d(x,y) - 2√t)₊² / (4(1+2η)t))`. -/
theorem gaussian_upper {A Λ δ : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ) {η : ℝ}
    (hη : 0 < η) {t : ℝ} (ht : 0 < t) (x y : X) :
    G.p t x y ≤ (1 + 2 * η) ^ (A / δ) * Real.exp (2 * Λ * η * t / δ + δ / (2 * η)) /
      Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) *
      Real.exp (-(max (dist x y - 2 * Real.sqrt t) 0) ^ 2 / (4 * ((1 + 2 * η) * t))) := by
  set r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  set C1 := (1 + 2 * η) ^ (A / δ) * Real.exp (2 * Λ * η * t / δ + δ / (2 * η)) with hC1
  have hC1 : 0 < C1 := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  set D := max (dist x y - 2 * r) 0
  have hD0 : 0 ≤ D := le_max_right _ _
  have hDle : ∀ z ∈ ball x r, ∀ w ∈ ball y r, D ≤ dist z w := by
    intro z hz w hw
    refine max_le ?_ dist_nonneg
    have h1 := mem_ball.mp hz; have h2 := mem_ball.mp hw
    have := dist_triangle4 x z w y
    rw [dist_comm x z] at this
    linarith
  have hc : ∀ z ∈ ball x r, ∀ w ∈ ball y r, G.p t x y / C1 ≤ G.p ((1 + 2 * η) * t) z w := by
    intro z hz w hw
    rw [div_le_iff₀ hC1, mul_comm]
    exact G.harnack_both hΛ hδ hLY hη ht hz hw
  have hDG := G.davies_gaffney (ball x r) (ball y r) measurableSet_ball measurableSet_ball
    (G.measure_ball_lt_top x r) (G.measure_ball_lt_top y r) ((1 + 2 * η) * t) (by positivity)
    D hD0 hDle (G.p t x y / C1) hc
  have hVx := G.V_pos x hr; have hVy := G.V_pos y hr
  change G.p t x y / C1 * G.V x r * G.V y r ≤ Real.sqrt (G.V x r * G.V y r) *
    Real.exp (-D ^ 2 / (4 * ((1 + 2 * η) * t))) at hDG
  set S := Real.sqrt (G.V x r * G.V y r)
  have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hSS : S * S = G.V x r * G.V y r := Real.mul_self_sqrt (by positivity)
  set ex := Real.exp (-D ^ 2 / (4 * ((1 + 2 * η) * t)))
  have key : G.p t x y / C1 * S ≤ ex := by
    have : G.p t x y / C1 * S * S ≤ ex * S := by
      rw [mul_assoc, hSS, ← mul_assoc]; linarith [hDG]
    exact le_of_mul_le_mul_right this hS
  rw [div_mul_eq_mul_div, div_le_iff₀ hC1] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ hS]
  nlinarith [key]


/-- Elementary bound: for `0 < α < β`, `α a² - β ((a-2)₊)² ≤ 4αβ/(β-α)` for `a ≥ 0`. -/
lemma quad_bound {α β a : ℝ} (hα : 0 < α) (hαβ : α < β) (ha : 0 ≤ a) :
    α * a ^ 2 - β * (max (a - 2) 0) ^ 2 ≤ 4 * α * β / (β - α) := by
  have hβα : 0 < β - α := by linarith
  rw [le_div_iff₀ hβα]
  rcases le_total a 2 with h | h
  · rw [max_eq_right (by linarith)]
    have h1 : α * a ^ 2 ≤ 4 * α := by
      have ha2 : a ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ ha h 2
      nlinarith [mul_le_mul_of_nonneg_left ha2 hα.le]
    have h2 := mul_le_mul_of_nonneg_right h1 hβα.le
    nlinarith [mul_pos hα hα]
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg ((β - α) * a - 2 * β)]

/-- The constant of Theorem A(c) (upper bound, `ε`-form): with `η = min(ε/16, εδ/2)`,
`α = 1/(4+ε)`, `β = 1/(4(1+2η))`, `CUeps = (1+2η)^{A/δ} e^{δ/(2η)} e^{4αβ/(β-α)}`. -/
noncomputable def CUeps (A δ ε : ℝ) : ℝ :=
  (1 + 2 * min (ε / 16) (ε * δ / 2)) ^ (A / δ) * Real.exp (δ / (2 * min (ε / 16) (ε * δ / 2))) *
    Real.exp (4 * (1 / (4 + ε)) * (1 / (4 * (1 + 2 * min (ε / 16) (ε * δ / 2)))) /
      (1 / (4 * (1 + 2 * min (ε / 16) (ε * δ / 2))) - 1 / (4 + ε)))

/-- Theorem A(c), upper bound, `ε`-form, with the constant chosen before `Λ`: it is the explicit
`CUeps A δ ε`, a function of `A`, `δ`, `ε` only. -/
theorem gaussian_upper_explicit {A δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) : 0 < CUeps A δ ε ∧ ∀ Λ : ℝ, 0 ≤ Λ → G.LY A Λ δ → ∀ t > 0, ∀ x y : X,
    G.p t x y ≤ CUeps A δ ε / Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) *
      Real.exp (ε * Λ * t - dist x y ^ 2 / ((4 + ε) * t)) := by
  unfold CUeps
  set η := min (ε / 16) (ε * δ / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ ε / 16 := min_le_left _ _
  have hη2 : η ≤ ε * δ / 2 := min_le_right _ _
  set α := 1 / (4 + ε); set β := 1 / (4 * (1 + 2 * η))
  have hα : 0 < α := by positivity
  have hαβ : α < β := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  set K := 4 * α * β / (β - α)
  refine ⟨by positivity, fun Λ hΛ hLY t ht x y => ?_⟩
  have hU := G.gaussian_upper hΛ hδ hLY hη0 ht x y
  refine hU.trans ?_
  set r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hrr : r ^ 2 = t := Real.sq_sqrt ht.le
  have hS : 0 < Real.sqrt (G.V x r * G.V y r) :=
    Real.sqrt_pos.mpr (mul_pos (G.V_pos x hr) (G.V_pos y hr))
  -- exponent comparison
  set a := dist x y / r
  have ha : 0 ≤ a := div_nonneg dist_nonneg hr.le
  have hd : dist x y = a * r := by simp only [a]; field_simp
  have hD : max (dist x y - 2 * r) 0 = r * max (a - 2) 0 := by
    rw [hd, mul_max_of_nonneg _ _ hr.le, mul_zero]; congr 1; ring
  have hexp : 2 * Λ * η * t / δ + δ / (2 * η) +
      -(max (dist x y - 2 * r) 0) ^ 2 / (4 * ((1 + 2 * η) * t)) ≤
      δ / (2 * η) + K + (ε * Λ * t - dist x y ^ 2 / ((4 + ε) * t)) := by
    have h1 : 2 * Λ * η * t / δ ≤ ε * Λ * t := by
      rw [div_le_iff₀ hδ]; nlinarith [mul_nonneg hΛ ht.le]
    have e1 : (max (dist x y - 2 * r) 0) ^ 2 / (4 * ((1 + 2 * η) * t)) =
        β * (max (a - 2) 0) ^ 2 := by
      rw [hD, ← hrr]; simp only [β]; field_simp
    have e2 : dist x y ^ 2 / ((4 + ε) * t) = α * a ^ 2 := by
      rw [hd, ← hrr]; simp only [α]; field_simp
    have hq := quad_bound hα hαβ ha
    rw [neg_div, e1, e2]
    linarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hS.le
  have hE : Real.exp (2 * Λ * η * t / δ + δ / (2 * η)) *
      Real.exp (-(max (dist x y - 2 * r) 0) ^ 2 / (4 * ((1 + 2 * η) * t))) ≤
      Real.exp (δ / (2 * η)) * Real.exp K * Real.exp (ε * Λ * t - dist x y ^ 2 / ((4 + ε)
        * t)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hexp])
  have hp : 0 ≤ (1 + 2 * η) ^ (A / δ) := Real.rpow_nonneg (by positivity) _
  calc _ = (1 + 2 * η) ^ (A / δ) * (Real.exp (2 * Λ * η * t / δ + δ / (2 * η)) *
        Real.exp (-(max (dist x y - 2 * r) 0) ^ 2 / (4 * ((1 + 2 * η) * t)))) := by ring
    _ ≤ (1 + 2 * η) ^ (A / δ) * (Real.exp (δ / (2 * η)) * Real.exp K *
        Real.exp (ε * Λ * t - dist x y ^ 2 / ((4 + ε) * t))) := mul_le_mul_of_nonneg_left hE hp
    _ = _ := by ring

/-- Theorem A(c), upper bound, `ε`-form, with the constant chosen before `Λ`: it depends only
on `A`, `δ`, `ε` (see `gaussian_upper_explicit`). -/
theorem gaussian_upper_eps_unif {A δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) : ∃ C > 0, ∀ Λ : ℝ, 0 ≤ Λ → G.LY A Λ δ → ∀ t > 0, ∀ x y : X,
    G.p t x y ≤ C / Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) *
      Real.exp (ε * Λ * t - dist x y ^ 2 / ((4 + ε) * t)) :=
  ⟨_, (G.gaussian_upper_explicit (A := A) hδ hε).1, (G.gaussian_upper_explicit hδ hε).2⟩

/-- Theorem A(c), upper bound, `ε`-form (constant depending only on `A`, `δ`, `ε`). -/
theorem gaussian_upper_eps {A Λ δ : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {ε : ℝ} (hε : 0 < ε) : ∃ C > 0, ∀ t > 0, ∀ x y : X,
    G.p t x y ≤ C / Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) *
      Real.exp (ε * Λ * t - dist x y ^ 2 / ((4 + ε) * t)) := by
  obtain ⟨C, hC, h⟩ := G.gaussian_upper_eps_unif (A := A) hδ hε
  exact ⟨C, hC, h Λ hΛ hLY⟩

end GaussianKernel

end LiYau
