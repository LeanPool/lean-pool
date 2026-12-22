/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.LogTimeUpper
public import LeanPool.LiYau.GaussianUpper

/-!
# Gaussian bound for the gradient of the heat kernel (paper, Theorem B(a))

Combines Corollary `score` (in the first variable), the Gaussian upper bound of Theorem A(c)
with `ε = 1`, and the volume growth of Theorem A(b). The polynomial factors in `a = d(x,y)/√t`
are absorbed with `log(1+a) ≤ a`, `2(A/δ)a ≤ 20(A/δ)² + a²/20`, `a√(Λt) ≤ a²/20 + 5Λt` and
`1 + a² ≤ 20 e^{a²/20}`; the resulting exponent of `a²` is `-1/8`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

/-- The inputs of Sections 3 and 4 together. -/
structure ScoreKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends EntropyKernel X, GaussianKernel X

/-- The Gaussian comparison data of a score kernel. -/
add_decl_doc ScoreKernel.toGaussianKernel

namespace ScoreKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : ScoreKernel X)

omit [OpensMeasurableSpace X] [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
lemma md {t : ℝ} (ht : t ≠ 0) (a : ℝ) : t * (a / t) = a := by
  rw [mul_div_assoc', mul_div_cancel_left₀ _ ht]

/-- The constant of Theorem B(a) (`gradient_gaussian_explicit`), a function of `A`, `δ` and the
auxiliary `θ` of Theorem A(b) only. -/
noncomputable def CGrad (A δ θ : ℝ) : ℝ :=
  max 8 (Real.exp (Real.log (GaussianKernel.CUeps A δ 1) + Real.log 20 / 2 +
    Real.log (2 * A * Real.log 2 + 2 * δ ^ 2 + 3 * A - 2 * A * Real.log (2 * θ) +
      2 * δ * Real.log 4 + (7 / 2 + 2 * A) + δ ^ 2) / 2 +
    (Real.log 4 + A / δ * Real.log (1 + δ / (4 * θ)) + 20 * (A / δ) ^ 2 + 3 / 2) / 2))

/-- Paper, Theorem B(a), with the explicit constant `C = CGrad A δ θ` (depending only on `A`, `δ`
and the auxiliary `θ` of Theorem A(b), itself chosen in terms of `A`): for all `Λ ≥ 0` with
`LY(A,Λ,δ)`, `t > 0`, `y ∈ X` and almost every `x`,
`√Γ_x(p_t(x,y)) ≤ C/(√t V(y,√t)) exp(CΛt - d(x,y)²/(Ct))`. -/
theorem gradient_gaussian_explicit {A δ θ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) :
    0 < CGrad A δ θ ∧ ∀ Λ : ℝ, 0 ≤ Λ → G.LY A Λ δ → ∀ t > 0, ∀ y : X, ∀ᵐ x ∂G.μ,
      Real.sqrt (G.Γ (fun x' => G.p t x' y) x) ≤
        CGrad A δ θ / (Real.sqrt t * G.V y (Real.sqrt t)) *
          Real.exp (CGrad A δ θ * Λ * t - dist x y ^ 2 / (CGrad A δ θ * t)) := by
  obtain ⟨hCg, hgu⟩ := G.toGaussianKernel.gaussian_upper_explicit (A := A) hδ one_pos
  obtain ⟨Cg, hCgdef⟩ : ∃ Cg : ℝ, Cg = GaussianKernel.CUeps A δ 1 := ⟨_, rfl⟩
  rw [← hCgdef] at hCg hgu
  have hα : 0 ≤ A / δ := (div_pos hA hδ).le
  have hl2θ : Real.log (2 * θ) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = 2 * A * Real.log 2 + 2 * δ ^ 2 + 3 * A -
      2 * A * Real.log (2 * θ) + 2 * δ * Real.log 4 := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by
    rw [hK1]
    linarith [mul_nonneg hA.le hlog2, mul_nonneg hA.le (neg_nonneg.mpr hl2θ),
      mul_nonneg hδ.le hlog4, sq_nonneg δ]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = K1 + (7 / 2 + 2 * A) + δ ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; linarith [hK10, sq_nonneg δ]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log Cg + Real.log 20 / 2 + Real.log K / 2 +
      (Real.log 4 + A / δ * Real.log (1 + δ / (4 * θ)) + 20 * (A / δ) ^ 2 + 3 / 2) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = max 8 (Real.exp M) := ⟨_, rfl⟩
  have hCf8 : 8 ≤ Cf := by rw [hCf]; exact le_max_left _ _
  have hCf0 : 0 < Cf := by linarith
  have hCfM : M ≤ Real.log Cf := by
    have :=
      Real.log_le_log (Real.exp_pos M) (show Real.exp M ≤ Cf by rw [hCf]; exact le_max_right _ _)
    rwa [Real.log_exp] at this
  have hCG : CGrad A δ θ = Cf := by unfold CGrad; rw [hCf, hM, hK, hK1, hCgdef]
  rw [hCG]
  refine ⟨hCf0, ?_⟩
  intro Λ hΛ hLY t ht y
  have hgu' : ∀ t > 0, ∀ x y : X, G.p t x y ≤
      Cg / Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) *
        Real.exp (1 * Λ * t - dist x y ^ 2 / ((4 + 1) * t)) := hgu Λ hΛ hLY
  filter_upwards [G.score hA hΛ hδ hθ hθ4 hθA hLY ht y, G.chain_log t ht y] with x hS hch
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = dist x y / Real.sqrt t := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have ha2 : a ^ 2 = dist x y ^ 2 / t := by rw [ha, div_pow, hst2]
  have had : a * Real.sqrt t = dist x y := by rw [ha, div_mul_cancel₀ _ hst.ne']
  -- Step 1: chain rule in the first variable
  have hfun : (fun x' => G.p t x' y) = G.p t y := funext fun x' => G.symm t x' y
  rw [hfun, hch, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (G.pos t ht y x).le, G.symm t y x]
  -- Step 2: the score bound, `Γ(log p_t(y,·))(x) ≤ B/t`
  have hsΛ : 0 ≤ Real.sqrt (Λ * t) := Real.sqrt_nonneg _
  have hsΛ2 : Real.sqrt (Λ * t) ^ 2 = Λ * t := Real.sq_sqrt (mul_nonneg hΛ ht.le)
  have hΛt : 0 ≤ Λ * t := mul_nonneg hΛ ht.le
  have hlogC1 : Real.log (2 ^ (A / δ) * Real.exp (Λ * (t / 4) / δ + δ)) =
      A / δ * Real.log 2 + (Λ * (t / 4) / δ + δ) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' (Real.exp_pos _).ne',
      Real.log_rpow two_pos, Real.log_exp]
  have hlogc0 : Real.log ((2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ)) =
      A / δ * (Real.log (2 * θ) - Real.log (1 + Real.sqrt (Λ * t))) := by
    rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity)]
  have hl1 : Real.log (1 + Real.sqrt (Λ * t)) ≤ 1 + Λ * t := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt (Λ * t) by positivity)
    linarith [sq_nonneg (Real.sqrt (Λ * t) - 1)]
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2 * Real.log (2 ^ (A / δ) * Real.exp (Λ * (t / 4) / δ + δ)) -
      2 * Real.log ((2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ)) + 2 * Real.log 4 +
      2 * Λ * t / δ + δ * dist y x ^ 2 / t := ⟨_, rfl⟩
  have hS' : G.Γ (fun z => Real.log (G.p t y z)) x ≤ δ / t * U + Λ + A / t := by
    rw [hU]; exact hS
  have htS : t * (δ / t * U + Λ + A / t) = δ * U + Λ * t + A := by
    calc t * (δ / t * U + Λ + A / t) = t * (δ / t) * U + Λ * t + t * (A / t) := by ring
      _ = δ * U + Λ * t + A := by rw [md ht.ne', md ht.ne']
  have hδU : δ * U = 2 * (δ * (A / δ)) * Real.log 2 + 2 * (δ * (Λ * (t / 4) / δ)) +
      2 * δ ^ 2 - 2 * (δ * (A / δ)) * (Real.log (2 * θ) - Real.log (1 + Real.sqrt (Λ * t))) +
      2 * δ * Real.log 4 + δ * (2 * Λ * t / δ) + δ ^ 2 * (dist y x ^ 2 / t) := by
    rw [hU, hlogC1, hlogc0]; ring
  rw [md hδ.ne', md hδ.ne', md hδ.ne', dist_comm y x, ← ha2] at hδU
  have htSle : t * (δ / t * U + Λ + A / t) ≤ K1 + (7 / 2 + 2 * A) * (Λ * t) + δ ^ 2 * a ^ 2 := by
    rw [htS, hδU, hK1]
    linarith [mul_le_mul_of_nonneg_left hl1 hA.le]
  have hE1 : 1 + Λ * t ≤ Real.exp (Λ * t) := by linarith [Real.add_one_le_exp (Λ * t)]
  have hE2 : 1 + a ^ 2 ≤ 20 * Real.exp (a ^ 2 / 20) := by
    linarith [Real.add_one_le_exp (a ^ 2 / 20), sq_nonneg a]
  have hprod : (1 + Λ * t) * (1 + a ^ 2) ≤ Real.exp (Λ * t) * (20 * Real.exp (a ^ 2 / 20)) :=
    mul_le_mul hE1 hE2 (by positivity) (Real.exp_pos _).le
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = K * (Real.exp (Λ * t) * (20 * Real.exp (a ^ 2 / 20))) :=
    ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB]; exact mul_pos hK0 (mul_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.exp_pos _)))
  have htB : t * (δ / t * U + Λ + A / t) ≤ B := by
    have k1 : K1 + (7 / 2 + 2 * A) * (Λ * t) + δ ^ 2 * a ^ 2 ≤ K * ((1 + Λ * t) * (1 + a ^ 2)) := by
      rw [hK]
      linarith [mul_nonneg hK10 (add_nonneg hΛt (sq_nonneg a)),
        mul_nonneg (show (0:ℝ) ≤ 7 / 2 + 2 * A by positivity) (sq_nonneg a),
        mul_nonneg (sq_nonneg δ) hΛt, mul_nonneg hΛt (sq_nonneg a),
        mul_nonneg (mul_nonneg hK10 hΛt) (sq_nonneg a),
        mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 7 / 2 + 2 * A by positivity) hΛt) (sq_nonneg a),
        mul_nonneg (mul_nonneg (sq_nonneg δ) hΛt) (sq_nonneg a), sq_nonneg δ, hA.le]
    have k2 := mul_le_mul_of_nonneg_left hprod hK0.le
    rw [hB]; linarith
  have hΓle : G.Γ (fun z => Real.log (G.p t y z)) x ≤ B / t := by
    rw [le_div_iff₀ ht]; linarith [mul_le_mul_of_nonneg_left hS' ht.le, htB]
  have hsqΓ : Real.sqrt (G.Γ (fun z => Real.log (G.p t y z)) x) ≤ Real.sqrt B / Real.sqrt t := by
    rw [← Real.sqrt_div' B ht.le]; exact Real.sqrt_le_sqrt hΓle
  -- Step 3: the Gaussian upper bound
  have hVx := G.V_pos x hst
  have hVy := G.V_pos y hst
  have hsqVV : 0 < Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) :=
    Real.sqrt_pos.mpr (mul_pos hVx hVy)
  have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB0
  have hQ1 : 0 < Cg / Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) *
      Real.exp (1 * Λ * t - dist x y ^ 2 / ((4 + 1) * t)) :=
    mul_pos (div_pos hCg hsqVV) (Real.exp_pos _)
  have hQ2 : 0 < Real.sqrt B / Real.sqrt t := div_pos hsqB hst
  have hR1 : 0 < Cf / (Real.sqrt t * G.V y (Real.sqrt t)) := div_pos hCf0 (mul_pos hst hVy)
  refine (mul_le_mul (hgu' t ht x y) hsqΓ (Real.sqrt_nonneg _) hQ1.le).trans ?_
  -- Step 4: the volume comparison `V(y,√t) ≤ V(x,(1+a)√t)` and Theorem A(b)
  have hR : Real.sqrt t ≤ (1 + a) * Real.sqrt t := by linarith [mul_nonneg ha0 hst.le]
  have hsub : ball y (Real.sqrt t) ⊆ ball x ((1 + a) * Real.sqrt t) := by
    apply ball_subset_ball'
    rw [dist_comm y x, ← had]; linarith
  have hVyR : G.V y (Real.sqrt t) ≤ G.V x ((1 + a) * Real.sqrt t) :=
    ENNReal.toReal_mono (G.measure_ball_lt_top x _).ne (measure_mono hsub)
  have hvg := G.volume_growth' hA hΛ hδ hθ hθA hLY x hst hR
  rw [mul_div_cancel_right₀ _ hst.ne'] at hvg
  have hX : 0 < 1 + δ / (4 * θ) * (1 + a) ^ 2 := by positivity
  have hXle : Real.log (1 + δ / (4 * θ) * (1 + a) ^ 2) ≤
      Real.log (1 + δ / (4 * θ)) + 2 * a := by
    have h1 : 1 + δ / (4 * θ) * (1 + a) ^ 2 ≤ (1 + δ / (4 * θ)) * (1 + a) ^ 2 := by
      linarith [sq_nonneg a, mul_nonneg (show (0:ℝ) ≤ δ / (4 * θ) by positivity) (sq_nonneg a),
        mul_nonneg (show (0:ℝ) ≤ δ / (4 * θ) by positivity) ha0]
    have h2 := Real.log_le_log hX h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + a by positivity)
    push_cast at h2
    linarith
  have hlogvg := Real.log_le_log hVy (hVyR.trans hvg)
  rw [Real.log_mul (by positivity) hVx.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow hX, Real.log_exp] at hlogvg
  have hsq : Real.sqrt Λ * ((1 + a) * Real.sqrt t) =
      Real.sqrt (Λ * t) + a * Real.sqrt (Λ * t) := by
    rw [Real.sqrt_mul hΛ t]; ring
  rw [hsq] at hlogvg
  have hαX := mul_le_mul_of_nonneg_left hXle hα
  have hab1 : a * Real.sqrt (Λ * t) ≤ a ^ 2 / 20 + 5 * (Λ * t) := by
    linarith [sq_nonneg (a - 10 * Real.sqrt (Λ * t))]
  have hab2 : A / δ * (2 * a) ≤ 20 * (A / δ) ^ 2 + a ^ 2 / 20 := by
    linarith [sq_nonneg (a - 20 * (A / δ))]
  have hs1 : Real.sqrt (Λ * t) ≤ 1 + Λ * t := by
    linarith [sq_nonneg (Real.sqrt (Λ * t) - 1)]
  -- Step 5: comparison of logarithms
  have hlogB : Real.log B = Real.log K + (Λ * t + (Real.log 20 + a ^ 2 / 20)) := by
    rw [hB, Real.log_mul hK0.ne' (by positivity), Real.log_mul (Real.exp_pos _).ne'
      (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_exp]
  rw [← Real.log_le_log_iff (mul_pos hQ1 hQ2) (mul_pos hR1 (Real.exp_pos _)),
    Real.log_mul hQ1.ne' hQ2.ne', Real.log_mul (div_pos hCg hsqVV).ne' (Real.exp_pos _).ne',
    Real.log_div hCg.ne' hsqVV.ne', Real.log_div hsqB.ne' hst.ne',
    Real.log_mul hR1.ne' (Real.exp_pos _).ne', Real.log_div hCf0.ne' (mul_pos hst hVy).ne',
    Real.log_mul hst.ne' hVy.ne', Real.log_sqrt (mul_pos hVx hVy).le, Real.log_sqrt hB0.le,
    Real.log_sqrt ht.le, Real.log_mul hVx.ne' hVy.ne', Real.log_exp, Real.log_exp, hlogB]
  have hd5 : dist x y ^ 2 / ((4 + 1) * t) = a ^ 2 / 5 := by rw [ha2]; ring
  have hdC : dist x y ^ 2 / (Cf * t) = a ^ 2 / Cf := by rw [ha2]; ring
  have hCa : a ^ 2 / Cf ≤ a ^ 2 / 8 := div_le_div_of_nonneg_left (sq_nonneg a) (by norm_num) hCf8
  have hCΛ := mul_le_mul_of_nonneg_right hCf8 hΛt
  rw [hd5, hdC]
  rw [hM] at hCfM
  linarith [hlogvg, hαX, hab1, hab2, hs1, hCa, hCΛ, hCfM]



/-- Paper, Theorem B(a), with the constant chosen before `Λ`: there is `C` (depending only on `A`,
`δ` and `θ`; it is `CGrad A δ θ`) such that the bound holds for every `Λ ≥ 0` with `LY(A,Λ,δ)`. -/
theorem gradient_gaussian_unif {A δ θ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) :
    ∃ C > 0, ∀ Λ : ℝ, 0 ≤ Λ → G.LY A Λ δ → ∀ t > 0, ∀ y : X, ∀ᵐ x ∂G.μ,
      Real.sqrt (G.Γ (fun x' => G.p t x' y) x) ≤
        C / (Real.sqrt t * G.V y (Real.sqrt t)) *
          Real.exp (C * Λ * t - dist x y ^ 2 / (C * t)) :=
  ⟨_, (G.gradient_gaussian_explicit hA hδ hθ hθ4 hθA).1,
    (G.gradient_gaussian_explicit hA hδ hθ hθ4 hθA).2⟩

/-- Paper, Theorem B(a): for all `t > 0`, `y ∈ X` and almost every `x`,
`√Γ_x(p_t(x,y)) ≤ C/(√t V(y,√t)) exp(CΛt - d(x,y)²/(Ct))` (`C` depending only on `A`, `δ`, `θ`). -/
theorem gradient_gaussian {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ) :
    ∃ C > 0, ∀ t > 0, ∀ y : X, ∀ᵐ x ∂G.μ,
      Real.sqrt (G.Γ (fun x' => G.p t x' y) x) ≤
        C / (Real.sqrt t * G.V y (Real.sqrt t)) *
          Real.exp (C * Λ * t - dist x y ^ 2 / (C * t)) := by
  obtain ⟨C, hC, h⟩ := G.gradient_gaussian_unif hA hδ hθ hθ4 hθA
  exact ⟨C, hC, h Λ hΛ hLY⟩

end ScoreKernel

end LiYau
