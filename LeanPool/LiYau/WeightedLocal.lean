/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PoincareA
public import LeanPool.LiYau.GradientGaussian

/-!
# Lemma `weighted-heat-Poincare`, Step 3: the local part

`BKernel` collects the inputs of Section 4 (Theorem B(b)): `EntropyKernel` (bridge measures,
log-time bounds, score) and `PoincareKernel` (form domain, Theorem A(d)).

On `B = B(x, R√t)` with `Λt ≤ 1`, the heat kernel `ρ = p_t(x,·)` is comparable to
`V(x,√t)⁻¹` (Lemma `bridge-estimates`(b) and Theorem A(c)), and Theorem A(d) with `p = 1`
(`poincare_A_K`, `K = R`) gives `∫_B |f - f_B| ρ ≤ C √t ∫_B ρ √Γ(f)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau



/-- The inputs of Section 4 (Theorem B(b)). -/
structure BKernel (X : Type*) [MetricSpace X] [MeasurableSpace X]
    extends EntropyKernel X, PoincareKernel X

/-- The local Poincaré data of the entropy kernel. -/
add_decl_doc BKernel.toPoincareKernel

namespace BKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] (G : BKernel X)

omit [ProperSpace X] in
/-- Upper bound `p_t(x,z) V(x,√t) ≤ 2^{A/δ} e^{1/δ+δ}` for `Λt ≤ 1`
(from Lemma `bridge-estimates`(b), `sup_kernel`). -/
theorem kernel_upper {A Λ δ : ℝ} (hδ : 0 < δ) (hLY : G.LY A Λ δ) {t : ℝ} (ht : 0 < t)
    (hΛt : Λ * t ≤ 1) (x z : X) :
    G.p t x z * G.V x (Real.sqrt t) ≤ 2 ^ (A / δ) * Real.exp (1 / δ + δ) := by
  have h := G.toEntropyKernel.sup_kernel hδ hLY ht x z
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hV : G.V x (Real.sqrt t) ≤ G.V x (2 * Real.sqrt t) :=
    ENNReal.toReal_mono (G.measure_ball_lt_top x _).ne
      (measure_mono (ball_subset_ball (by linarith)))
  have hp := (G.pos t ht x z).le
  have he : Real.exp (Λ * t / δ + δ) ≤ Real.exp (1 / δ + δ) :=
    Real.exp_le_exp.mpr (by
      have := div_le_div_of_nonneg_right hΛt hδ.le; linarith)
  calc G.p t x z * G.V x (Real.sqrt t) ≤ G.p t x z * G.V x (2 * Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hV hp
    _ ≤ 2 ^ (A / δ) * Real.exp (Λ * t / δ + δ) := h
    _ ≤ 2 ^ (A / δ) * Real.exp (1 / δ + δ) :=
        mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos two_pos _).le

/-- Lower bound on `B(x,R√t)`, `Λt ≤ 1` (Theorem A(b), A(c)):
`θ^{A/δ} e^{-1/δ-δR²/2} / (4 √vg(1+R,1+R)) ≤ p_t(x,z) V(x,√t)`. -/
theorem kernel_lower {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) {R : ℝ} (hR : 0 ≤ R) (x z : X)
    (hz : dist x z < R * Real.sqrt t) :
    θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * R ^ 2 / 2) /
        (4 * Real.sqrt (vg A δ θ (1 + R) (1 + R))) ≤ G.p t x z * G.V x (Real.sqrt t) := by
  set s := Real.sqrt t with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  have hL := G.toGradientKernel.gaussian_lower hA hΛ hδ hθ hθ4 hθA hLY ht x z
  have hVx := G.V_pos x hs
  have hVz := G.V_pos z hs
  set Vx := G.V x s
  set Vz := G.V z s
  have hvg := vg_pos (A := A) hδ hθ (1 + R) (1 + R)
  -- volume comparison
  have hVzx : Vz ≤ vg A δ θ (1 + R) (1 + R) * Vx := by
    have hsub : ball z s ⊆ ball x ((1 + R) * s) := by
      intro y hy; rw [mem_ball] at hy ⊢
      calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
        _ < (1 + R) * s := by rw [dist_comm z x]; nlinarith
    have hsΛ : Real.sqrt Λ * s ≤ 1 := by
      rw [hsdef, ← Real.sqrt_mul hΛ]
      calc Real.sqrt (Λ * t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hΛt
        _ = 1 := Real.sqrt_one
    have hv := G.toPoincareKernel.vol_le hA hΛ hδ hθ hθA hLY x (s := s) (R := (1 + R) * s)
      (q := 1 + R) (L := 1 + R) hs (by nlinarith) (by rw [mul_div_assoc, div_self hs.ne', mul_one])
      (by nlinarith [mul_le_mul_of_nonneg_left hsΛ (by linarith : (0:ℝ) ≤ 1 + R)])
    have h1 : G.μ (ball z s) ≤ ENNReal.ofReal (vg A δ θ (1 + R) (1 + R)) * G.μ (ball x s) :=
      (measure_mono hsub).trans hv
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (G.measure_ball_lt_top x s).ne) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hvg.le] at h2
    exact h2
  have hden : 4 * Real.sqrt (Vx * Vz) ≤ 4 * Real.sqrt (vg A δ θ (1 + R) (1 + R)) * Vx := by
    have : Real.sqrt (Vx * Vz) ≤ Real.sqrt (vg A δ θ (1 + R) (1 + R)) * Vx := by
      calc Real.sqrt (Vx * Vz) ≤ Real.sqrt (Vx * (vg A δ θ (1 + R) (1 + R) * Vx)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hVzx hVx.le)
        _ = Real.sqrt (vg A δ θ (1 + R) (1 + R)) * Vx := by
            rw [show Vx * (vg A δ θ (1 + R) (1 + R) * Vx) = vg A δ θ (1 + R) (1 + R) * (Vx * Vx)
              by ring, Real.sqrt_mul hvg.le, Real.sqrt_mul_self hVx.le]
    linarith
  -- numerator
  have hc1 : θ ^ (A / δ) ≤ (2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ) := by
    have hsq : Real.sqrt (Λ * t) ≤ 1 := by
      calc Real.sqrt (Λ * t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hΛt
        _ = 1 := Real.sqrt_one
    have h0 : 0 ≤ Real.sqrt (Λ * t) := Real.sqrt_nonneg _
    refine Real.rpow_le_rpow hθ.le ?_ (div_nonneg hA.le hδ.le)
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have he : Real.exp (-(1 / δ) - δ * R ^ 2 / 2) ≤
      Real.exp (-(Λ * t / δ) - δ * dist x z ^ 2 / (2 * t)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : Λ * t / δ ≤ 1 / δ := div_le_div_of_nonneg_right hΛt hδ.le
    have hd2 : dist x z ^ 2 ≤ R ^ 2 * t := by
      have h0 := dist_nonneg (x := x) (y := z)
      rw [← hs2]
      have := mul_self_le_mul_self h0 hz.le
      nlinarith
    have h2 : δ * dist x z ^ 2 / (2 * t) ≤ δ * R ^ 2 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hd2 hδ.le]
    linarith
  have hnum : θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * R ^ 2 / 2) ≤
      (2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ) *
        Real.exp (-(Λ * t / δ) - δ * dist x z ^ 2 / (2 * t)) :=
    mul_le_mul hc1 he (Real.exp_pos _).le (by positivity)
  have hsv : 0 < Real.sqrt (vg A δ θ (1 + R) (1 + R)) := Real.sqrt_pos.mpr hvg
  have key : θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * R ^ 2 / 2) /
      (4 * Real.sqrt (vg A δ θ (1 + R) (1 + R)) * Vx) ≤ G.p t x z := by
    refine le_trans ?_ hL
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hnum
      (by have := Real.sqrt_pos.mpr (mul_pos hVx hVz); linarith) hden
  calc θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * R ^ 2 / 2) /
        (4 * Real.sqrt (vg A δ θ (1 + R) (1 + R)))
      = θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * R ^ 2 / 2) /
          (4 * Real.sqrt (vg A δ θ (1 + R) (1 + R)) * Vx) * Vx := by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hVx.ne']
    _ ≤ G.p t x z * Vx := mul_le_mul_of_nonneg_right key hVx.le

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- (kernel-drift-and-score), first inequality: for `Λt ≤ 1`, with `W = 1 + d(x,y)/√t`,
`t ∂ₜp_t(x,y) ≥ (W²/(16δ) - 1/(8δ) - (5A+1)/δ) p_t(x,y)` (from Lemma `log-time-kernel`,
lower bound, and `W² ≤ 2 + 2d²/t`). -/
theorem kernel_drift {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) (x y : X) :
    ((1 + dist x y / Real.sqrt t) ^ 2 / (16 * δ) - 1 / (8 * δ) - (5 * A + 1) / δ) * G.p t x y ≤
      t * G.p' t x y := by
  have h := G.toBridgeKernel.log_time_lower hA hΛ hδ hLY ht x y
  have hp := G.pos t ht x y
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set u := dist x y / Real.sqrt t with hu
  have hu2 : dist x y ^ 2 / t = u ^ 2 := by rw [hu, div_pow, hs2]
  have hW : (1 + u) ^ 2 ≤ 2 + 2 * u ^ 2 := by nlinarith [sq_nonneg (1 - u)]
  have h1 : dist x y ^ 2 / (8 * δ * t) = u ^ 2 / (8 * δ) := by
    rw [← hu2]; field_simp
  have h2 : (5 * A + Λ * t) / δ ≤ (5 * A + 1) / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
  have h3 : (1 + u) ^ 2 / (16 * δ) - 1 / (8 * δ) ≤ u ^ 2 / (8 * δ) := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_pos hδ hδ]
  have hlog : (1 + u) ^ 2 / (16 * δ) - 1 / (8 * δ) - (5 * A + 1) / δ ≤ t * G.logp' x t y := by
    linarith
  have e : t * G.logp' x t y * G.p t x y = t * G.p' t x y := by
    unfold HeatKernelSpace.logp'
    field_simp
  calc _ ≤ t * G.logp' x t y * G.p t x y := mul_le_mul_of_nonneg_right hlog hp.le
    _ = _ := e

/-- The constant of `kernel_score_W`. -/
noncomputable def Csc (A δ θ : ℝ) : ℝ :=
  δ * (2 * (A / δ * Real.log 2 + 1 / (4 * δ) + δ) - 2 * (A / δ * Real.log θ) +
    2 * Real.log 4 + 2 / δ) + 1 + A + δ ^ 2

/-- (kernel-drift-and-score), score part: for `Λt ≤ 1`, a.e. in `y`,
`t Γ(log p_t(x,·))(y) ≤ C W(y)²` with `W = 1 + d(x,·)/√t` (from Corollary `score`). -/
theorem kernel_score_W {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) (x : X) :
    ∀ᵐ y ∂G.μ, t * G.Γ (G.logp x t) y ≤ Csc A δ θ * (1 + dist x y / Real.sqrt t) ^ 2 := by
  filter_upwards [G.toEntropyKernel.score hA hΛ hδ hθ hθ4 hθA hLY ht x] with y hy
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set a := A / δ with ha
  have ha0 : 0 ≤ a := div_nonneg hA.le hδ.le
  -- first logarithm
  have hL1 : Real.log (2 ^ a * Real.exp (Λ * (t / 4) / δ + δ)) ≤
      a * Real.log 2 + 1 / (4 * δ) + δ := by
    rw [Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' (Real.exp_pos _).ne',
      Real.log_rpow two_pos, Real.log_exp]
    have : Λ * (t / 4) / δ ≤ 1 / (4 * δ) := by
      rw [div_le_div_iff₀ hδ (by positivity)]; nlinarith
    linarith
  -- second logarithm
  have hsq : Real.sqrt (Λ * t) ≤ 1 := by
    calc Real.sqrt (Λ * t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hΛt
      _ = 1 := Real.sqrt_one
  have hge : θ ≤ 2 * θ / (1 + Real.sqrt (Λ * t)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg (Λ * t)]
  have hL2 : a * Real.log θ ≤ Real.log ((2 * θ / (1 + Real.sqrt (Λ * t))) ^ a) := by
    rw [Real.log_rpow (lt_of_lt_of_le hθ hge)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hθ hge) ha0
  -- distances
  set u := dist x y / Real.sqrt t with hu
  have hu0 : 0 ≤ u := div_nonneg dist_nonneg hs.le
  have hdu : dist x y ^ 2 / t = u ^ 2 := by rw [hu, div_pow, hs2]
  have hΛt' : 2 * Λ * t / δ ≤ 2 / δ := by
    rw [div_le_div_iff₀ hδ hδ]; nlinarith
  -- `t` times the right-hand side of `score`
  set X := 2 * Real.log (2 ^ a * Real.exp (Λ * (t / 4) / δ + δ)) -
      2 * Real.log ((2 * θ / (1 + Real.sqrt (Λ * t))) ^ a) + 2 * Real.log 4 +
      2 * Λ * t / δ + δ * dist x y ^ 2 / t with hX
  have hXb : X ≤ 2 * (a * Real.log 2 + 1 / (4 * δ) + δ) - 2 * (a * Real.log θ) +
      2 * Real.log 4 + 2 / δ + δ * u ^ 2 := by
    have : δ * dist x y ^ 2 / t = δ * u ^ 2 := by rw [mul_div_assoc, hdu]
    rw [hX, this]; linarith
  have ht1 : t * (δ / t * X + Λ + A / t) = δ * X + Λ * t + A := by
    field_simp
  have hmain : t * G.Γ (G.logp x t) y ≤ δ * X + Λ * t + A := by
    rw [← ht1]; exact mul_le_mul_of_nonneg_left hy ht.le
  -- positivity of the constant
  have hK0 : 0 ≤ 2 * (a * Real.log 2 + 1 / (4 * δ) + δ) - 2 * (a * Real.log θ) +
      2 * Real.log 4 + 2 / δ := by
    have h1 : 0 ≤ a * Real.log 2 := mul_nonneg ha0 (Real.log_nonneg (by norm_num))
    have h2 : a * Real.log θ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha0 (Real.log_nonpos hθ.le (by linarith))
    have h3 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h4 : 0 < 1 / (4 * δ) := by positivity
    have h5 : 0 < 2 / δ := by positivity
    linarith
  have hW1 : 1 ≤ (1 + u) ^ 2 := by nlinarith
  have hWu : u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
  set K0 := 2 * (a * Real.log 2 + 1 / (4 * δ) + δ) - 2 * (a * Real.log θ) +
      2 * Real.log 4 + 2 / δ with hK0d
  have hC : Csc A δ θ = δ * K0 + 1 + A + δ ^ 2 := by rw [Csc, hK0d]
  have e1 : δ * X ≤ δ * K0 + δ ^ 2 * u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hXb hδ.le
    have e : δ * (K0 + δ * u ^ 2) = δ * K0 + δ ^ 2 * u ^ 2 := by ring
    linarith
  have hpos : 0 ≤ δ * K0 + 1 + A := by have := mul_nonneg hδ.le hK0; linarith
  rw [hC]
  have e2 : (δ * K0 + 1 + A) * 1 ≤ (δ * K0 + 1 + A) * (1 + u) ^ 2 :=
    mul_le_mul_of_nonneg_left hW1 hpos
  have e3 : δ ^ 2 * u ^ 2 ≤ δ ^ 2 * (1 + u) ^ 2 := mul_le_mul_of_nonneg_left hWu (sq_nonneg δ)
  have e4 : (δ * K0 + 1 + A + δ ^ 2) * (1 + u) ^ 2 =
      (δ * K0 + 1 + A) * (1 + u) ^ 2 + δ ^ 2 * (1 + u) ^ 2 := by ring
  linarith

variable [BorelSpace X]

/-- **Lemma `weighted-heat-Poincare`, Step 3.** For `Λt ≤ 1`, `R ≥ 1`, `B = B(x,R√t)`,
`ρ = p_t(x,·)` and `f ∈ 𝓕_loc(B)` integrable on `B`:
`∫_B |f - f_B| ρ ≤ (C_u/C_l) 8 C_P R √t · M D · ∫_B ρ √Γ(f)`. -/
theorem weighted_local {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {x : X} {t R : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) (hR : 1 ≤ R) {f : X → ℝ}
    (hfm : Measurable f) (hf : G.Floc (ball x (R * Real.sqrt t)) f)
    (hfB : IntegrableOn f (ball x (R * Real.sqrt t)) G.μ) :
    ∫⁻ z in ball x (R * Real.sqrt t),
        ENNReal.ofReal |f z - ⨍ y in ball x (R * Real.sqrt t), f y ∂G.μ| *
          ENNReal.ofReal (G.p t x z) ∂G.μ ≤
      ENNReal.ofReal ((2 ^ (A / δ) * Real.exp (1 / δ + δ)) /
          (θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * R ^ 2 / 2) /
            (4 * Real.sqrt (vg A δ θ (1 + R) (1 + R))))) *
        ENNReal.ofReal (8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) * (R * Real.sqrt t)) *
        (ENNReal.ofReal (vg A δ θ (12 * lam A δ * R) (3 * R)) *
          ENNReal.ofReal (vg A δ θ 2 (4 * R))) *
        ∫⁻ z in ball x (R * Real.sqrt t),
          ENNReal.ofReal (G.p t x z) * ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ := by
  set s := Real.sqrt t with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  set B := ball x (R * s) with hB
  set Cu := 2 ^ (A / δ) * Real.exp (1 / δ + δ) with hCu
  set Cl := θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * R ^ 2 / 2) /
    (4 * Real.sqrt (vg A δ θ (1 + R) (1 + R))) with hCl
  have hCu0 : 0 < Cu := mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.exp_pos _)
  have hCl0 : 0 < Cl :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hθ _) (Real.exp_pos _))
      (mul_pos four_pos (Real.sqrt_pos.mpr (vg_pos (A := A) hδ hθ (1 + R) (1 + R))))
  have hVx := G.V_pos x hs
  set Vx := G.V x s
  -- pointwise kernel bounds
  have hup : ∀ z, ENNReal.ofReal (G.p t x z) ≤ ENNReal.ofReal (Cu / Vx) := fun z =>
    ENNReal.ofReal_le_ofReal ((le_div_iff₀ hVx).mpr (G.kernel_upper hδ hLY ht hΛt x z))
  have hlow : ∀ z ∈ B, ENNReal.ofReal (Cu / Vx) ≤
      ENNReal.ofReal (Cu / Cl) * ENNReal.ofReal (G.p t x z) := by
    intro z hz
    have hzl : Cl ≤ G.p t x z * Vx := G.kernel_lower hA hΛ hδ hθ hθ4 hθA hLY ht hΛt
      (by linarith) x z
      (by rw [mem_ball, dist_comm] at hz; exact hz)
    rw [← ENNReal.ofReal_mul (div_nonneg hCu0.le hCl0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hCl0, div_mul_eq_mul_div, div_le_iff₀ hVx]
    nlinarith [mul_le_mul_of_nonneg_left hzl hCu0.le]
  -- Theorem A(d) with p = 1
  have hΛr : Λ * (R * s) ^ 2 ≤ R ^ 2 := by
    rw [mul_pow, hs2]; nlinarith [sq_nonneg R]
  have hPA := G.toPoincareKernel.poincare_A_K hA hΛ hδ hθ hθA hLY hR (mul_pos
    (by linarith) hs) hΛr hfm hf
    hfB (p := 1) le_rfl
  simp only [ENNReal.rpow_one] at hPA
  set M := ENNReal.ofReal (vg A δ θ (12 * lam A δ * R) (3 * R)) *
    ENNReal.ofReal (vg A δ θ 2 (4 * R))
  set P := ENNReal.ofReal (8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) * (R * s))
  calc ∫⁻ z in B, ENNReal.ofReal |f z - ⨍ y in B, f y ∂G.μ| * ENNReal.ofReal (G.p t x z) ∂G.μ
      ≤ ∫⁻ z in B, ENNReal.ofReal |f z - ⨍ y in B, f y ∂G.μ| * ENNReal.ofReal (Cu / Vx) ∂G.μ :=
        lintegral_mono fun z => mul_le_mul' le_rfl (hup z)
    _ = (∫⁻ z in B, ENNReal.ofReal |f z - ⨍ y in B, f y ∂G.μ| ∂G.μ) *
          ENNReal.ofReal (Cu / Vx) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ (P * M * ∫⁻ z in B, ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ) *
          ENNReal.ofReal (Cu / Vx) := mul_le_mul' hPA le_rfl
    _ = P * M * ∫⁻ z in B, ENNReal.ofReal (Cu / Vx) *
          ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
    _ ≤ P * M * ∫⁻ z in B, ENNReal.ofReal (Cu / Cl) * ENNReal.ofReal (G.p t x z) *
          ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ := by
        refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
        refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun z hz => ?_)
        exact mul_le_mul' (hlow z hz) le_rfl
    _ = ENNReal.ofReal (Cu / Cl) * P * M * ∫⁻ z in B,
          ENNReal.ofReal (G.p t x z) * ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ := by
        simp_rw [mul_assoc (ENNReal.ofReal (Cu / Cl))]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring

/-- **Lemma `weighted-heat-Poincare`, Steps 2–3**: from the inequality of Step 1
(`hstep1`, paper (weighted-Poincare-before) with `a = f_B`), the absorption of the part of
`∫ φρ/W` outside `B = B(x,R√t)` (where `W ≥ 1 + R`, `C₁/(1+R)² ≤ c/2`) and Step 3
(`weighted_local`) give `P_t(W|f - f_B|)(x) ≤ C √t P_t(√Γ(f))(x)`.
Here `W(z) = 1 + d(x,z)/√t`, `ρ = p_t(x,·)`. -/
theorem weighted_poincare_of_step1 {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2)
    (hLY : G.LY A Λ δ) {x : X} {t R c C₁ : ℝ} (ht : 0 < t) (hΛt : Λ * t ≤ 1) (hR : 1 ≤ R)
    (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hRc : C₁ / (1 + R) ^ 2 ≤ c / 2) {f : X → ℝ}
    (hfm : Measurable f) (hf : G.Floc (ball x (R * Real.sqrt t)) f)
    (hfB : IntegrableOn f (ball x (R * Real.sqrt t)) G.μ)
    (hstep1 : ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal (1 + dist x z / Real.sqrt t) *
          ENNReal.ofReal |f z - ⨍ y in ball x (R * Real.sqrt t), f y ∂G.μ| *
          ENNReal.ofReal (G.p t x z) ∂G.μ ≤
        ENNReal.ofReal (C₁ * Real.sqrt t) *
          ∫⁻ z, ENNReal.ofReal (G.p t x z) * ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ +
        ENNReal.ofReal C₁ * ∫⁻ z, ENNReal.ofReal |f z - ⨍ y in ball x (R * Real.sqrt t), f y ∂G.μ| *
          ENNReal.ofReal (G.p t x z) * ENNReal.ofReal (1 / (1 + dist x z / Real.sqrt t)) ∂G.μ)
    (hfinite : ∫⁻ z, ENNReal.ofReal (1 + dist x z / Real.sqrt t) *
          ENNReal.ofReal |f z - ⨍ y in ball x (R * Real.sqrt t), f y ∂G.μ| *
          ENNReal.ofReal (G.p t x z) ∂G.μ ≠ ⊤) :
    ∫⁻ z, ENNReal.ofReal (1 + dist x z / Real.sqrt t) *
          ENNReal.ofReal |f z - ⨍ y in ball x (R * Real.sqrt t), f y ∂G.μ| *
          ENNReal.ofReal (G.p t x z) ∂G.μ ≤
      ENNReal.ofReal (2 / c) * (ENNReal.ofReal (C₁ * Real.sqrt t) +
        ENNReal.ofReal C₁ * (ENNReal.ofReal ((2 ^ (A / δ) * Real.exp (1 / δ + δ)) /
          (θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * R ^ 2 / 2) /
            (4 * Real.sqrt (vg A δ θ (1 + R) (1 + R))))) *
        ENNReal.ofReal (8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) * (R * Real.sqrt t)) *
        (ENNReal.ofReal (vg A δ θ (12 * lam A δ * R) (3 * R)) *
          ENNReal.ofReal (vg A δ θ 2 (4 * R))))) *
      ∫⁻ z, ENNReal.ofReal (G.p t x z) * ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hWL := G.weighted_local hA hΛ hδ hθ hθ4 hθA hLY ht hΛt hR hfm hf hfB
  set B := ball x (R * Real.sqrt t) with hB
  set a := ⨍ y in B, f y ∂G.μ with ha
  set Kc := ENNReal.ofReal ((2 ^ (A / δ) * Real.exp (1 / δ + δ)) /
          (θ ^ (A / δ) * Real.exp (-(1 / δ) - δ * R ^ 2 / 2) /
            (4 * Real.sqrt (vg A δ θ (1 + R) (1 + R))))) *
        ENNReal.ofReal (8 * (4 * (1 + 2 * Real.sqrt A) / m0 A δ) * (R * Real.sqrt t)) *
        (ENNReal.ofReal (vg A δ θ (12 * lam A δ * R) (3 * R)) *
          ENNReal.ofReal (vg A δ θ 2 (4 * R))) with hKc
  set I := ∫⁻ z, ENNReal.ofReal (G.p t x z) * ENNReal.ofReal (Real.sqrt (G.Γ f z)) ∂G.μ
  set Xw := ∫⁻ z, ENNReal.ofReal (1 + dist x z / Real.sqrt t) * ENNReal.ofReal |f z - a| *
          ENNReal.ofReal (G.p t x z) ∂G.μ with hXw
  set JB := ∫⁻ z in B, ENNReal.ofReal |f z - a| * ENNReal.ofReal (G.p t x z) ∂G.μ with hJB
  have hW1 : ∀ z, 1 ≤ 1 + dist x z / Real.sqrt t := fun z => by
    have := div_nonneg (dist_nonneg (x := x) (y := z)) hs.le; linarith
  have hR0 : 0 < 1 + R := by linarith
  -- the part of `∫ φρ/W` in `B`
  have hBpart : ∫⁻ z in B, ENNReal.ofReal |f z - a| * ENNReal.ofReal (G.p t x z) *
      ENNReal.ofReal (1 / (1 + dist x z / Real.sqrt t)) ∂G.μ ≤ JB := by
    refine lintegral_mono fun z => ?_
    have : ENNReal.ofReal (1 / (1 + dist x z / Real.sqrt t)) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr ((div_le_one (by linarith [hW1 z])).mpr (hW1 z))
    calc _ ≤ ENNReal.ofReal |f z - a| * ENNReal.ofReal (G.p t x z) * 1 :=
          mul_le_mul' le_rfl this
      _ = _ := mul_one _
  -- the part outside `B`
  have hCpart : ∫⁻ z in Bᶜ, ENNReal.ofReal |f z - a| * ENNReal.ofReal (G.p t x z) *
      ENNReal.ofReal (1 / (1 + dist x z / Real.sqrt t)) ∂G.μ ≤
      ENNReal.ofReal (1 / (1 + R) ^ 2) * Xw := by
    calc _ ≤ ∫⁻ z in Bᶜ, ENNReal.ofReal (1 / (1 + R) ^ 2) *
          (ENNReal.ofReal (1 + dist x z / Real.sqrt t) * ENNReal.ofReal |f z - a| *
            ENNReal.ofReal (G.p t x z)) ∂G.μ := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball.compl).mpr
            (Eventually.of_forall fun z hz => ?_))
          have hzB : R * Real.sqrt t ≤ dist x z := by
            rw [mem_compl_iff, mem_ball, not_lt, dist_comm] at hz; exact hz
          have hWz : 1 + R ≤ 1 + dist x z / Real.sqrt t := by
            have : R ≤ dist x z / Real.sqrt t := (le_div_iff₀ hs).mpr hzB
            linarith
          have hw : 1 / (1 + dist x z / Real.sqrt t) ≤
              1 / (1 + R) ^ 2 * (1 + dist x z / Real.sqrt t) := by
            rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by positivity)]
            nlinarith
          calc ENNReal.ofReal |f z - a| * ENNReal.ofReal (G.p t x z) *
                ENNReal.ofReal (1 / (1 + dist x z / Real.sqrt t))
              ≤ ENNReal.ofReal |f z - a| * ENNReal.ofReal (G.p t x z) *
                ENNReal.ofReal (1 / (1 + R) ^ 2 * (1 + dist x z / Real.sqrt t)) :=
                mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hw)
            _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; ring
      _ ≤ ∫⁻ z, ENNReal.ofReal (1 / (1 + R) ^ 2) *
          (ENNReal.ofReal (1 + dist x z / Real.sqrt t) * ENNReal.ofReal |f z - a| *
            ENNReal.ofReal (G.p t x z)) ∂G.μ := setLIntegral_le_lintegral _ _
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hsplit := lintegral_add_compl (μ := G.μ) (fun z => ENNReal.ofReal |f z - a| *
      ENNReal.ofReal (G.p t x z) * ENNReal.ofReal (1 / (1 + dist x z / Real.sqrt t)))
      (measurableSet_ball (x := x) (ε := R * Real.sqrt t))
  have hcoef : ENNReal.ofReal C₁ * ENNReal.ofReal (1 / (1 + R) ^ 2) ≤ ENNReal.ofReal (c / 2) := by
    rw [← ENNReal.ofReal_mul hC₁, mul_one_div]; exact ENNReal.ofReal_le_ofReal hRc
  have hmain : ENNReal.ofReal c * Xw ≤ (ENNReal.ofReal (C₁ * Real.sqrt t) * I +
      ENNReal.ofReal C₁ * JB) + ENNReal.ofReal (c / 2) * Xw := by
    calc ENNReal.ofReal c * Xw ≤ ENNReal.ofReal (C₁ * Real.sqrt t) * I + ENNReal.ofReal C₁ *
          (JB + ENNReal.ofReal (1 / (1 + R) ^ 2) * Xw) := by
          refine hstep1.trans (add_le_add le_rfl (mul_le_mul' le_rfl ?_))
          rw [← hsplit]; exact add_le_add hBpart hCpart
      _ = (ENNReal.ofReal (C₁ * Real.sqrt t) * I + ENNReal.ofReal C₁ * JB) +
          (ENNReal.ofReal C₁ * ENNReal.ofReal (1 / (1 + R) ^ 2)) * Xw := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul' hcoef le_rfl)
  have hhalf : ENNReal.ofReal c * Xw = ENNReal.ofReal (c / 2) * Xw + ENNReal.ofReal (c / 2)
    * Xw := by
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 2; ring
  have hfin2 : ENNReal.ofReal (c / 2) * Xw ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite
  have h2 : ENNReal.ofReal (c / 2) * Xw ≤
      ENNReal.ofReal (C₁ * Real.sqrt t) * I + ENNReal.ofReal C₁ * JB := by
    rw [hhalf] at hmain
    exact ENNReal.le_of_add_le_add_right hfin2 hmain
  have hJB : JB ≤ Kc * I := by
    refine hWL.trans (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
  have h21 : ENNReal.ofReal (2 / c) * ENNReal.ofReal (c / 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [show 2 / c * (c / 2) = 1 by field_simp, ENNReal.ofReal_one]
  calc Xw = ENNReal.ofReal (2 / c) * (ENNReal.ofReal (c / 2) * Xw) := by
        rw [← mul_assoc, h21, one_mul]
    _ ≤ ENNReal.ofReal (2 / c) * (ENNReal.ofReal (C₁ * Real.sqrt t) * I +
          ENNReal.ofReal C₁ * (Kc * I)) :=
        mul_le_mul' le_rfl (h2.trans (add_le_add le_rfl (mul_le_mul' le_rfl hJB)))
    _ = _ := by ring

end BKernel

end LiYau
