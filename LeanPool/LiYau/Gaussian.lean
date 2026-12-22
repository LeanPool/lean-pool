/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Moment

/-!
# Gaussian heat kernel bounds (paper, Theorem A(c))
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric

namespace LiYau

namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : GradientKernel X)

omit [SecondCountableTopology X] [GeodesicSpace X] in
/-- On-diagonal lower bound at the retention time (paper, Lemma `on-diagonal`), unconditional:
with `t_r = θ r² / (1 + √Λ r)`, `1 ≤ 4 V(x,r) p_{2 t_r}(x,x)`. -/
lemma diag_lower {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ) (x : X) {r : ℝ} (hr : 0 < r) :
    1 ≤ 4 * G.V x r * G.p (2 * (θ * r ^ 2 / (1 + Real.sqrt Λ * r))) x x := by
  set L := Real.sqrt Λ
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  set tr := θ * r ^ 2 / (1 + L * r) with htr
  have h1Lr : 0 < 1 + L * r := by positivity
  have htr0 : 0 < tr := by positivity
  have htr_le : tr ≤ θ * r ^ 2 := div_le_self (by positivity) (by nlinarith)
  have hLtr : L * tr ≤ θ * r := by
    rw [htr, mul_div_assoc', div_le_iff₀ h1Lr]; nlinarith [mul_nonneg hL0 hr.le]
  have hsqrt : Real.sqrt (A * tr) ≤ Real.sqrt (A * θ) * r := by
    calc Real.sqrt (A * tr) ≤ Real.sqrt (A * θ * r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (A * θ) * r := by
          rw [Real.sqrt_mul (mul_nonneg hA.le hθ.le), Real.sqrt_sq hr.le]
  obtain ⟨hcons, hI, hmom⟩ := G.moment hA hΛ hδ hLY htr0 x
  have hmomr : ∫ z, dist x z * G.p tr x z ∂G.μ ≤ r / 2 := hmom.trans (by nlinarith)
  exact G.on_diagonal htr0 hr x (G.half_mass_in_ball
    (fun t ht x => G.conservative hA hΛ hδ hLY ht x)
    htr0 hr x hI hmomr)

/-- One-sided Gaussian lower bound. -/
lemma gaussian_lower_one {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    (2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ) / (4 * G.V x (Real.sqrt t)) *
      Real.exp (-(Λ * t / δ) - δ * dist x y ^ 2 / (2 * t)) ≤ G.p t x y := by
  set r := Real.sqrt t with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr ht
  have hrr : r ^ 2 = t := Real.sq_sqrt ht.le
  set L := Real.sqrt Λ
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hLt : Real.sqrt (Λ * t) = L * r := Real.sqrt_mul hΛ t
  set s := θ * r ^ 2 / (1 + L * r) with hs
  have h1 : 0 < 1 + L * r := by positivity
  have hs0 : 0 < s := by positivity
  have hdiag := G.diag_lower hA hΛ hδ hθ hθA hLY x hr0
  have h2s : 2 * s ≤ t / 2 := by
    rw [hs, ← hrr]
    rw [show 2 * (θ * r ^ 2 / (1 + L * r)) = 2 * θ * r ^ 2 / (1 + L * r) by ring,
      div_le_iff₀ h1]
    nlinarith [mul_nonneg hL0 hr0.le, sq_nonneg r]
  have hVx := G.V_pos x hr0
  have hP0 := G.pos (2 * s) (by positivity) x x
  -- Harnack between (2s, x) and (t, y), first variable moving
  have hH := G.kernel_harnack_of_LY hδ hLY (s := 2 * s) (t := t) (by positivity) (by linarith) x y x
  rw [G.symm t y x] at hH
  set K := (t / (2 * s)) ^ (A / δ) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  have hexp : Λ * (t - 2 * s) / δ + δ * dist x y ^ 2 / (4 * (t - 2 * s)) ≤
      Λ * t / δ + δ * dist x y ^ 2 / (2 * t) := by
    have e1 : Λ * (t - 2 * s) / δ ≤ Λ * t / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le; nlinarith
    have e2 : δ * dist x y ^ 2 / (4 * (t - 2 * s)) ≤ δ * dist x y ^ 2 / (2 * t) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
    linarith
  have hH' : G.p (2 * s) x x ≤ G.p t x y * K * Real.exp (Λ * t / δ + δ * dist x y ^ 2 / (2 * t)) :=
    hH.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      (mul_nonneg (G.pos t ht x y).le hK0.le))
  -- the ratio
  have hratio : (2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ) = K⁻¹ := by
    rw [hK, ← Real.inv_rpow (by positivity), inv_div, hLt]
    congr 1; rw [hs, ← hrr]; field_simp
  rw [hratio]
  have hdiag' : 1 / (4 * G.V x r) ≤ G.p (2 * s) x x := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have := hdiag'.trans hH'
  rw [show -(Λ * t / δ) - δ * dist x y ^ 2 / (2 * t) = -(Λ * t / δ + δ * dist x y ^ 2 / (2 * t))
    by ring, Real.exp_neg]
  have hE := Real.exp_pos (Λ * t / δ + δ * dist x y ^ 2 / (2 * t))
  rw [div_le_iff₀ (by positivity)] at this
  calc K⁻¹ / (4 * G.V x r) * (Real.exp (Λ * t / δ + δ * dist x y ^ 2 / (2 * t)))⁻¹
      = 1 / (4 * G.V x r * K * Real.exp (Λ * t / δ + δ * dist x y ^ 2 / (2 * t))) := by
        field_simp
    _ ≤ G.p t x y := by
        rw [div_le_iff₀ (by positivity)]; nlinarith

/-- Paper, Theorem A(c), Gaussian lower bound (explicit constants):
`p_t(x,y) ≥ (2θ/(1+√(Λt)))^{A/δ} / (4 √(V(x,√t) V(y,√t))) · exp(-Λt/δ - δ d(x,y)²/(2t))`.
With `1 + √a ≤ 2 eᵃ` this gives `c e^{-CΛt - C d²/t} / √(V V)`. -/
theorem gaussian_lower {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    (2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ) /
      (4 * Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t))) *
      Real.exp (-(Λ * t / δ) - δ * dist x y ^ 2 / (2 * t)) ≤ G.p t x y := by
  have hr0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hVx := G.V_pos x hr0
  have hVy := G.V_pos y hr0
  have h1 := G.gaussian_lower_one hA hΛ hδ hθ hθ4 hθA hLY ht x y
  have h2 := G.gaussian_lower_one hA hΛ hδ hθ hθ4 hθA hLY ht y x
  rw [dist_comm y x, G.symm t y x] at h2
  set c := (2 * θ / (1 + Real.sqrt (Λ * t))) ^ (A / δ) *
    Real.exp (-(Λ * t / δ) - δ * dist x y ^ 2 / (2 * t)) with hc
  have hc0 : 0 ≤ c := mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  set a := G.V x (Real.sqrt t); set b := G.V y (Real.sqrt t)
  have h1' : c ≤ G.p t x y * (4 * a) := by
    have : c / (4 * a) ≤ G.p t x y := by rw [hc]; rw [div_mul_eq_mul_div] at h1; exact h1
    rwa [div_le_iff₀ (by positivity)] at this
  have h2' : c ≤ G.p t x y * (4 * b) := by
    have : c / (4 * b) ≤ G.p t x y := by rw [hc]; rw [div_mul_eq_mul_div] at h2; exact h2
    rwa [div_le_iff₀ (by positivity)] at this
  have hsq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hs0 : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (by positivity)
  have hp := (G.pos t ht x y).le
  rw [div_mul_eq_mul_div, ← hc, div_le_iff₀ (by positivity)]
  -- c² ≤ 16 p² a b, hence c ≤ 4 p √(ab)
  have hc2 : c ^ 2 ≤ (G.p t x y * (4 * Real.sqrt (a * b))) ^ 2 := by
    have e : (G.p t x y * (4 * Real.sqrt (a * b))) ^ 2 = 16 * (G.p t x y ^ 2 * (a * b)) := by
      rw [mul_pow, mul_pow, hsq]; ring
    rw [e]; nlinarith [mul_le_mul h1' h2' hc0 (by positivity)]
  exact (pow_le_pow_iff_left₀ hc0 (by positivity) two_ne_zero).mp hc2

end GradientKernel

end LiYau
