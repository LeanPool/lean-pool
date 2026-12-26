/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import LeanPool.LiYau.Temporal

/-!
# Proposition `local-mechanism` (paper, Section 5.3, `sec:local-mechanism`)

From (H) and (G) for nonnegative solutions on subcylinders of `Qbar_R(t₀,x₀)`, every positive
solution `u` satisfies `Γ(log u(s)) - δ ∂ₜ log u(s) ≤ δ(4θ₀ + 16b²)/R²` a.e. on `B(x₀,R/4)`
for `s ∈ (t₀ - R²/16, t₀]`, `δ = max(1, 9C_Γ²)`.

The input `hTI` encodes Step 2 of the paper for regular solutions: from
`u(s) = e^{-θh}u(s-h) + ∫₀ʰ e^{-θσ} w(s-σ) dσ` in `𝓕` (Definition `regular-solution`(b)),
sublinearity of `√Γ` and its contraction property (Γ-calculus) give
`√Γ(u(s)) ≤ e^{-θh}√Γ(u(s-h)) + ∫₀ʰ e^{-θσ} φ(σ) dσ · w(s)` whenever
`√Γ(w(s-σ)) ≤ φ(σ) w(s)` for each `σ` (testing against nonnegative `L²` functions).
-/

@[expose] public section

open Set Metric Filter Topology MeasureTheory

namespace LiYau



/-- `∫₀ʰ e^{-θσ} C σ^{-1/2} dσ ≤ 2C√h`. -/
lemma integral_exp_rpow_le {θ h C : ℝ} (hθ : 0 ≤ θ) (hh : 0 < h) (hC : 0 ≤ C) :
    ∫ σ in (0 : ℝ)..h, Real.exp (-(θ * σ)) * (C * σ ^ (-(1 / 2 : ℝ))) ≤ 2 * C * Real.sqrt h := by
  have hi : IntervalIntegrable (fun σ : ℝ => C * σ ^ (-(1 / 2 : ℝ))) volume 0 h :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul C
  have hi2 : IntervalIntegrable (fun σ : ℝ => Real.exp (-(θ * σ)) * (C * σ ^ (-(1 / 2 : ℝ))))
      volume 0 h :=
    hi.continuousOn_mul (by fun_prop)
  calc ∫ σ in (0 : ℝ)..h, Real.exp (-(θ * σ)) * (C * σ ^ (-(1 / 2 : ℝ)))
      ≤ ∫ σ in (0 : ℝ)..h, C * σ ^ (-(1 / 2 : ℝ)) := by
        refine intervalIntegral.integral_mono_on hh.le hi2 hi fun σ hσ => ?_
        have h1 : Real.exp (-(θ * σ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hσ.1])
        have h2 : 0 ≤ C * σ ^ (-(1 / 2 : ℝ)) := mul_nonneg hC (Real.rpow_nonneg hσ.1 _)
        nlinarith
    _ = 2 * C * Real.sqrt h := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
          Real.sqrt_eq_rpow]
        norm_num
        ring

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X]

/-- Covering: a property holding a.e. on each ball `B(z,ε)`, `z ∈ B(x₀,ρ)`, holds a.e. on
`B(x₀,ρ)`. -/
lemma ae_ball_cover (μ : Measure X) {x0 : X} {ρ ε : ℝ} (hε : 0 < ε) {P : X → Prop}
    (h : ∀ z ∈ ball x0 ρ, ∀ᵐ y ∂μ.restrict (ball z ε), P y) :
    ∀ᵐ y ∂μ.restrict (ball x0 ρ), P y := by
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : ball x0 ρ => ball (z : X) ε) (fun z => isOpen_ball)
  have : Countable T := hT.to_subtype
  have hall : ∀ᵐ y ∂μ, ∀ z : T, y ∈ ball ((z : ball x0 ρ) : X) ε → P y :=
    ae_all_iff.mpr fun z => (ae_restrict_iff' measurableSet_ball).mp (h z z.val.property)
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [hall] with y hy hyB
  have : y ∈ ⋃ i ∈ T, ball (i : X) ε := by
    rw [hTU]; exact mem_iUnion.mpr ⟨⟨y, hyB⟩, mem_ball_self hε⟩
  obtain ⟨i, hiT, hyi⟩ := mem_iUnion₂.mp this
  exact hy ⟨i, hiT⟩ hyi

/-- The optimization in `h` (Step 3): if `G ≤ C(h^{-1/2} + 2E h^{1/2})` for all rational
`h ∈ (0, h₁]`, then `G² ≤ 9C²(E + 1/h₁)`. -/
lemma optimize_h {G E C h1 : ℝ} (hG : 0 ≤ G) (hE : 0 ≤ E) (hC : 0 ≤ C) (hh1 : 0 < h1)
    (h : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) ≤ h1 →
      G ≤ C * (1 / Real.sqrt q + 2 * E * Real.sqrt q)) :
    G ^ 2 ≤ 9 * C ^ 2 * (E + 1 / h1) := by
  set A := E + 1 / h1 with hA
  have hA0 : 0 < A := by have : 0 < 1 / h1 := by positivity
                         linarith
  set hs := 1 / A with hhs
  have hs0 : 0 < hs := by positivity
  have hsh1 : hs ≤ h1 := by
    rw [hhs, div_le_iff₀ hA0]
    have : 1 / h1 * h1 = 1 := by field_simp
    nlinarith
  -- the bound at `hs`, by continuity from rational `q ↑ hs`
  have hk : ContinuousAt (fun x : ℝ => C * (1 / Real.sqrt x + 2 * E * Real.sqrt x)) hs := by
    have : Real.sqrt hs ≠ 0 := (Real.sqrt_pos.mpr hs0).ne'
    fun_prop (disch := assumption)
  have hq : ∀ n : ℕ, ∃ q : ℚ, hs - hs / ((n : ℝ) + 2) < q ∧ (q : ℝ) < hs := fun n =>
    exists_rat_btwn (by have : 0 < hs / ((n : ℝ) + 2) := by positivity
                        linarith)
  choose q hq1 hq2 using hq
  have hqlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 hs) := by
    have h1 : Tendsto (fun n : ℕ => hs - hs / ((n : ℝ) + 2)) atTop (𝓝 (hs - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul hs
      rw [mul_zero] at this
      refine (this.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]; ring
    rw [sub_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun n => (hq1 n).le) (fun n => (hq2 n).le)
  have hGs : G ≤ C * (1 / Real.sqrt hs + 2 * E * Real.sqrt hs) := by
    refine ge_of_tendsto (hk.tendsto.comp hqlim) (Eventually.of_forall fun n => ?_)
    have hpos : 0 < (q n : ℝ) := by
      have : hs / ((n : ℝ) + 2) < hs := div_lt_self hs0 (by linarith [n.cast_nonneg (α := ℝ)])
      linarith [hq1 n]
    exact h (q n) hpos ((hq2 n).le.trans hsh1)
  -- evaluate at `hs = 1/A`
  have hsq : Real.sqrt hs = 1 / Real.sqrt A := by
    rw [hhs, Real.sqrt_div' 1 hA0.le, Real.sqrt_one]
  have hSA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA0
  have hAA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA0.le
  have h3 : 1 / Real.sqrt hs + 2 * E * Real.sqrt hs ≤ 3 * Real.sqrt A := by
    rw [hsq, one_div_one_div]
    have : E / Real.sqrt A ≤ Real.sqrt A := by
      rw [div_le_iff₀ hSA, hAA, hA]; have : 0 < 1 / h1 := by positivity
      linarith
    have e : 2 * E * (1 / Real.sqrt A) = 2 * (E / Real.sqrt A) := by ring
    rw [e]; linarith
  have h4 : G ≤ 3 * C * Real.sqrt A := by
    calc G ≤ C * (1 / Real.sqrt hs + 2 * E * Real.sqrt hs) := hGs
      _ ≤ C * (3 * Real.sqrt A) := mul_le_mul_of_nonneg_left h3 hC
      _ = 3 * C * Real.sqrt A := by ring
  have h5 : G ^ 2 ≤ (3 * C * Real.sqrt A) ^ 2 := pow_le_pow_left₀ hG h4 2
  calc G ^ 2 ≤ (3 * C * Real.sqrt A) ^ 2 := h5
    _ = 9 * C ^ 2 * A := by rw [mul_pow, Real.sq_sqrt hA0.le]; ring

lemma theta0_nonneg {b CH : ℝ} (hCH : 1 ≤ CH) : 0 ≤ theta0 b CH := by
  unfold theta0
  set l := 1 - 1 / CH with hl
  have hCH0 : 0 < CH := by linarith
  have hl0 : 0 ≤ l := by
    have : 1 / CH ≤ 1 := (div_le_one hCH0).mpr hCH; linarith
  have hl1 : l < 1 := by have : 0 < 1 / CH := by positivity
                         linarith
  have hsl0 := Real.sqrt_nonneg l
  have hsl1 : Real.sqrt l < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt hl0 hl1
  set τ := (1 + Real.sqrt l) / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτl : l < τ ^ 2 := by
    have : Real.sqrt l < τ := by rw [hτ]; linarith
    have h2 : Real.sqrt l ^ 2 < τ ^ 2 := pow_lt_pow_left₀ this hsl0 two_ne_zero
    rwa [Real.sq_sqrt hl0] at h2
  have hq1 : 0 < 1 - l / τ ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hτl
  positivity

/-- **Proposition `local-mechanism`.** -/
theorem local_mechanism_compact (μ : Measure X) (Γ : (X → ℝ) → X → ℝ) (hΓ0 : ∀ f y, 0 ≤ Γ f y)
    {b CH CG η R t0 : ℝ} {x0 : X} (hb : 1 ≤ b) (hCH : 1 ≤ CH) (hCG : 0 ≤ CG) (hη : 0 < η)
    (hR : 0 < R) (compact : IsCompact (cyl t0 x0 R)) {u ut : ℝ → X → ℝ}
    (hpos : ∀ q ∈ cyl t0 x0 R, 0 < u q.1 q.2)
    (hcu : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (cyl t0 x0 R))
    (hcut : ContinuousOn (fun q : ℝ × X => ut q.1 q.2) (cyl t0 x0 R))
    (hder : ∀ q ∈ cyl t0 x0 R, HasDerivAt (fun t => u t q.2) (ut q.1 q.2) q.1)
    (hHu : ∀ s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R → u (s - h) z ≤ CH * u s z)
    (hHw : ∀ m s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      (∀ q ∈ cyl s z (b * Real.sqrt h), 0 ≤ ut q.1 q.2 + m * u q.1 q.2) →
      ut (s - h) z + m * u (s - h) z ≤ CH * (ut s z + m * u s z))
    (hGu : ∀ s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      ∀ᵐ y ∂μ.restrict (ball z (η * Real.sqrt h)),
        Real.sqrt (Γ (u (s - h)) y) ≤ CG / Real.sqrt h * u s y)
    (hGw : ∀ m s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      (∀ q ∈ cyl s z (b * Real.sqrt h), 0 ≤ ut q.1 q.2 + m * u q.1 q.2) →
      ∀ᵐ y ∂μ.restrict (ball z (η * Real.sqrt h)),
        Real.sqrt (Γ (fun y => ut (s - h) y + m * u (s - h) y) y) ≤
          CG / Real.sqrt h * (ut s y + m * u s y))
    {s : ℝ} (hs1 : t0 - R ^ 2 / 16 < s) (hs2 : s ≤ t0)
    (hTI : ∀ θ h, 0 ≤ θ → 0 < h → t0 - R ^ 2 / 4 ≤ s - h → ∀ φ : ℝ → ℝ,
      IntervalIntegrable φ volume 0 h → (∀ σ ∈ Ioc 0 h, 0 ≤ φ σ) → AntitoneOn φ (Ioc 0 h) →
      (∀ y ∈ ball x0 (R / 4), 0 ≤ ut s y + θ * u s y) →
      (∀ σ ∈ Ioc 0 h, ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)),
        Real.sqrt (Γ (fun y => ut (s - σ) y + θ * u (s - σ) y) y) ≤
          φ σ * (ut s y + θ * u s y)) →
      ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)), Real.sqrt (Γ (u s) y) ≤
        Real.exp (-(θ * h)) * Real.sqrt (Γ (u (s - h)) y) +
          (∫ σ in (0 : ℝ)..h, Real.exp (-(θ * σ)) * φ σ) * (ut s y + θ * u s y))
    (hchain : ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)),
      Γ (fun y => Real.log (u s y)) y = Γ (u s) y / u s y ^ 2) :
    ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)),
      Γ (fun y => Real.log (u s y)) y - max 1 (9 * CG ^ 2) * (ut s y / u s y) ≤
        max 1 (9 * CG ^ 2) * (4 * theta0 b CH + 16 * b ^ 2) / R ^ 2 := by
  have hb0 : 0 < b := by linarith
  have hθ00 := theta0_nonneg (b := b) hCH
  set θ := 4 * theta0 b CH / R ^ 2 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  -- Step 1: `w = uₜ + θu ≥ 0` on `Qbar_{R/2}`
  have hw : ∀ q ∈ cyl t0 x0 (R / 2), 0 ≤ ut q.1 q.2 + θ * u q.1 q.2 := by
    intro q hq
    have ht := temporal_on_cylinder hb hCH hR compact hpos hcu hcut hder hHu hHw
      (by positivity : 0 < R / 2) (by linarith) hq
    have hu := hpos q (cyl_mono (by positivity) (by linarith) hq)
    have e : theta0 b CH / (R - R / 2) ^ 2 = θ := by
      rw [hθ]; field_simp; ring
    rw [e] at ht
    have := (le_div_iff₀ hu).mp ht
    linarith
  set h1 := R ^ 2 / (16 * b ^ 2) with hh1
  have hh10 : 0 < h1 := by positivity
  have hsub : ∀ h, 0 < h → h ≤ h1 → ∀ z ∈ ball x0 (R / 4),
      cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 (R / 2) := by
    intro h hh hhh z hz
    have hbh2 : (b * Real.sqrt h) ^ 2 ≤ R ^ 2 / 16 := by
      rw [mul_pow, Real.sq_sqrt hh.le]
      have : b ^ 2 * h ≤ b ^ 2 * h1 := mul_le_mul_of_nonneg_left hhh (sq_nonneg b)
      have e : b ^ 2 * h1 = R ^ 2 / 16 := by rw [hh1]; field_simp
      linarith
    have hbh0 : 0 ≤ b * Real.sqrt h := by positivity
    have hbh : b * Real.sqrt h ≤ R / 4 := by nlinarith
    rintro ⟨s', y⟩ ⟨⟨h1', h2'⟩, h3'⟩
    rw [mem_ball] at hz; rw [mem_closedBall] at h3'
    refine ⟨⟨by nlinarith, by linarith⟩, mem_closedBall.mpr (by linarith [dist_triangle y z x0])⟩
  have hsubR : ∀ h, 0 < h → h ≤ h1 → ∀ z ∈ ball x0 (R / 4),
      cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R := fun h hh hhh z hz =>
    (hsub h hh hhh z hz).trans (cyl_mono (by positivity) (by linarith))
  -- (G) for `u` and `w` on `B(x₀,R/4)`
  have hGu' : ∀ h, 0 < h → h ≤ h1 → ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)),
      Real.sqrt (Γ (u (s - h)) y) ≤ CG / Real.sqrt h * u s y := fun h hh hhh =>
    ae_ball_cover μ (by positivity : 0 < η * Real.sqrt h)
      (fun z hz => hGu s z h hh (hsubR h hh hhh z hz))
  have hGw' : ∀ h, 0 < h → h ≤ h1 → ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)),
      Real.sqrt (Γ (fun y => ut (s - h) y + θ * u (s - h) y) y) ≤
        CG / Real.sqrt h * (ut s y + θ * u s y) := fun h hh hhh =>
    ae_ball_cover μ (by positivity : 0 < η * Real.sqrt h)
      (fun z hz => hGw θ s z h hh (hsubR h hh hhh z hz)
        (fun q hq => hw q (hsub h hh hhh z hz hq)))
  -- Step 2: integration in time
  have hstep2 : ∀ h, 0 < h → h ≤ h1 → ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)),
      Real.sqrt (Γ (u s) y) ≤ CG / Real.sqrt h * u s y +
        2 * CG * Real.sqrt h * (ut s y + θ * u s y) := by
    intro h hh hhh
    set φ : ℝ → ℝ := fun σ => CG * σ ^ (-(1 / 2 : ℝ)) with hφ
    have hφi : IntervalIntegrable φ volume 0 h :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul CG
    have hφb : ∀ σ ∈ Ioc 0 h, ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)),
        Real.sqrt (Γ (fun y => ut (s - σ) y + θ * u (s - σ) y) y) ≤
          φ σ * (ut s y + θ * u s y) := by
      intro σ hσ
      have e : CG / Real.sqrt σ = φ σ := by
        change CG / Real.sqrt σ = CG * σ ^ (-(1 / 2 : ℝ))
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hσ.1.le, div_eq_mul_inv]
      rw [← e]
      exact hGw' σ hσ.1 (hσ.2.trans hhh)
    have hsh : t0 - R ^ 2 / 4 ≤ s - h := by
      have hb2 : 1 ≤ b ^ 2 := by nlinarith
      have : h1 ≤ R ^ 2 / 16 := by
        rw [hh1, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg R]
      nlinarith
    have hφ0 : ∀ σ ∈ Ioc 0 h, 0 ≤ φ σ := fun σ hσ =>
      mul_nonneg hCG (Real.rpow_nonneg hσ.1.le _)
    have hφa : AntitoneOn φ (Ioc 0 h) := fun a ha b _ hab =>
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha.1 hab (by norm_num)) hCG
    have hWB : ∀ y ∈ ball x0 (R / 4), 0 ≤ ut s y + θ * u s y := fun y hyB => by
      rw [mem_ball] at hyB
      exact hw (s, y) ⟨⟨by nlinarith, hs2⟩, mem_closedBall.mpr (by linarith)⟩
    have hT := hTI θ h hθ0 hh hsh φ hφi hφ0 hφa hWB hφb
    have hI := integral_exp_rpow_le hθ0 hh hCG
    filter_upwards [hT, hGu' h hh hhh, ae_restrict_mem measurableSet_ball] with y hy1 hy2 hyB
    have hyc : ((s, y) : ℝ × X) ∈ cyl t0 x0 (R / 2) := by
      rw [mem_ball] at hyB
      exact ⟨⟨by nlinarith, hs2⟩, mem_closedBall.mpr (by linarith)⟩
    have hwy := hw (s, y) hyc
    have hE1 : Real.exp (-(θ * h)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsq := Real.sqrt_nonneg (Γ (u (s - h)) y)
    calc Real.sqrt (Γ (u s) y) ≤ Real.exp (-(θ * h)) * Real.sqrt (Γ (u (s - h)) y) +
          (∫ σ in (0 : ℝ)..h, Real.exp (-(θ * σ)) * φ σ) * (ut s y + θ * u s y) := hy1
      _ ≤ 1 * (CG / Real.sqrt h * u s y) + 2 * CG * Real.sqrt h * (ut s y + θ * u s y) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right hI hwy)
          exact mul_le_mul hE1 hy2 hsq zero_le_one
      _ = _ := by ring
  -- all rational steps
  have hall : ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)), ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) ≤ h1 →
      Real.sqrt (Γ (u s) y) ≤ CG / Real.sqrt q * u s y +
        2 * CG * Real.sqrt q * (ut s y + θ * u s y) := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) ≤ h1
    · filter_upwards [hstep2 q hq.1 hq.2] with y hy _ _ using hy
    · exact Eventually.of_forall fun y h1' h2' => absurd ⟨h1', h2'⟩ hq
  -- Step 3: optimization
  filter_upwards [hall, hchain, ae_restrict_mem measurableSet_ball] with y hy hc hyB
  have hyc : ((s, y) : ℝ × X) ∈ cyl t0 x0 (R / 2) := by
    rw [mem_ball] at hyB
    exact ⟨⟨by nlinarith, hs2⟩, mem_closedBall.mpr (by linarith)⟩
  have hu := hpos (s, y) (cyl_mono (by positivity) (by linarith) hyc)
  have hwy := hw (s, y) hyc
  set E := ut s y / u s y + θ with hE
  have hE0 : 0 ≤ E := by
    rw [hE]; have : 0 ≤ (ut s y + θ * u s y) / u s y := div_nonneg hwy hu.le
    have e : (ut s y + θ * u s y) / u s y = ut s y / u s y + θ := by field_simp
    linarith
  set G := Real.sqrt (Γ (fun y => Real.log (u s y)) y) with hG
  have hGeq : G = Real.sqrt (Γ (u s) y) / u s y := by
    rw [hG, hc, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hu.le]
  have hopt := optimize_h (G := G) (E := E) (C := CG) (Real.sqrt_nonneg _) hE0 hCG hh10
    (fun q hq1 hq2 => by
      have := hy q hq1 hq2
      rw [hGeq, div_le_iff₀ hu]
      have e : CG * (1 / Real.sqrt q + 2 * E * Real.sqrt q) * u s y =
          CG / Real.sqrt q * u s y + 2 * CG * Real.sqrt q * (ut s y + θ * u s y) := by
        rw [hE]; field_simp
      rw [e]; exact this)
  have hGsq : G ^ 2 = Γ (fun y => Real.log (u s y)) y := by
    rw [hG, Real.sq_sqrt (hΓ0 _ _)]
  rw [← hGsq]
  set δ := max 1 (9 * CG ^ 2) with hδ
  have hδ1 : 9 * CG ^ 2 ≤ δ := le_max_right _ _
  have hA : 0 ≤ E + 1 / h1 := by have : 0 < 1 / h1 := by positivity
                                 linarith
  have h2 : G ^ 2 ≤ δ * (E + 1 / h1) := hopt.trans (mul_le_mul_of_nonneg_right hδ1 hA)
  have e : E + 1 / h1 = ut s y / u s y + (4 * theta0 b CH + 16 * b ^ 2) / R ^ 2 := by
    rw [hE, hθ, hh1]; field_simp; ring
  rw [e] at h2
  have e2 : δ * (4 * theta0 b CH + 16 * b ^ 2) / R ^ 2 =
      δ * ((4 * theta0 b CH + 16 * b ^ 2) / R ^ 2) := by ring
  rw [e2]
  linarith

variable [ProperSpace X]

/-- **Proposition `local-mechanism`.** -/
theorem local_mechanism (μ : Measure X) (Γ : (X → ℝ) → X → ℝ) (hΓ0 : ∀ f y, 0 ≤ Γ f y)
    {b CH CG η R t0 : ℝ} {x0 : X} (hb : 1 ≤ b) (hCH : 1 ≤ CH) (hCG : 0 ≤ CG) (hη : 0 < η)
    (hR : 0 < R) {u ut : ℝ → X → ℝ}
    (hpos : ∀ q ∈ cyl t0 x0 R, 0 < u q.1 q.2)
    (hcu : ContinuousOn (fun q : ℝ × X => u q.1 q.2) (cyl t0 x0 R))
    (hcut : ContinuousOn (fun q : ℝ × X => ut q.1 q.2) (cyl t0 x0 R))
    (hder : ∀ q ∈ cyl t0 x0 R, HasDerivAt (fun t => u t q.2) (ut q.1 q.2) q.1)
    (hHu : ∀ s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R → u (s - h) z ≤ CH * u s z)
    (hHw : ∀ m s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      (∀ q ∈ cyl s z (b * Real.sqrt h), 0 ≤ ut q.1 q.2 + m * u q.1 q.2) →
      ut (s - h) z + m * u (s - h) z ≤ CH * (ut s z + m * u s z))
    (hGu : ∀ s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      ∀ᵐ y ∂μ.restrict (ball z (η * Real.sqrt h)),
        Real.sqrt (Γ (u (s - h)) y) ≤ CG / Real.sqrt h * u s y)
    (hGw : ∀ m s z h, 0 < h → cyl s z (b * Real.sqrt h) ⊆ cyl t0 x0 R →
      (∀ q ∈ cyl s z (b * Real.sqrt h), 0 ≤ ut q.1 q.2 + m * u q.1 q.2) →
      ∀ᵐ y ∂μ.restrict (ball z (η * Real.sqrt h)),
        Real.sqrt (Γ (fun y => ut (s - h) y + m * u (s - h) y) y) ≤
          CG / Real.sqrt h * (ut s y + m * u s y))
    {s : ℝ} (hs1 : t0 - R ^ 2 / 16 < s) (hs2 : s ≤ t0)
    (hTI : ∀ θ h, 0 ≤ θ → 0 < h → t0 - R ^ 2 / 4 ≤ s - h → ∀ φ : ℝ → ℝ,
      IntervalIntegrable φ volume 0 h → (∀ σ ∈ Ioc 0 h, 0 ≤ φ σ) → AntitoneOn φ (Ioc 0 h) →
      (∀ y ∈ ball x0 (R / 4), 0 ≤ ut s y + θ * u s y) →
      (∀ σ ∈ Ioc 0 h, ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)),
        Real.sqrt (Γ (fun y => ut (s - σ) y + θ * u (s - σ) y) y) ≤
          φ σ * (ut s y + θ * u s y)) →
      ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)), Real.sqrt (Γ (u s) y) ≤
        Real.exp (-(θ * h)) * Real.sqrt (Γ (u (s - h)) y) +
          (∫ σ in (0 : ℝ)..h, Real.exp (-(θ * σ)) * φ σ) * (ut s y + θ * u s y))
    (hchain : ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)),
      Γ (fun y => Real.log (u s y)) y = Γ (u s) y / u s y ^ 2) :
    ∀ᵐ y ∂μ.restrict (ball x0 (R / 4)),
      Γ (fun y => Real.log (u s y)) y - max 1 (9 * CG ^ 2) * (ut s y / u s y) ≤
        max 1 (9 * CG ^ 2) * (4 * theta0 b CH + 16 * b ^ 2) / R ^ 2 :=
  local_mechanism_compact μ Γ hΓ0 hb hCH hCG hη hR
    (isCompact_Icc.prod (isCompact_closedBall x0 R))
    hpos hcu hcut hder hHu hHw hGu hGw hs1 hs2 hTI hchain

end LiYau
