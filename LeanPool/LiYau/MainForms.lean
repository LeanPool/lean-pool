/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.TheoremBF
public import LeanPool.LiYau.GradientGaussian

/-!
# Theorems A and B in the exact form of the paper

* `GradientKernel.volume_entropy`: Theorem A(b), (main-entropy):
  `limsup_{R→∞} log V(x,R)/R ≤ √Λ`, stated as `log V(x,R) ≤ (√Λ + ε)R` for all large `R`.
* `GradientKernel.gaussian_lower_paper`, `gaussian_lower_paper'`: Theorem A(c), lower bound,
  `p_t(x,y) ≥ c/√(V(x,√t)V(y,√t)) exp(-CΛt - Cd(x,y)²/t)` with explicit `c`, `C`.
* `CBmain`: one constant `C ≥ 1` for both parts of Theorem B (`gradient_gaussian_main`,
  `theoremB_main`, `theoremB_F_main`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LiYau

lemma exp_shift_le {A δ Λ t s : ℝ} (ha : 0 ≤ A / δ) (hs0 : 0 ≤ s)
    (hsle : s ≤ (1 + Λ * t) / 2) : (1 + s) ^ (A / δ) ≤ Real.exp (A / δ * ((1 + Λ * t) / 2)) := by
  calc (1 + s) ^ (A / δ) ≤ Real.exp s ^ (A / δ) :=
        Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp s]) ha
    _ = Real.exp (s * (A / δ)) := (Real.exp_mul s (A / δ)).symm
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hsle ha])

namespace GradientKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : GradientKernel X)

/-- **Theorem A(b), (main-entropy)**: `limsup_{R→∞} log V(x,R)/R ≤ √Λ`, in the form: for every
`ε > 0`, `log V(x,R) ≤ (√Λ + ε)R` for all sufficiently large `R`. -/
theorem volume_entropy {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ) (x : X) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ R in atTop, Real.log (G.V x R) ≤ (Real.sqrt Λ + ε) * R := by
  have ha0 : 0 ≤ A / δ := (div_pos hA hδ).le
  have hc0 : 0 ≤ δ / (4 * θ) := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.log 4 + A / δ * (Real.log (1 + δ / (4 * θ)) +
      2 * Real.log 2) + 1 / 2 + Real.log (G.V x 1) := ⟨_, rfl⟩
  have hk : 0 < ε / (4 * (A / δ + 1)) := by positivity
  have hlo := Real.isLittleO_log_id_atTop.bound hk
  filter_upwards [hlo, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 * |K| / ε)]
    with R hlog hR1 hRK
  have hR0 : 0 < R := by linarith
  have hV1 := G.V_pos x one_pos
  have hVR := G.V_pos x hR0
  have hvg := G.volume_growth' hA hΛ hδ hθ hθA hLY x one_pos hR1
  rw [div_one] at hvg
  have hb : 0 < 1 + δ / (4 * θ) * R ^ 2 := by positivity
  have hlogV : Real.log (G.V x R) ≤ Real.log 4 + A / δ * Real.log (1 + δ / (4 * θ) * R ^ 2) +
      (Real.sqrt Λ * R + 1 / 2) + Real.log (G.V x 1) := by
    have h := Real.log_le_log hVR hvg
    rw [Real.log_mul (by positivity) hV1.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hb _).ne', Real.log_rpow hb,
      Real.log_exp] at h
    exact h
  have hlog1 : Real.log (1 + δ / (4 * θ) * R ^ 2) ≤
      Real.log (1 + δ / (4 * θ)) + 2 * (Real.log 2 + Real.log R) := by
    have hle : 1 + δ / (4 * θ) * R ^ 2 ≤ (1 + δ / (4 * θ)) * (2 * R) ^ 2 := by
      have h1 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hc0]
    calc _ ≤ Real.log ((1 + δ / (4 * θ)) * (2 * R) ^ 2) := Real.log_le_log hb hle
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          Real.log_mul (by norm_num) hR0.ne']
        push_cast; ring
  have hlogR : Real.log R ≤ ε / (4 * (A / δ + 1)) * R := by
    simp only [Real.norm_eq_abs, id_eq] at hlog
    rw [abs_of_pos hR0] at hlog
    exact (le_abs_self _).trans hlog
  have hak : A / δ * (ε / (4 * (A / δ + 1))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h4 : A / δ * Real.log R ≤ ε / 4 * R := by
    calc A / δ * Real.log R ≤ A / δ * (ε / (4 * (A / δ + 1)) * R) :=
          mul_le_mul_of_nonneg_left hlogR ha0
      _ = A / δ * (ε / (4 * (A / δ + 1))) * R := by ring
      _ ≤ ε / 4 * R := mul_le_mul_of_nonneg_right hak hR0.le
  have hK2 : 2 * |K| ≤ ε * R := by
    rw [div_le_iff₀ hε] at hRK; linarith
  have h5 := mul_le_mul_of_nonneg_left hlog1 ha0
  have hKabs := le_abs_self K
  linarith [hK]

/-- **Theorem A(c), lower bound, in the paper's form** (explicit constants):
`p_t(x,y) ≥ c/√(V(x,√t)V(y,√t)) · exp(-(A/(2δ) + 1/δ)Λt - (δ/2) d(x,y)²/t)` with
`c = (2θ)^{A/δ} e^{-A/(2δ)}/4`. It follows from `gaussian_lower` by `(1+s)^a ≤ e^{as}` and
`√(Λt) ≤ (1+Λt)/2`. -/
theorem gaussian_lower_paper {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    (2 * θ) ^ (A / δ) * Real.exp (-(A / (2 * δ))) / 4 /
        Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) *
      Real.exp (-((A / (2 * δ) + 1 / δ) * Λ * t) - δ / 2 * (dist x y ^ 2 / t)) ≤ G.p t x y := by
  refine le_trans ?_ (G.gaussian_lower hA hΛ hδ hθ hθ4 hθA hLY ht x y)
  have hs0 : 0 ≤ Real.sqrt (Λ * t) := Real.sqrt_nonneg _
  have hss : Real.sqrt (Λ * t) ^ 2 = Λ * t := Real.sq_sqrt (by positivity)
  have hsle : Real.sqrt (Λ * t) ≤ (1 + Λ * t) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (Λ * t) - 1)]
  have ha : 0 ≤ A / δ := (div_pos hA hδ).le
  have hpow := exp_shift_le (Λ := Λ) (t := t) ha hs0 hsle
  have hP : 0 < (1 + Real.sqrt (Λ * t)) ^ (A / δ) := Real.rpow_pos_of_pos (by positivity) _
  have hV : 0 < Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) :=
    Real.sqrt_pos.2 (mul_pos (G.V_pos x (Real.sqrt_pos.2 ht)) (G.V_pos y (Real.sqrt_pos.2 ht)))
  have hE : Real.exp (-(A / (2 * δ))) *
      Real.exp (-((A / (2 * δ) + 1 / δ) * Λ * t) - δ / 2 * (dist x y ^ 2 / t)) *
      (1 + Real.sqrt (Λ * t)) ^ (A / δ) ≤
      Real.exp (-(Λ * t / δ) - δ * dist x y ^ 2 / (2 * t)) := by
    calc _ ≤ Real.exp (-(A / (2 * δ))) *
          Real.exp (-((A / (2 * δ) + 1 / δ) * Λ * t) - δ / 2 * (dist x y ^ 2 / t)) *
          Real.exp (A / δ * ((1 + Λ * t) / 2)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [Real.div_rpow (by positivity) (by positivity)]
  have h2θ : 0 ≤ (2 * θ) ^ (A / δ) := by positivity
  calc (2 * θ) ^ (A / δ) * Real.exp (-(A / (2 * δ))) / 4 /
        Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) *
        Real.exp (-((A / (2 * δ) + 1 / δ) * Λ * t) - δ / 2 * (dist x y ^ 2 / t))
      = (2 * θ) ^ (A / δ) / (4 * Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t))) /
          (1 + Real.sqrt (Λ * t)) ^ (A / δ) *
        (Real.exp (-(A / (2 * δ))) *
          Real.exp (-((A / (2 * δ) + 1 / δ) * Λ * t) - δ / 2 * (dist x y ^ 2 / t)) *
          (1 + Real.sqrt (Λ * t)) ^ (A / δ)) := by
        have hV' := hV.ne'
        have hP' := hP.ne'
        field_simp
    _ ≤ (2 * θ) ^ (A / δ) / (4 * Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t))) /
          (1 + Real.sqrt (Λ * t)) ^ (A / δ) *
        Real.exp (-(Λ * t / δ) - δ * dist x y ^ 2 / (2 * t)) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

/-- **Theorem A(c), lower bound, with one constant `C`** as in the paper:
`p_t(x,y) ≥ c/√(V(x,√t)V(y,√t)) · exp(-CΛt - C d(x,y)²/t)`, `C = max(A/(2δ) + 1/δ, δ/2)`. -/
theorem gaussian_lower_paper' {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) (x y : X) :
    (2 * θ) ^ (A / δ) * Real.exp (-(A / (2 * δ))) / 4 /
        Real.sqrt (G.V x (Real.sqrt t) * G.V y (Real.sqrt t)) *
      Real.exp (-(max (A / (2 * δ) + 1 / δ) (δ / 2) * Λ * t) -
        max (A / (2 * δ) + 1 / δ) (δ / 2) * (dist x y ^ 2 / t)) ≤ G.p t x y := by
  refine le_trans ?_ (G.gaussian_lower_paper hA hΛ hδ hθ hθ4 hθA hLY ht x y)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hΛt : 0 ≤ Λ * t := by positivity
  have hd : 0 ≤ dist x y ^ 2 / t := by positivity
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (A / (2 * δ) + 1 / δ) (δ / 2)) hΛt
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (A / (2 * δ) + 1 / δ) (δ / 2)) hd
  linarith

end GradientKernel

/-- One constant `C ≥ 1` for both parts of Theorem B (the paper's `C`, depending only on `A`,
`δ` and the auxiliary `θ` of Theorem A(b)). -/
noncomputable def CBmain (A δ θ : ℝ) : ℝ := max (ScoreKernel.CGrad A δ θ) (TKernel.CB A δ θ)

lemma one_le_CBmain (A δ θ : ℝ) : 1 ≤ CBmain A δ θ := by
  unfold CBmain ScoreKernel.CGrad
  exact le_trans (by norm_num : (1 : ℝ) ≤ 8) (le_trans (le_max_left _ _) (le_max_left _ _))

lemma one_le_CB (A δ θ : ℝ) : 1 ≤ TKernel.CB A δ θ := by
  unfold TKernel.CB
  exact le_trans (one_le_pow₀ (le_max_left 1 _)) (le_max_left _ _)

lemma CB_exp_le_main (A δ θ : ℝ) {Λ t : ℝ} (hΛt : 0 ≤ Λ * t) :
    TKernel.CB A δ θ * Real.exp (TKernel.CB A δ θ * (Λ * t)) ≤
      CBmain A δ θ * Real.exp (CBmain A δ θ * (Λ * t)) := by
  have h := le_max_right (ScoreKernel.CGrad A δ θ) (TKernel.CB A δ θ)
  exact mul_le_mul h (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h hΛt))
    (Real.exp_pos _).le (le_trans zero_le_one (one_le_CBmain A δ θ))

namespace ScoreKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] (G : ScoreKernel X)

/-- **Theorem B(a)** with the common constant `C = CBmain A δ θ ≥ 1` of Theorem B. -/
theorem gradient_gaussian_main {A δ θ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hLY : G.LY A Λ δ) {t : ℝ} (ht : 0 < t) (y : X) : ∀ᵐ x ∂G.μ,
      Real.sqrt (G.Γ (fun x' => G.p t x' y) x) ≤
        CBmain A δ θ / (Real.sqrt t * G.V y (Real.sqrt t)) *
          Real.exp (CBmain A δ θ * Λ * t - dist x y ^ 2 / (CBmain A δ θ * t)) := by
  obtain ⟨hC0, h⟩ := G.gradient_gaussian_explicit hA hδ hθ hθ4 hθA
  have hCC : CGrad A δ θ ≤ CBmain A δ θ := le_max_left _ _
  have hst : 0 < Real.sqrt t * G.V y (Real.sqrt t) :=
    mul_pos (Real.sqrt_pos.2 ht) (G.V_pos y (Real.sqrt_pos.2 ht))
  filter_upwards [h Λ hΛ hLY t ht y] with x hx
  refine hx.trans (mul_le_mul (div_le_div_of_nonneg_right hCC hst.le) (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (div_nonneg (hC0.le.trans hCC) hst.le))
  have h1 : CGrad A δ θ * Λ * t ≤ CBmain A δ θ * Λ * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hΛ) ht.le
  have h2 : dist x y ^ 2 / (CBmain A δ θ * t) ≤ dist x y ^ 2 / (CGrad A δ θ * t) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hC0 ht) (mul_le_mul_of_nonneg_right hCC ht.le)
  linarith

end ScoreKernel

namespace TKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X] (G : TKernel X)

/-- **Theorem B(b)** (bounded Borel `f ∈ 𝓕_loc(X)`) with the common constant `CBmain A δ θ`. -/
theorem theoremB_main {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) {f : X → ℝ} (hfm : Measurable f)
    (hfF : G.Floc univ f) {Mf : ℝ} (hMf : ∀ z, |f z| ≤ Mf) :
    ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
      ENNReal.ofReal (CBmain A δ θ * Real.exp (CBmain A δ θ * (Λ * t))) *
        ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  filter_upwards [G.theoremB hA hΛ hδ hθ hθ4 hθA hLY ht hfm hfF hMf] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (CB_exp_le_main A δ θ (mul_nonneg hΛ ht.le))) zero_le)

end TKernel

namespace DKernel

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X] [BorelSpace X] (G : DKernel X)

/-- **Theorem B(b)** for every `f ∈ 𝓕`, with the common constant `CBmain A δ θ`. -/
theorem theoremB_F_main {A Λ δ θ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (hθA : θ + 2 * Real.sqrt (A * θ) ≤ 1 / 2) (hLY : G.LY A Λ δ)
    {t : ℝ} (ht : 0 < t) {f : X → ℝ} (hf : G.Fd f) :
    ∀ᵐ x ∂G.μ, ENNReal.ofReal (Real.sqrt (G.Γ (fun z => ∫ y, G.p t z y * f y ∂G.μ) x)) ≤
      ENNReal.ofReal (CBmain A δ θ * Real.exp (CBmain A δ θ * (Λ * t))) *
        ∫⁻ y, ENNReal.ofReal (G.p t x y) * ENNReal.ofReal (Real.sqrt (G.Γ f y)) ∂G.μ := by
  filter_upwards [G.theoremB_F hA hΛ hδ hθ hθ4 hθA hLY ht hf] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (CB_exp_le_main A δ θ (mul_nonneg hΛ ht.le))) zero_le)

end DKernel

end LiYau
