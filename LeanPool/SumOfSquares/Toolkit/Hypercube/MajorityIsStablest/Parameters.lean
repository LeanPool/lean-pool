/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.KernelBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The parameters of the proof of Majority is Stablest

For `0 < ρ < 1` and an error `κ` below `min(ρ/4, arccos ρ/(2π))` (the nontrivial regime):

* the box `[a, 1 - a]`, `a = (1 - √(1 - 2κ))/2`, so `a (1 - a) = κ/2` and `L = 1 - 2a > 1/2`
  (`SoS.MIS.boxA`);
* with `θ = arccos ρ`, the correlations `q = cos(θ - πκ/4)` of the tensorization and
  `R = cos(θ - πκ/2)` of the Bellman function, and the noise rate `r = √(ρ/q)`
  (`SoS.MIS.corrQ`, `SoS.MIS.corrR`, `SoS.MIS.noiseR`), so `ρ < q < R < 1`, `q r² = ρ`, and
  `(arcsin R - arcsin ρ)/(2π) = κ/4`;
* the Bernstein degree `N = max(4, ⌈(1 + 4L/(a (1 - R)))/(1 - q/R)⌉)` (`SoS.MIS.degN`), which
  makes `q exp(2hD) ≤ (1 - 1/N) exp(-2hD) R` for `h = L/N`, `D = 1/(a (1 - R))`
  (`SoS.MIS.hess_condition`);
* the constant `C = (M₄₀ + 4 M₃₁ + 3 M₂₂)/24 ≤ 48/(κ s₀)³`, `s₀ = √(1 - ρ²)`, of the
  fourth-order remainder at correlation `R` (`SoS.MIS.constC`), the influence
  cutoff `d = max(1, ⌈log(4 C L⁴/(3κ))/log(q/ρ)⌉ - 2)`
  (`SoS.MIS.cutoff`), so that the fourth-moment tail is at most `κ/4` (`SoS.MIS.tail_le`), and the
  influence coefficient `γ = (32/3) C L⁴ r⁴ max(1, 3r²)^{2(d - 1)}` (`SoS.MIS.coeffC`).

These are collected in `SoS.MIS.params`. The headline states closed forms instead
(`SoS.MIS.degree`, `SoS.MIS.lowDegree`, `SoS.MIS.influenceCoeff`, and the size `SoS.MIS.size`):
`d₀ = ⌈64/(κ² (1 - ρ)^{3/2})⌉`, `d₁ = ⌈(2/(κ s₀)) log(64/(κ⁴ s₀³))⌉ + 1`, and
`c = 256 · 9^{d₁}/(κ s₀)³`, with `2N + 2 ≤ d₀`, `d ≤ d₁`, and `γ ≤ c`
(`SoS.MIS.two_mul_degN_add_two_le`, `SoS.MIS.cutoff_le`, `SoS.MIS.coeffC_le`).

**Proof.** With `θ = arccos ρ` and `πκ < θ/2`, concavity of `sin` on `[0, π]` gives
`R - q ≥ (3/5) κ s₀`, `q - ρ ≥ κ s₀/2`, and `1 - R ≥ (9/16) (1 - ρ)`; then
`a (1 - R) (R - q) ≥ (27/160) κ² (1 - ρ)^{3/2}`, `log(q/ρ) ≥ κ s₀/2`, and
`C ≤ 5/(6 (a σ(R))³)` with `a σ(R) ≥ (3/8) κ s₀`.
-/

@[expose] public section

namespace SoS

namespace MIS

open Real

/-- The margin `a = (1 - √(1 - 2κ))/2` of the box `[a, 1 - a]`. -/
noncomputable def boxA (κ : ℝ) : ℝ := (1 - √(1 - 2 * κ)) / 2

/-- The correlation `q = cos(arccos ρ - πκ/4)` of the tensorization. -/
noncomputable def corrQ (ρ κ : ℝ) : ℝ := cos (arccos ρ - π * κ / 4)

/-- The correlation `R = cos(arccos ρ - πκ/2)` of the Bellman function. -/
noncomputable def corrR (ρ κ : ℝ) : ℝ := cos (arccos ρ - π * κ / 2)

/-- The noise rate `r = √(ρ/q)`. -/
noncomputable def noiseR (ρ κ : ℝ) : ℝ := √(ρ / corrQ ρ κ)

/-- The degree `N = max(4, ⌈(1 + 4L/(a (1 - R)))/(1 - q/R)⌉)` of the Bernstein polynomial. -/
noncomputable def degN (ρ κ : ℝ) : ℕ :=
  max 4 ⌈(1 + 4 * (1 - 2 * boxA κ) / (boxA κ * (1 - corrR ρ κ))) /
    (1 - corrQ ρ κ / corrR ρ κ)⌉₊

/-- The constant `C = (M₄₀ + 4 M₃₁ + 3 M₂₂)/24` of the fourth-order remainder. -/
noncomputable def constC (ρ κ : ℝ) : ℝ :=
  (bound40 (corrR ρ κ) (boxA κ) + 4 * bound31 (corrR ρ κ) (boxA κ) +
    3 * bound22 (corrR ρ κ) (boxA κ)) / 24

/-- The influence cutoff `d = max(1, ⌈log(4 C L⁴/(3κ))/log(q/ρ)⌉ - 2)` of the proof. -/
noncomputable def cutoff (ρ κ : ℝ) : ℕ :=
  max 1 (⌈log (4 * constC ρ κ * (1 - 2 * boxA κ) ^ 4 / (3 * κ)) / log (corrQ ρ κ / ρ)⌉₊ - 2)

/-- The influence coefficient `γ = (32/3) C L⁴ r⁴ max(1, 3r²)^{2(d - 1)}` of the proof, for the
cutoff `d`. -/
noncomputable def coeffC (ρ κ : ℝ) : ℝ :=
  32 / 3 * constC ρ κ * (1 - 2 * boxA κ) ^ 4 * noiseR ρ κ ^ 4 *
    max 1 (3 * noiseR ρ κ ^ 2) ^ (2 * (cutoff ρ κ - 1))

/-- The degree `d₀ = ⌈64/(κ² (1 - ρ)^{3/2})⌉` of the headline. -/
noncomputable def degree (ρ κ : ℝ) : ℕ := ⌈64 / (κ ^ 2 * ((1 - ρ) * √(1 - ρ)))⌉₊

/-- The influence cutoff `d₁ = ⌈(2/(κ s₀)) log(64/(κ⁴ s₀³))⌉ + 1`, `s₀ = √(1 - ρ²)`, of the
headline. -/
noncomputable def lowDegree (ρ κ : ℝ) : ℕ :=
  ⌈2 / (κ * √(1 - ρ ^ 2)) * log (64 / (κ ^ 4 * √(1 - ρ ^ 2) ^ 3))⌉₊ + 1

/-- The influence coefficient `c = 256 · 9^{d₁}/(κ s₀)³` of the headline. -/
noncomputable def influenceCoeff (ρ κ : ℝ) : ℝ := 256 * 9 ^ lowDegree ρ κ / (κ * √(1 - ρ ^ 2)) ^ 3

/-- The size `2¹² (n + 1) 16ⁿ 64^{d₀} ((1 + c)/ρ)²` of the proof of Majority is Stablest. -/
noncomputable def size (n : ℕ) (ρ κ : ℝ) : ℝ :=
  2 ^ 12 * (n + 1) * 16 ^ n * 64 ^ degree ρ κ * ((1 + influenceCoeff ρ κ) / ρ) ^ 2

variable {ρ κ : ℝ}

section

open SoS.Gaussian.Borell (sigma sigma_pos)

/-! ### Elementary inequalities -/

/-- `c sin θ ≤ sin x` for `0 ≤ c ≤ 1` and `c θ ≤ x ≤ θ < π/2`. -/
private theorem mul_sin_le_sin {c θ x : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ : θ < π / 2)
    (hx : c * θ ≤ x) (hxθ : x ≤ θ) : c * sin θ ≤ sin x := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨hθ0, by linarith [pi_pos]⟩ ⟨le_rfl, pi_pos.le⟩
    hc0 (sub_nonneg.2 hc1) (add_sub_cancel c 1)
  simp only [smul_eq_mul, sin_zero, mul_zero, add_zero] at h
  exact h.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos, mul_nonneg hc0 hθ0])
    (hxθ.trans hθ.le) hx)

/-- `1 - cos y = 2 sin²(y/2)`. -/
private theorem one_sub_cos_eq (y : ℝ) : 1 - cos y = 2 * sin (y / 2) ^ 2 := by
  have h1 := cos_sq (y / 2)
  have h2 := sin_sq_add_cos_sq (y / 2)
  rw [show 2 * (y / 2) = y by ring] at h1
  linarith

/-- `sin (πκ/8) ≥ 0.37 κ` for `0 < κ ≤ 1/4`, from `sin x > x - x³/6`. -/
private theorem sin_pi_mul_div_eight_ge (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 4) :
    37 / 100 * κ ≤ sin (π * κ / 8) := by
  have hx0 : 0 < π * κ / 8 := by positivity
  have hx1 : π * κ / 8 ≤ 1 / 8 := by nlinarith [mul_le_mul_of_nonneg_right pi_le_four hκ0.le]
  have hxl : 3 / 8 * κ ≤ π * κ / 8 := by
    nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le hκ0.le]
  have hsq : (π * κ / 8) ^ 2 ≤ 1 / 64 := by nlinarith
  have hcube : (π * κ / 8) ^ 3 ≤ π * κ / 8 / 64 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hx0.le]
  linarith [sin_gt_sub_cube hx0]

/-- `x y ≤ 1` for `0 ≤ x ≤ 1` and `y ≤ 1`. -/
private theorem mul_le_one_of {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy1 : y ≤ 1) : x * y ≤ 1 := by
  nlinarith

/-! ### The correlations in terms of `θ = arccos ρ` -/

/-- `cos(θ - πκ/2) - cos(θ - πκ/4) ≥ (3/5) κ sin θ`. -/
private theorem cos_sub_cos_ge_three_fifths {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π / 2) (hκ0 : 0 < κ)
    (hκ : κ ≤ 1 / 4) (hπκ : π * κ < θ / 2) :
    3 / 5 * κ * sin θ ≤ cos (θ - π * κ / 2) - cos (θ - π * κ / 4) := by
  have hpk : 0 < π * κ := by positivity
  rw [cos_sub_cos, show (θ - π * κ / 2 + (θ - π * κ / 4)) / 2 = θ - 3 * (π * κ) / 8 by ring,
    show (θ - π * κ / 2 - (θ - π * κ / 4)) / 2 = -(π * κ / 8) by ring, sin_neg]
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [pi_pos])
  have h1 : 13 / 16 * sin θ ≤ sin (θ - 3 * (π * κ) / 8) :=
    mul_sin_le_sin (by norm_num) (by norm_num) hθ0.le hθ (by linarith) (by linarith)
  have h2 := sin_pi_mul_div_eight_ge hκ0 hκ
  nlinarith [mul_le_mul h1 h2 (by positivity) (by linarith), mul_nonneg hκ0.le hs]

/-- `cos(θ - πκ/4) - cos θ ≥ κ sin θ / 2`. -/
private theorem cos_sub_cos_ge_half {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π / 2) (hκ0 : 0 < κ)
    (hκ : κ ≤ 1 / 4)
    (hπκ : π * κ < θ / 2) : κ * sin θ / 2 ≤ cos (θ - π * κ / 4) - cos θ := by
  have hpk : 0 < π * κ := by positivity
  rw [cos_sub_cos, show (θ - π * κ / 4 + θ) / 2 = θ - π * κ / 8 by ring,
    show (θ - π * κ / 4 - θ) / 2 = -(π * κ / 8) by ring, sin_neg]
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [pi_pos])
  have h1 : 15 / 16 * sin θ ≤ sin (θ - π * κ / 8) :=
    mul_sin_le_sin (by norm_num) (by norm_num) hθ0.le hθ (by linarith) (by linarith)
  have h2 := sin_pi_mul_div_eight_ge hκ0 hκ
  nlinarith [mul_le_mul h1 h2 (by positivity) (by linarith), mul_nonneg hκ0.le hs]

/-- `1 - cos(θ - πκ/2) ≥ (9/16)(1 - cos θ)`. -/
private theorem one_sub_cos_ge {θ : ℝ} (hθ : θ < π / 2) (hκ0 : 0 < κ)
    (hπκ : π * κ < θ / 2) : 9 / 16 * (1 - cos θ) ≤ 1 - cos (θ - π * κ / 2) := by
  have hpk : 0 < π * κ := by positivity
  rw [one_sub_cos_eq, one_sub_cos_eq]
  have hs : 0 ≤ sin (θ / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have h : 3 / 4 * sin (θ / 2) ≤ sin ((θ - π * κ / 2) / 2) :=
    mul_sin_le_sin (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
      (by linarith)
  nlinarith [pow_le_pow_left₀ (mul_nonneg (by norm_num) hs) h 2]

/-- `sin(θ - πκ/2) ≥ (3/4) sin θ`. -/
private theorem sin_ge {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ < π / 2) (hκ0 : 0 < κ) (hπκ : π * κ < θ / 2) :
    3 / 4 * sin θ ≤ sin (θ - π * κ / 2) := by
  have hpk : 0 < π * κ := by positivity
  exact mul_sin_le_sin (by norm_num) (by norm_num) hθ0.le hθ (by linarith) (by linarith)

/-! ### The parameters in the regime -/

/-- The regime gives `θ = arccos ρ ∈ (0, π/2)`, `κ < 1/4`, and `πκ < θ/2`. -/
private theorem regime (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκρ : κ < ρ / 4) (hκθ : κ < arccos ρ /
    (2 * π)) :
    0 < arccos ρ ∧ arccos ρ < π / 2 ∧ κ < 1 / 4 ∧ π * κ < arccos ρ / 2 := by
  refine ⟨arccos_pos.2 hρ.2, arccos_lt_pi_div_two.2 hρ.1, by linarith [hρ.2], ?_⟩
  have := (lt_div_iff₀ (by positivity)).1 hκθ
  linarith

/-- The margin: `κ/2 ≤ a < 1/4` and `a (1 - a) = κ/2`. -/
private theorem boxA_spec (hκ0 : 0 < κ) (hκ : κ < 1 / 4) :
    κ / 2 ≤ boxA κ ∧ boxA κ < 1 / 4 ∧ boxA κ * (1 - boxA κ) = κ / 2 := by
  have hs0 : 0 ≤ √(1 - 2 * κ) := sqrt_nonneg _
  have hs2 : √(1 - 2 * κ) ^ 2 = 1 - 2 * κ := sq_sqrt (by linarith)
  unfold boxA
  exact ⟨by nlinarith, by nlinarith, by linear_combination (-1 / 4 : ℝ) * hs2⟩

/-- `ρ < q < R < 1`. -/
private theorem corr_order (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) :
    ρ < corrQ ρ κ ∧ corrQ ρ κ < corrR ρ κ ∧ corrR ρ κ < 1 := by
  obtain ⟨hθ0, hθ, -, hπκ⟩ := regime hρ hκρ hκθ
  have hpk : 0 < π * κ := by positivity
  have hc : cos (arccos ρ) = ρ := cos_arccos (by linarith [hρ.1]) hρ.2.le
  refine ⟨?_, cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
    (by linarith), ?_⟩
  · calc ρ = cos (arccos ρ) := hc.symm
      _ < corrQ ρ κ :=
        cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
  · have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos])
      (by linarith : 0 < arccos ρ - π * κ / 2)
    rw [cos_zero] at this
    exact this

/-- `arcsin R - arcsin ρ = πκ/2`. -/
private theorem arcsin_sub (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) :
    (arcsin (corrR ρ κ) - arcsin ρ) / (2 * π) = κ / 4 := by
  obtain ⟨hθ0, hθ, -, hπκ⟩ := regime hρ hκρ hκθ
  have hpk : 0 < π * κ := by positivity
  have h1 : arccos (corrR ρ κ) = arccos ρ - π * κ / 2 :=
    arccos_cos (by linarith) (by linarith [pi_pos])
  have h2 := arccos_eq_pi_div_two_sub_arcsin (corrR ρ κ)
  have h3 := arccos_eq_pi_div_two_sub_arcsin ρ
  rw [show arcsin (corrR ρ κ) - arcsin ρ = π * κ / 2 by linarith]
  field_simp
  ring

/-- `1 - R ≥ (9/16)(1 - ρ)`. -/
private theorem one_sub_corrR_ge (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) : 9 / 16 * (1 - ρ) ≤ 1 - corrR ρ κ := by
  obtain ⟨hθ0, hθ, -, hπκ⟩ := regime hρ hκρ hκθ
  have h := one_sub_cos_ge hθ hκ0 hπκ
  rwa [cos_arccos (by linarith [hρ.1]) hρ.2.le] at h

/-- `R - q ≥ (3/5) κ s₀`. -/
private theorem corrR_sub_corrQ_ge (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) : 3 / 5 * κ * √(1 - ρ ^ 2) ≤ corrR ρ κ - corrQ ρ κ := by
  obtain ⟨hθ0, hθ, hκ, hπκ⟩ := regime hρ hκρ hκθ
  rw [← sin_arccos]
  exact cos_sub_cos_ge_three_fifths hθ0 hθ hκ0 hκ.le hπκ

/-- `q - ρ ≥ κ s₀/2`. -/
private theorem corrQ_sub_ge (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) : κ * √(1 - ρ ^ 2) / 2 ≤ corrQ ρ κ - ρ := by
  obtain ⟨hθ0, hθ, hκ, hπκ⟩ := regime hρ hκρ hκθ
  have h := cos_sub_cos_ge_half hθ0 hθ hκ0 hκ.le hπκ
  rwa [sin_arccos, cos_arccos (by linarith [hρ.1]) hρ.2.le] at h

/-- `σ(R) = √(1 - R²)` lies in `[(3/4) s₀, 1]` and is positive. -/
private theorem sigma_corrR (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) :
    3 / 4 * √(1 - ρ ^ 2) ≤ sigma (corrR ρ κ) ∧ 0 < sigma (corrR ρ κ) ∧
      sigma (corrR ρ κ) ≤ 1 := by
  obtain ⟨hθ0, hθ, -, hπκ⟩ := regime hρ hκρ hκθ
  obtain ⟨hρq, hqR, hR1⟩ := corr_order hρ hκ0 hκρ hκθ
  have hpk : 0 < π * κ := by positivity
  have he : sigma (corrR ρ κ) = sin (arccos ρ - π * κ / 2) :=
    (sin_eq_sqrt_one_sub_cos_sq (by linarith) (by linarith [pi_pos])).symm
  refine ⟨?_, sigma_pos ⟨by linarith [hρ.1], hR1⟩, sqrt_le_one.2 (by nlinarith)⟩
  rw [he, ← sin_arccos]
  exact sin_ge hθ0 hθ hκ0 hπκ

/-! ### The constant `C` -/

/-- A polynomial bound behind `C ≤ 5/(6 (a σ)³)`. -/
private theorem poly_le {t K v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hK : K ≤ 2) (hv : 1 ≤ v) :
    π * t ^ 3 * v ^ 3 / 4 + 3 * K * t ^ 2 * v ^ 2 / 2 + (1 + π / 4) * t * v +
        4 * (π * t ^ 2 * v ^ 3 / 4 + K * t * v ^ 2 / 2) +
        3 * (π * t * v ^ 3 / 4 + K * t * v ^ 2 / 2) ≤ 20 * v ^ 3 := by
  have hπ := pi_le_four
  have hv0 : 0 ≤ v := by linarith
  have h1 : π * t ^ 3 * v ^ 3 / 4 + 3 * K * t ^ 2 * v ^ 2 / 2 + (1 + π / 4) * t * v +
        4 * (π * t ^ 2 * v ^ 3 / 4 + K * t * v ^ 2 / 2) +
        3 * (π * t * v ^ 3 / 4 + K * t * v ^ 2 / 2) ≤
      4 * 1 ^ 3 * v ^ 3 / 4 + 3 * 2 * 1 ^ 2 * v ^ 2 / 2 + (1 + 4 / 4) * 1 * v +
        4 * (4 * 1 ^ 2 * v ^ 3 / 4 + 2 * 1 * v ^ 2 / 2) +
        3 * (4 * 1 * v ^ 3 / 4 + 2 * 1 * v ^ 2 / 2) := by
    gcongr
  have h2 : v ^ 2 ≤ v ^ 3 := pow_le_pow_right₀ hv (by norm_num)
  have h3 : v ≤ v ^ 3 := by simpa using pow_le_pow_right₀ hv (show 1 ≤ 3 by norm_num)
  linarith

/-- `C ≤ 5/(6 (a σ)³)` for the constant at a correlation `t ∈ (0, 1]`. -/
private theorem constC_aux_le {t a : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hs0 : 0 < sigma t)
    (hs1 : sigma t ≤ 1) (ha : 0 < a) :
    (bound40 t a + 4 * bound31 t a + 3 * bound22 t a) / 24 ≤ 5 / (6 * (a * sigma t) ^ 3) := by
  have hK : √(π / 2) ≤ 2 :=
    calc √(π / 2) ≤ √(2 ^ 2) := sqrt_le_sqrt (by nlinarith [pi_le_four])
      _ = 2 := sqrt_sq (by norm_num)
  have hP := poly_le ht0.le ht1 hK ((one_le_inv₀ hs0).2 hs1)
  have e1 : (bound40 t a + 4 * bound31 t a + 3 * bound22 t a) / 24 =
      (π * t ^ 3 * (sigma t)⁻¹ ^ 3 / 4 + 3 * √(π / 2) * t ^ 2 * (sigma t)⁻¹ ^ 2 / 2 +
        (1 + π / 4) * t * (sigma t)⁻¹ +
        4 * (π * t ^ 2 * (sigma t)⁻¹ ^ 3 / 4 + √(π / 2) * t * (sigma t)⁻¹ ^ 2 / 2) +
        3 * (π * t * (sigma t)⁻¹ ^ 3 / 4 + √(π / 2) * t * (sigma t)⁻¹ ^ 2 / 2)) *
        a⁻¹ ^ 3 / 24 := by
    unfold bound40 bound31 bound22
    ring
  have e2 : 5 / (6 * (a * sigma t) ^ 3) = 20 * (sigma t)⁻¹ ^ 3 * a⁻¹ ^ 3 / 24 := by ring
  rw [e1, e2]
  gcongr

/-- The constant at a correlation `t ∈ (0, 1)` is positive. -/
private theorem constC_aux_pos {t a : ℝ} (ht0 : 0 < t) (hs0 : 0 < sigma t) (ha : 0 < a) :
    0 < (bound40 t a + 4 * bound31 t a + 3 * bound22 t a) / 24 := by
  unfold bound40 bound31 bound22
  positivity

/-- `C > 0` in the nontrivial regime. -/
theorem constC_pos (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) : 0 < constC ρ κ := by
  obtain ⟨-, -, hκ, -⟩ := regime hρ hκρ hκθ
  obtain ⟨ha1, -, -⟩ := boxA_spec hκ0 hκ
  obtain ⟨hρq, hqR, -⟩ := corr_order hρ hκ0 hκρ hκθ
  exact constC_aux_pos (by linarith [hρ.1]) (sigma_corrR hρ hκ0 hκρ hκθ).2.1 (by linarith)

/-- `C (κ s₀)³ ≤ 16`. -/
private theorem constC_mul_le (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) : constC ρ κ * (κ * √(1 - ρ ^ 2)) ^ 3 ≤ 16 := by
  obtain ⟨-, -, hκ, -⟩ := regime hρ hκρ hκθ
  obtain ⟨ha1, -, -⟩ := boxA_spec hκ0 hκ
  obtain ⟨hρq, hqR, hR1⟩ := corr_order hρ hκ0 hκρ hκθ
  obtain ⟨hσ, hσ0, hσ1⟩ := sigma_corrR hρ hκ0 hκρ hκθ
  have ha0 : 0 < boxA κ := by linarith
  have hC : constC ρ κ ≤ 5 / (6 * (boxA κ * sigma (corrR ρ κ)) ^ 3) :=
    constC_aux_le (by linarith [hρ.1]) hR1.le hσ0 hσ1 ha0
  have hC0 := constC_pos hρ hκ0 hκρ hκθ
  have has : 3 / 8 * (κ * √(1 - ρ ^ 2)) ≤ boxA κ * sigma (corrR ρ κ) := by
    nlinarith [mul_le_mul ha1 hσ (by positivity) ha0.le]
  have has3 := pow_le_pow_left₀ (by positivity) has 3
  rw [le_div_iff₀ (by positivity)] at hC
  nlinarith [mul_le_mul_of_nonneg_left has3 hC0.le]

/-! ### The Bernstein degree -/

/-- `N ≥ (1 + 4L/(a (1 - R)))/(1 - q/R)` and `N ≥ 4`. -/
private theorem degN_bounds : (1 + 4 * (1 - 2 * boxA κ) / (boxA κ * (1 - corrR ρ κ))) /
      (1 - corrQ ρ κ / corrR ρ κ) ≤ degN ρ κ ∧ (4 : ℝ) ≤ degN ρ κ := by
  unfold degN
  push_cast
  exact ⟨(Nat.le_ceil _).trans (le_max_right _ _), le_max_left _ _⟩

/-- `N ≤ max(4, X₀ + 1)` for `X₀ = (1 + 4L/(a (1 - R)))/(1 - q/R) ≥ 0`. -/
private theorem degN_le (h : 0 ≤ (1 + 4 * (1 - 2 * boxA κ) / (boxA κ * (1 - corrR ρ κ))) /
      (1 - corrQ ρ κ / corrR ρ κ)) :
    (degN ρ κ : ℝ) ≤ max 4 ((1 + 4 * (1 - 2 * boxA κ) / (boxA κ * (1 - corrR ρ κ))) /
      (1 - corrQ ρ κ / corrR ρ κ) + 1) := by
  unfold degN
  push_cast
  exact max_le_max le_rfl (Nat.ceil_lt_add_one h).le

/-- `q exp u ≤ K exp(-u) R` from `q/R ≤ K exp(-2u)`. -/
private theorem exp_shift {q R K u : ℝ} (hR : 0 < R) (h : q / R ≤ K * exp (-(2 * u))) :
    q * exp u ≤ K * exp (-u) * R := by
  have h4 := (div_le_iff₀ hR).1 h
  calc q * exp u ≤ K * exp (-(2 * u)) * R * exp u :=
        mul_le_mul_of_nonneg_right h4 (exp_pos u).le
    _ = K * exp (-u) * R := by rw [show -u = -(2 * u) + u by ring, exp_add]; ring

/-- The Hessian condition `q e^{2hD} ≤ (1 - 1/N) e^{-2hD} R` for `N ≥ (1 + 4LD)/(1 - q/R)`. -/
private theorem hess_aux {q R L D N : ℝ} (hR0 : 0 < R) (hqR : q < R) (hL : 0 ≤ L) (hD : 0 < D)
    (hN : 1 ≤ N) (hNX : (1 + 4 * L / D) / (1 - q / R) ≤ N) :
    q * exp (2 * (L / N) / D) ≤ (1 - 1 / N) * exp (-(2 * (L / N) / D)) * R := by
  have hN0 : 0 < N := by linarith
  have hgap : 0 < 1 - q / R := by rw [sub_pos, div_lt_one hR0]; exact hqR
  have hu0 : 0 ≤ 2 * (L / N) / D := by positivity
  have h1 : 1 / N + 2 * (2 * (L / N) / D) ≤ 1 - q / R := by
    have e : 1 / N + 2 * (2 * (L / N) / D) = (1 + 4 * L / D) / N := by field_simp; ring
    rw [e, div_le_iff₀ hN0]
    linarith [(div_le_iff₀ hgap).1 hNX]
  have h2 := add_one_le_exp (-(2 * (2 * (L / N) / D)))
  have hN1 : 0 ≤ 1 - 1 / N := by rw [sub_nonneg, div_le_one hN0]; exact hN
  apply exp_shift hR0
  nlinarith [mul_le_mul_of_nonneg_left h2 hN1, mul_nonneg (one_div_nonneg.2 hN0.le) hu0]

/-- `X₀ = (1 + 4L/D)/(1 - q/R) ≤ 5/(D (R - q))`. -/
private theorem ratio_le_five_div {q R L D : ℝ} (hq : 0 ≤ q) (hqR : q < R) (hR1 : R ≤ 1)
    (hL1 : L ≤ 1)
    (hD0 : 0 < D) (hD1 : D ≤ 1) : (1 + 4 * L / D) / (1 - q / R) ≤ 5 / (D * (R - q)) := by
  have hR0 : 0 < R := by linarith
  have h1 : 1 + 4 * L / D ≤ 5 / D := by
    have : 4 * L / D * D = 4 * L := div_mul_cancel₀ _ hD0.ne'
    rw [le_div_iff₀ hD0]
    nlinarith
  have h2 : R - q ≤ 1 - q / R := by
    rw [one_sub_div hR0.ne', le_div_iff₀ hR0]
    nlinarith [mul_nonneg (sub_nonneg.2 hqR.le) (sub_nonneg.2 hR1)]
  rw [← div_div]
  exact div_le_div₀ (by positivity) h1 (by linarith) h2

/-- `a (1 - R) (R - q) ≥ (27/160) κ² (1 - ρ)^{3/2}`. -/
private theorem degN_gap (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) : 27 / 160 * (κ ^ 2 * ((1 - ρ) * √(1 - ρ))) ≤
      boxA κ * (1 - corrR ρ κ) * (corrR ρ κ - corrQ ρ κ) := by
  obtain ⟨-, -, hκ, -⟩ := regime hρ hκρ hκθ
  obtain ⟨ha1, -, -⟩ := boxA_spec hκ0 hκ
  obtain ⟨-, -, hR1⟩ := corr_order hρ hκ0 hκρ hκθ
  have h1 := one_sub_corrR_ge hρ hκ0 hκρ hκθ
  have h2 := corrR_sub_corrQ_ge hρ hκ0 hκρ hκθ
  have h1ρ : 0 ≤ 1 - ρ := by linarith [hρ.2]
  have hs : √(1 - ρ) ≤ √(1 - ρ ^ 2) := sqrt_le_sqrt (by nlinarith [hρ.1, hρ.2])
  have hD := mul_le_mul ha1 h1 (by positivity) (by linarith)
  have hG : 3 / 5 * κ * √(1 - ρ) ≤ corrR ρ κ - corrQ ρ κ :=
    (mul_le_mul_of_nonneg_left hs (by positivity)).trans h2
  have hD0 : 0 ≤ boxA κ * (1 - corrR ρ κ) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_le_mul hD hG (by positivity) hD0]

/-- The arithmetic of `2N + 2 ≤ 64/P`. -/
private theorem two_mul_add_two_le {N X P : ℝ} (hP0 : 0 < P) (hP1 : P ≤ 1) (hN : N ≤ max 4 (X + 1))
    (hX : X ≤ 800 / (27 * P)) : 2 * N + 2 ≤ 64 / P := by
  have hw : 1 ≤ 1 / P := by rw [le_div_iff₀ hP0]; linarith
  have e1 : 800 / (27 * P) = 800 / 27 * (1 / P) := by ring
  have e2 : 64 / P = 64 * (1 / P) := by ring
  rw [e2]
  rw [e1] at hX
  rcases le_max_iff.1 hN with h | h <;> linarith

/-! ### The influence cutoff -/

/-- `Y ≤ max(1, ⌈Y⌉ - 2) + 2`. -/
private theorem le_max_ceil_sub_two_add_two (Y : ℝ) : Y ≤ ((max 1 (⌈Y⌉₊ - 2) : ℕ) : ℝ) + 2 := by
  have h : ⌈Y⌉₊ ≤ max 1 (⌈Y⌉₊ - 2) + 2 := by omega
  calc Y ≤ ⌈Y⌉₊ := Nat.le_ceil Y
    _ ≤ _ := by exact_mod_cast h

/-- `max(1, ⌈Y⌉ - 2) ≤ ⌈W⌉ + 1` for `Y ≤ W`. -/
private theorem max_ceil_sub_two_le {Y W : ℝ} (h : Y ≤ W) : max 1 (⌈Y⌉₊ - 2) ≤ ⌈W⌉₊ + 1 := by
  have := Nat.ceil_mono h
  omega

/-- `λ = log(q/ρ) ≥ κ s₀/2`. -/
private theorem log_corrQ_div_ge (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) : κ * √(1 - ρ ^ 2) / 2 ≤ log (corrQ ρ κ / ρ) := by
  obtain ⟨hρq, hqR, hR1⟩ := corr_order hρ hκ0 hκρ hκθ
  have hq0 : 0 < corrQ ρ κ := hρ.1.trans hρq
  have h := one_sub_inv_le_log_of_pos (div_pos hq0 hρ.1)
  rw [inv_div] at h
  have h2 : corrQ ρ κ - ρ ≤ 1 - ρ / corrQ ρ κ := by
    rw [one_sub_div hq0.ne', le_div_iff₀ hq0]
    nlinarith [mul_nonneg (sub_nonneg.2 hρq.le) (sub_nonneg.2 (hqR.trans hR1).le)]
  linarith [corrQ_sub_ge hρ hκ0 hκρ hκθ]

/-- `4 C L⁴/(3κ) ≤ 64/(κ⁴ s₀³)`. -/
private theorem tail_arg_le (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) :
    4 * constC ρ κ * (1 - 2 * boxA κ) ^ 4 / (3 * κ) ≤ 64 / (κ ^ 4 * √(1 - ρ ^ 2) ^ 3) := by
  obtain ⟨-, -, hκ, -⟩ := regime hρ hκρ hκθ
  obtain ⟨ha1, ha2, -⟩ := boxA_spec hκ0 hκ
  have hCm := constC_mul_le hρ hκ0 hκρ hκθ
  have hC0 := constC_pos hρ hκ0 hκρ hκθ
  have hs0 : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith [hρ.1, hρ.2])
  have hL4 : (1 - 2 * boxA κ) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul hL4 hCm (by positivity) zero_le_one)
    (by positivity : (0 : ℝ) ≤ 4 * κ)]

/-- `log(4 C L⁴/(3κ))/log(q/ρ) ≤ (2/(κ s₀)) log(64/(κ⁴ s₀³))`. -/
private theorem log_div_log_le (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) :
    log (4 * constC ρ κ * (1 - 2 * boxA κ) ^ 4 / (3 * κ)) / log (corrQ ρ κ / ρ) ≤
      2 / (κ * √(1 - ρ ^ 2)) * log (64 / (κ ^ 4 * √(1 - ρ ^ 2) ^ 3)) := by
  obtain ⟨-, -, hκ, -⟩ := regime hρ hκρ hκθ
  obtain ⟨ha1, ha2, -⟩ := boxA_spec hκ0 hκ
  have hC0 := constC_pos hρ hκ0 hκρ hκθ
  have hs0 : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith [hρ.1, hρ.2])
  have hs1 : √(1 - ρ ^ 2) ≤ 1 := sqrt_le_one.2 (by nlinarith)
  have hlam := log_corrQ_div_ge hρ hκ0 hκρ hκθ
  have hZ := tail_arg_le hρ hκ0 hκρ hκθ
  have hL : 0 < 1 - 2 * boxA κ := by linarith
  have h64 : 1 ≤ 64 / (κ ^ 4 * √(1 - ρ ^ 2) ^ 3) := by
    rw [one_le_div (by positivity)]
    linarith [mul_le_one_of (by positivity) (pow_le_one₀ (n := 4) hκ0.le (by linarith))
      (pow_le_one₀ (n := 3) hs0.le hs1)]
  set Z := 4 * constC ρ κ * (1 - 2 * boxA κ) ^ 4 / (3 * κ) with hZdef
  have hZ0 : 0 < Z := by positivity
  rcases le_or_gt (log Z) 0 with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg h (by linarith [mul_pos hκ0 hs0])).trans
      (mul_nonneg (by positivity) (log_nonneg h64))
  · calc log Z / log (corrQ ρ κ / ρ) ≤ log Z / (κ * √(1 - ρ ^ 2) / 2) :=
          div_le_div_of_nonneg_left h.le (by positivity) hlam
      _ = 2 / (κ * √(1 - ρ ^ 2)) * log Z := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_log hZ0 hZ) (by positivity)

end

/-- The parameters of the nontrivial regime `0 < ρ < 1`, `0 < κ < min(ρ/4, arccos ρ/(2π))`. -/
theorem params (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) :
    boxA κ ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧ boxA κ * (1 - boxA κ) = κ / 2 ∧
      ρ < corrQ ρ κ ∧ corrQ ρ κ < corrR ρ κ ∧ corrR ρ κ < 1 ∧
      0 < noiseR ρ κ ∧ noiseR ρ κ < 1 ∧ corrQ ρ κ * noiseR ρ κ ^ 2 = ρ ∧
      (arcsin (corrR ρ κ) - arcsin ρ) / (2 * π) = κ / 4 := by
  obtain ⟨-, -, hκ, -⟩ := regime hρ hκρ hκθ
  obtain ⟨ha1, ha2, ha3⟩ := boxA_spec hκ0 hκ
  obtain ⟨hρq, hqR, hR1⟩ := corr_order hρ hκ0 hκρ hκθ
  have hq0 : 0 < corrQ ρ κ := hρ.1.trans hρq
  have hr2 : noiseR ρ κ ^ 2 = ρ / corrQ ρ κ := sq_sqrt (div_pos hρ.1 hq0).le
  refine ⟨⟨by linarith, ha2⟩, ha3, hρq, hqR, hR1, sqrt_pos.2 (div_pos hρ.1 hq0), ?_, ?_,
    arcsin_sub hρ hκ0 hκρ hκθ⟩
  · exact (sqrt_lt' one_pos).2 (by rw [one_pow, div_lt_one hq0]; exact hρq)
  · rw [hr2, mul_div_cancel₀ _ hq0.ne']

theorem hess_condition (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) :
    corrQ ρ κ * exp (2 * ((1 - 2 * boxA κ) / degN ρ κ) / (boxA κ * (1 - corrR ρ κ))) ≤
      (1 - 1 / (degN ρ κ : ℝ)) *
        exp (-(2 * ((1 - 2 * boxA κ) / degN ρ κ) / (boxA κ * (1 - corrR ρ κ)))) * corrR ρ κ := by
  obtain ⟨-, -, hκ, -⟩ := regime hρ hκρ hκθ
  obtain ⟨ha1, ha2, -⟩ := boxA_spec hκ0 hκ
  obtain ⟨hρq, hqR, hR1⟩ := corr_order hρ hκ0 hκρ hκθ
  obtain ⟨hX, h4⟩ := degN_bounds (ρ := ρ) (κ := κ)
  exact hess_aux (by linarith [hρ.1]) hqR (by linarith) (mul_pos (by linarith) (by linarith))
    (by linarith) hX

/-- The fourth-moment tail `(C L⁴/3) r^{2(d + 2)}` is at most `κ/4`, for the cutoff `d`. -/
theorem tail_le (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) :
    constC ρ κ * (1 - 2 * boxA κ) ^ 4 / 3 * noiseR ρ κ ^ (2 * (cutoff ρ κ + 2)) ≤ κ / 4 := by
  obtain ⟨-, -, hκ, -⟩ := regime hρ hκρ hκθ
  obtain ⟨ha1, ha2, -⟩ := boxA_spec hκ0 hκ
  obtain ⟨hρq, -, -⟩ := corr_order hρ hκ0 hκρ hκθ
  have hC := constC_pos hρ hκ0 hκρ hκθ
  have hq0 : 0 < corrQ ρ κ := hρ.1.trans hρq
  have hL : 0 < 1 - 2 * boxA κ := by linarith
  have hlam : 0 < log (corrQ ρ κ / ρ) := log_pos ((one_lt_div hρ.1).2 hρq)
  set Z := 4 * constC ρ κ * (1 - 2 * boxA κ) ^ 4 / (3 * κ) with hZ
  have hZ0 : 0 < Z := by positivity
  have hY : log Z / log (corrQ ρ κ / ρ) ≤ (cutoff ρ κ : ℝ) + 2 :=
    le_max_ceil_sub_two_add_two _
  have hexp : ρ / corrQ ρ κ = exp (-log (corrQ ρ κ / ρ)) := by
    rw [exp_neg, exp_log (div_pos hq0 hρ.1), inv_div]
  have hr : noiseR ρ κ ^ 2 = ρ / corrQ ρ κ := sq_sqrt (div_pos hρ.1 hq0).le
  have key : noiseR ρ κ ^ (2 * (cutoff ρ κ + 2)) ≤ Z⁻¹ := by
    have h := (div_le_iff₀ hlam).1 hY
    calc noiseR ρ κ ^ (2 * (cutoff ρ κ + 2))
        = exp (((cutoff ρ κ + 2 : ℕ) : ℝ) * -log (corrQ ρ κ / ρ)) := by
          rw [pow_mul, hr, hexp, exp_natCast_mul]
      _ ≤ exp (-log Z) := exp_le_exp.2 (by push_cast; linarith)
      _ = Z⁻¹ := by rw [exp_neg, exp_log hZ0]
  calc constC ρ κ * (1 - 2 * boxA κ) ^ 4 / 3 * noiseR ρ κ ^ (2 * (cutoff ρ κ + 2))
      ≤ constC ρ κ * (1 - 2 * boxA κ) ^ 4 / 3 * Z⁻¹ :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = κ / 4 := by
        rw [hZ]
        field_simp

theorem two_mul_degN_add_two_le (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) : 2 * degN ρ κ + 2 ≤ degree ρ κ := by
  obtain ⟨-, -, hκ, -⟩ := regime hρ hκρ hκθ
  obtain ⟨ha1, ha2, -⟩ := boxA_spec hκ0 hκ
  obtain ⟨hρq, hqR, hR1⟩ := corr_order hρ hκ0 hκρ hκθ
  have hρ1 : 0 < 1 - ρ := sub_pos.2 hρ.2
  have hD0 : 0 < boxA κ * (1 - corrR ρ κ) := mul_pos (by linarith) (by linarith)
  have hD1 : boxA κ * (1 - corrR ρ κ) ≤ 1 :=
    mul_le_one_of (by linarith) (by linarith) (by linarith [hρ.1])
  have hX := ratio_le_five_div (L := 1 - 2 * boxA κ) (by linarith [hρ.1]) hqR hR1.le
    (by linarith) hD0 hD1
  have hgap : 0 ≤ 1 - corrQ ρ κ / corrR ρ κ :=
    sub_nonneg.2 ((div_le_one (by linarith [hρ.1])).2 hqR.le)
  have hX0 : 0 ≤ (1 + 4 * (1 - 2 * boxA κ) / (boxA κ * (1 - corrR ρ κ))) /
      (1 - corrQ ρ κ / corrR ρ κ) :=
    div_nonneg (add_nonneg zero_le_one (div_nonneg (by linarith) hD0.le)) hgap
  have hP0 : 0 < κ ^ 2 * ((1 - ρ) * √(1 - ρ)) := by positivity
  have hP1 : κ ^ 2 * ((1 - ρ) * √(1 - ρ)) ≤ 1 :=
    mul_le_one_of (by positivity) (by nlinarith)
      (mul_le_one_of hρ1.le (by linarith [hρ.1]) (sqrt_le_one.2 (by linarith [hρ.1])))
  have hXP : 5 / (boxA κ * (1 - corrR ρ κ) * (corrR ρ κ - corrQ ρ κ)) ≤
      800 / (27 * (κ ^ 2 * ((1 - ρ) * √(1 - ρ)))) := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (degN_gap hρ hκ0 hκρ hκθ)).trans_eq ?_
    field_simp
    ring
  have hM := two_mul_add_two_le hP0 hP1 (degN_le hX0) (hX.trans hXP)
  unfold degree
  exact_mod_cast hM.trans (Nat.le_ceil _)

theorem cutoff_le (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) : cutoff ρ κ ≤ lowDegree ρ κ :=
  max_ceil_sub_two_le (log_div_log_le hρ hκ0 hκρ hκθ)

theorem coeffC_le (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) : coeffC ρ κ ≤ influenceCoeff ρ κ := by
  obtain ⟨-, -, hκ, -⟩ := regime hρ hκρ hκθ
  obtain ⟨ha1, ha2, -⟩ := boxA_spec hκ0 hκ
  obtain ⟨-, -, -, -, -, hr0, hr1, -, -⟩ := params hρ hκ0 hκρ hκθ
  have hCm := constC_mul_le hρ hκ0 hκρ hκθ
  have hC0 := constC_pos hρ hκ0 hκρ hκθ
  have hd := cutoff_le hρ hκ0 hκρ hκθ
  have hm : 0 < κ * √(1 - ρ ^ 2) := mul_pos hκ0 (sqrt_pos.2 (by nlinarith [hρ.1, hρ.2]))
  have hL4 : (1 - 2 * boxA κ) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hr4 : noiseR ρ κ ^ 4 ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hM : max 1 (3 * noiseR ρ κ ^ 2) ^ (2 * (cutoff ρ κ - 1)) ≤ 9 ^ lowDegree ρ κ := by
    have h3 : max 1 (3 * noiseR ρ κ ^ 2) ≤ 3 := max_le (by norm_num) (by nlinarith)
    rw [pow_mul]
    calc (max 1 (3 * noiseR ρ κ ^ 2) ^ 2) ^ (cutoff ρ κ - 1) ≤ 9 ^ (cutoff ρ κ - 1) :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [le_max_left 1 (3 * noiseR ρ κ ^ 2)]) _
      _ ≤ 9 ^ lowDegree ρ κ := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold coeffC influenceCoeff
  rw [le_div_iff₀ (pow_pos hm 3)]
  calc 32 / 3 * constC ρ κ * (1 - 2 * boxA κ) ^ 4 * noiseR ρ κ ^ 4 *
        max 1 (3 * noiseR ρ κ ^ 2) ^ (2 * (cutoff ρ κ - 1)) * (κ * √(1 - ρ ^ 2)) ^ 3
      = 32 / 3 * (constC ρ κ * (κ * √(1 - ρ ^ 2)) ^ 3) * (1 - 2 * boxA κ) ^ 4 *
        noiseR ρ κ ^ 4 * max 1 (3 * noiseR ρ κ ^ 2) ^ (2 * (cutoff ρ κ - 1)) := by ring
    _ ≤ 32 / 3 * 16 * 1 * 1 * 9 ^ lowDegree ρ κ := by gcongr
    _ ≤ 256 * 9 ^ lowDegree ρ κ := by linarith [pow_pos (by norm_num : (0 : ℝ) < 9) (lowDegree ρ κ)]

/-- The headline degree is at least `4` in every regime. -/
theorem four_le_degree (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) :
    4 ≤ degree ρ κ := by
  have h1 : 0 < 1 - ρ := sub_pos.2 hρ.2
  have hκ0 := hκ.1
  have hP0 : 0 < κ ^ 2 * ((1 - ρ) * √(1 - ρ)) := by positivity
  have hP1 : κ ^ 2 * ((1 - ρ) * √(1 - ρ)) ≤ 1 :=
    mul_le_one_of (by positivity) (pow_le_one₀ hκ0.le hκ.2)
      (mul_le_one_of h1.le (by linarith [hρ.1]) (sqrt_le_one.2 (by linarith [hρ.1])))
  have h4 : (4 : ℝ) ≤ 64 / (κ ^ 2 * ((1 - ρ) * √(1 - ρ))) := by
    rw [le_div_iff₀ hP0]
    linarith
  unfold degree
  exact_mod_cast h4.trans (Nat.le_ceil _)

theorem influenceCoeff_nonneg (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ : 0 < κ) :
    0 ≤ influenceCoeff ρ κ := by
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith [hρ.1, hρ.2])
  unfold influenceCoeff
  exact div_nonneg (by positivity) (pow_pos (mul_pos hκ hs) 3).le

end MIS

end SoS
