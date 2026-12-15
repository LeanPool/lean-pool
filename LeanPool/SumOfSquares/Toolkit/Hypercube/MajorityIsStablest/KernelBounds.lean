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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Kernel

/-!
# Borell's function: bounds on the box `[a, 1 - a]²`

For `0 < a < 1/2` and `x, y ∈ [a, 1 - a]`, with `z = Φ⁻¹(x)`, `w = Φ⁻¹(y)`, and `K = √(π/2)`:

* Mills' ratio: `1 - Φ(Z) ≤ φ(Z)/Z` for `Z > 0` and `1 - Φ(Z) ≤ K φ(Z)` for `Z ≥ 0`
  (`SoS.MIS.one_sub_cdf_le_density_div`, `SoS.MIS.one_sub_cdf_le_sqrt_mul_density`). With
  `Z = -Φ⁻¹(a)`, `|z|, |w| ≤ Z`, so `1/φ(z) ≤ K/a` and `|w|/φ(z) ≤ 1/a`.
* The fourth derivatives of `J_t` are bounded by `SoS.MIS.bound40`, `SoS.MIS.bound31`, and
  `SoS.MIS.bound22`, using `|φ(v)|, |v φ(v)|, |(v² - 1) φ(v)| ≤ φ(0)`.
* `-J_xx` and `J_xy` change by at most a factor `exp(|x' - x|/(a (1 - t)))` along the box
  (`SoS.MIS.kernelXX_le_mul_exp`, `SoS.MIS.kernelXY_le_mul_exp_x`, `SoS.MIS.kernelXY_le_mul_exp_y`):
  `-J_xx = (t/σ) exp((z² - v²)/2)` has `∂_x log(-J_xx) = ((1 - 2t²) z + t w)/((1 - t²) φ(z))`, and
  `J_xy = (1/σ) exp((w² - v²)/2)` has `∂_x log J_xy = t (w - t z)/((1 - t²) φ(z))`.
-/

@[expose] public section

namespace SoS

namespace MIS

open Set SoS.Gaussian.Borell

/-- The bound `(1/a³) (π t³/(4σ³) + 3K t²/(2σ²) + (1 + π/4) t/σ)` on `|∂⁴J_t/∂x⁴|`, with
`K = √(π/2)`, `σ = √(1 - t²)`. -/
noncomputable def bound40 (t a : ℝ) : ℝ :=
  (Real.pi * t ^ 3 / (4 * sigma t ^ 3) + 3 * Real.sqrt (Real.pi / 2) * t ^ 2 / (2 * sigma t ^ 2) +
    (1 + Real.pi / 4) * t / sigma t) / a ^ 3

/-- The bound `(1/a³) (π t²/(4σ³) + K t/(2σ²))` on `|∂⁴J_t/∂x³∂y|`. -/
noncomputable def bound31 (t a : ℝ) : ℝ :=
  (Real.pi * t ^ 2 / (4 * sigma t ^ 3) + Real.sqrt (Real.pi / 2) * t / (2 * sigma t ^ 2)) / a ^ 3

/-- The bound `(1/a³) (π t/(4σ³) + K t/(2σ²))` on `|∂⁴J_t/∂x²∂y²|`. -/
noncomputable def bound22 (t a : ℝ) : ℝ :=
  (Real.pi * t / (4 * sigma t ^ 3) + Real.sqrt (Real.pi / 2) * t / (2 * sigma t ^ 2)) / a ^ 3

/-- `φ(u) = φ(0) exp(-u²/2)`. -/
private theorem density_eq (u : ℝ) : density u = density 0 * Real.exp (-u ^ 2 / 2) := by
  simp [density, ProbabilityTheory.gaussianPDFReal]

private theorem density_le (u : ℝ) : density u ≤ density 0 := by
  rw [density_eq u]
  refine mul_le_of_le_one_right (density_nonneg 0) (Real.exp_le_one_iff.2 ?_)
  nlinarith [sq_nonneg u]

/-- `φ` is even and decreasing on `[0, ∞)`. -/
private theorem density_le_of_abs_le {u u' : ℝ} (h : |u| ≤ |u'|) : density u' ≤ density u := by
  rw [density_eq u, density_eq u']
  have := sq_le_sq.2 h
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (density_nonneg 0)

/-- `φ(0) √(π/2) = 1/2`. -/
private theorem density_zero_mul_sqrt : density 0 * Real.sqrt (Real.pi / 2) = 1 / 2 := by
  have hp : 0 < density 0 * Real.sqrt (Real.pi / 2) :=
    mul_pos (density_pos 0) (Real.sqrt_pos.2 (by positivity))
  have hsq : (density 0 * Real.sqrt (Real.pi / 2)) ^ 2 = (1 / 2) ^ 2 := by
    rw [mul_pow, density_zero_sq, Real.sq_sqrt (by positivity)]
    field_simp
  exact (pow_left_inj₀ hp.le (by norm_num) two_ne_zero).1 hsq

private theorem abs_mul_density_le {p v : ℝ} (h : |p| ≤ Real.exp (v ^ 2 / 2)) :
    |p * density v| ≤ density 0 := by
  have he : |p| * Real.exp (-(v ^ 2 / 2)) ≤ 1 := by
    calc |p| * Real.exp (-(v ^ 2 / 2)) ≤ Real.exp (v ^ 2 / 2) * Real.exp (-(v ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [density_eq v, abs_mul, abs_of_pos (mul_pos (density_pos 0) (Real.exp_pos _)),
    show -v ^ 2 / 2 = -(v ^ 2 / 2) by ring]
  calc |p| * (density 0 * Real.exp (-(v ^ 2 / 2)))
      = density 0 * (|p| * Real.exp (-(v ^ 2 / 2))) := by ring
    _ ≤ density 0 * 1 := mul_le_mul_of_nonneg_left he (density_nonneg 0)
    _ = density 0 := mul_one _

/-- `|φ(v)|, |v φ(v)|, |(v² - 1) φ(v)| ≤ φ(0)`. -/
private theorem density_bounds (v : ℝ) : |density v| ≤ density 0 ∧ |v * density v| ≤ density 0 ∧
    |(v ^ 2 - 1) * density v| ≤ density 0 := by
  have h0 : 1 ≤ Real.exp (v ^ 2 / 2) := Real.one_le_exp (by positivity)
  refine ⟨by simpa using abs_mul_density_le (p := 1) (by simpa using h0), ?_, ?_⟩
  · refine abs_mul_density_le ?_
    nlinarith [Real.add_one_le_exp (v ^ 2 / 2), sq_abs v, sq_nonneg (|v| - 1)]
  · refine abs_mul_density_le (abs_le.2 ⟨by nlinarith [sq_nonneg v], ?_⟩)
    nlinarith [sq_nonneg (v ^ 2 - 2), Real.quadratic_le_exp_of_nonneg
      (by positivity : 0 ≤ v ^ 2 / 2)]

/-- The box `[a, 1 - a]` in terms of `Z = -Φ⁻¹(a)`: `Z > 0`, `1 - Φ(Z) = a`, and `|Φ⁻¹(x)| ≤ Z`. -/
private theorem box {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < -quantile a ∧ 1 - cdf (-quantile a) = a ∧
      ∀ x ∈ Icc a (1 - a), x ∈ Ioo (0 : ℝ) 1 ∧ |quantile x| ≤ -quantile a := by
  have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  have hneg : quantile a < 0 := by
    have := quantile_strictMonoOn ha01 ⟨by norm_num, by norm_num⟩ ha.2
    rwa [quantile_half] at this
  have hcdf : cdf (-quantile a) = 1 - a := by rw [cdf_neg, cdf_quantile ha01]
  have hq : quantile (1 - a) = -quantile a := by rw [← hcdf, quantile_cdf]
  refine ⟨by linarith, by rw [hcdf]; ring, fun x hx ↦ ?_⟩
  have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1, ha.1], by linarith [hx.2, ha.1]⟩
  have h1a : 1 - a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hlo := quantile_strictMonoOn.monotoneOn ha01 hx01 hx.1
  have hhi := quantile_strictMonoOn.monotoneOn hx01 h1a hx.2
  rw [hq] at hhi
  exact ⟨hx01, abs_le.2 ⟨by linarith, hhi⟩⟩

private theorem density_neg_quantile_le {a x : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hx : x ∈ Icc a
    (1 - a)) :
    density (-quantile a) ≤ density (quantile x) :=
  density_le_of_abs_le (by rw [abs_of_pos (box ha).1]; exact ((box ha).2.2 x hx).2)

theorem one_sub_cdf_le_density_div {Z : ℝ} (hZ : 0 < Z) : 1 - cdf Z ≤ density Z / Z := by
  let g : ℝ → ℝ := fun s ↦ density s / s - (1 - cdf s)
  have hd : ∀ s ≠ 0, HasDerivAt g (-density s / s ^ 2) s := by
    intro s hs
    exact (((density_deriv s).div (hasDerivAt_id s) hs).sub
      ((cdf_deriv s).const_sub 1)).congr_deriv (by simp only [id]; field_simp; ring)
  have hanti : AntitoneOn g (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun s hs ↦ (hd s (ne_of_gt hs)).continuousAt.continuousWithinAt) (fun s hs ↦ ?_)
      (fun s _ ↦ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (density_nonneg s)) (sq_nonneg s))
    rw [interior_Ioi] at hs
    exact (hd s (ne_of_gt hs)).hasDerivWithinAt
  have h1 : Filter.Tendsto (fun s ↦ density s / s) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := density 0)).div_atTop Filter.tendsto_id) ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop 0] with s hs
      exact div_nonneg (density_nonneg s) hs.le
    · filter_upwards [Filter.eventually_gt_atTop 0] with s hs
      exact div_le_div_of_nonneg_right (density_le s) hs.le
  have h2 : Filter.Tendsto (fun s ↦ 1 - cdf s) Filter.atTop (nhds 0) := by
    simpa using cdf_tendsto_atTop.const_sub 1
  have hg : 0 ≤ g Z := by
    refine le_of_tendsto (by simpa using h1.sub h2) ?_
    filter_upwards [Filter.eventually_ge_atTop Z] with s hs
    exact hanti hZ (hZ.trans_le hs) hs
  simp only [g] at hg
  linarith

theorem one_sub_cdf_le_sqrt_mul_density {Z : ℝ} (hZ : 0 ≤ Z) :
    1 - cdf Z ≤ Real.sqrt (Real.pi / 2) * density Z := by
  let m : ℝ → ℝ := fun s ↦ (1 - cdf s) / density s
  have hd : ∀ s, HasDerivAt m (s * m s - 1) s := by
    intro s
    convert ((cdf_deriv s).const_sub 1).div (density_deriv s) (density_pos s).ne' using 1
    have := (density_pos s).ne'
    simp only [m]
    field_simp
    ring
  have hanti : AntitoneOn m (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ (hd s).hasDerivWithinAt)
      (fun s hs ↦ ?_)
    rw [interior_Ici] at hs
    have h1 := (le_div_iff₀ hs).1 (one_sub_cdf_le_density_div hs)
    have h2 : s * m s ≤ 1 := by
      simp only [m]
      rw [← mul_div_assoc, div_le_one (density_pos s)]
      linarith
    linarith
  have h0 : m 0 = Real.sqrt (Real.pi / 2) := by
    have := density_zero_mul_sqrt
    have := (density_pos 0).ne'
    simp only [m, cdf_zero]
    field_simp
    linarith
  have hmZ := hanti (mem_Ici.2 le_rfl) hZ hZ
  rw [h0] at hmZ
  simp only [m] at hmZ
  rwa [div_le_iff₀ (density_pos Z)] at hmZ

variable {t a x y x' y' : ℝ}

theorem inv_density_quantile_le (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hx : x ∈ Icc a (1 - a)) :
    (density (quantile x))⁻¹ ≤ Real.sqrt (Real.pi / 2) / a := by
  have hm := one_sub_cdf_le_sqrt_mul_density (box ha).1.le
  rw [(box ha).2.1] at hm
  calc (density (quantile x))⁻¹ ≤ (density (-quantile a))⁻¹ :=
        inv_anti₀ (density_pos _) (density_neg_quantile_le ha hx)
    _ ≤ Real.sqrt (Real.pi / 2) / a := by
      rw [le_div_iff₀ ha.1, inv_mul_le_iff₀ (density_pos _)]
      linarith

theorem abs_quantile_div_density_le (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hx : x ∈ Icc a (1 - a))
    (hy : y ∈ Icc a (1 - a)) : |quantile y| / density (quantile x) ≤ 1 / a := by
  have hm := one_sub_cdf_le_density_div (box ha).1
  rw [(box ha).2.1, le_div_iff₀ (box ha).1] at hm
  calc |quantile y| / density (quantile x) ≤ -quantile a / density (-quantile a) :=
        div_le_div₀ (box ha).1.le ((box ha).2.2 y hy).2 (density_pos _)
          (density_neg_quantile_le ha hx)
    _ ≤ 1 / a := by
      rw [div_le_div_iff₀ (density_pos _) ha.1]
      linarith

/-- The algebra behind `SoS.MIS.abs_kernelXXXX_le`, with `c = φ(0)`, `K = √(π/2)`, `D = φ(z)`,
and `P = φ(v)`. -/
private theorem abs_XXXX_le {t σ c K π' P D z v a : ℝ} (ht : 0 ≤ t) (hσ : 0 < σ) (hD : 0 < D)
    (ha : 0 < a) (hcK : c * K = 1 / 2) (hK : K ^ 2 = π' / 2) (hI : D⁻¹ ≤ K / a)
    (hR : |z| / D ≤ 1 / a) (hP : |P| ≤ c) (hvP : |v * P| ≤ c) (hv2P : |(v ^ 2 - 1) * P| ≤ c) :
    |-(t / σ) * P / D ^ 3 *
        (1 + 2 * z ^ 2 + 3 * t * z * v / σ + t ^ 2 * (v ^ 2 - 1) / σ ^ 2)| ≤
      (π' * t ^ 3 / (4 * σ ^ 3) + 3 * K * t ^ 2 / (2 * σ ^ 2) + (1 + π' / 4) * t / σ) /
        a ^ 3 := by
  have hI0 : 0 ≤ D⁻¹ := inv_nonneg.2 hD.le
  have hR0 : 0 ≤ |z| / D := div_nonneg (abs_nonneg z) hD.le
  have hc : 0 ≤ c := (abs_nonneg P).trans hP
  have h3 : |3 * t * z / σ| = 3 * t * |z| / σ := by
    simp [abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos hσ]
  have hs : |P * (1 + 2 * z ^ 2) + 3 * t * z / σ * (v * P) +
      t ^ 2 / σ ^ 2 * ((v ^ 2 - 1) * P)| ≤
      c * (1 + 2 * z ^ 2) + 3 * t * |z| / σ * c + t ^ 2 / σ ^ 2 * c := by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul P, abs_mul (3 * t * z / σ), abs_mul (t ^ 2 / σ ^ 2), h3,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * z ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / σ ^ 2)]
    gcongr
  rw [show -(t / σ) * P / D ^ 3 *
      (1 + 2 * z ^ 2 + 3 * t * z * v / σ + t ^ 2 * (v ^ 2 - 1) / σ ^ 2) =
      -(t / σ * D⁻¹ ^ 3 * (P * (1 + 2 * z ^ 2) + 3 * t * z / σ * (v * P) +
        t ^ 2 / σ ^ 2 * ((v ^ 2 - 1) * P))) by ring,
    abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / σ * D⁻¹ ^ 3)]
  calc _ ≤ t / σ * D⁻¹ ^ 3 *
        (c * (1 + 2 * z ^ 2) + 3 * t * |z| / σ * c + t ^ 2 / σ ^ 2 * c) := by gcongr
    _ = t / σ * c * (D⁻¹ ^ 3 + 2 * (|z| / D) ^ 2 * D⁻¹ + 3 * t * (|z| / D) * D⁻¹ ^ 2 / σ +
        t ^ 2 * D⁻¹ ^ 3 / σ ^ 2) := by rw [← sq_abs z]; ring
    _ ≤ t / σ * c * ((K / a) ^ 3 + 2 * (1 / a) ^ 2 * (K / a) +
        3 * t * (1 / a) * (K / a) ^ 2 / σ + t ^ 2 * (K / a) ^ 3 / σ ^ 2) := by gcongr
    _ = _ := by
      linear_combination (t / (σ * a ^ 3) * (K ^ 2 + 2 + 3 * t * K / σ + t ^ 2 * K ^ 2 / σ ^ 2)) *
        hcK + (t / (2 * σ * a ^ 3) + t ^ 3 / (2 * σ ^ 3 * a ^ 3)) * hK

/-- The algebra behind `SoS.MIS.abs_kernelXXXY_le`, with `D = φ(z)`, `E = φ(w)`. -/
private theorem abs_XXXY_le {t σ c K π' P D E z v a : ℝ} (ht : 0 ≤ t) (hσ : 0 < σ) (hD : 0 < D)
    (hE : 0 < E) (ha : 0 < a) (hcK : c * K = 1 / 2) (hK : K ^ 2 = π' / 2) (hI : D⁻¹ ≤ K / a)
    (hJ : E⁻¹ ≤ K / a) (hR : |z| / D ≤ 1 / a) (hvP : |v * P| ≤ c)
    (hv2P : |(v ^ 2 - 1) * P| ≤ c) :
    |t / σ ^ 2 * P / (D ^ 2 * E) * (z * v + t * (v ^ 2 - 1) / σ)| ≤
      (π' * t ^ 2 / (4 * σ ^ 3) + K * t / (2 * σ ^ 2)) / a ^ 3 := by
  have hI0 : 0 ≤ D⁻¹ := inv_nonneg.2 hD.le
  have hJ0 : 0 ≤ E⁻¹ := inv_nonneg.2 hE.le
  have hR0 : 0 ≤ |z| / D := div_nonneg (abs_nonneg z) hD.le
  have hc : 0 ≤ c := (abs_nonneg _).trans hvP
  have hK0 : 0 ≤ K := by
    simpa [div_mul_cancel₀ K ha.ne'] using mul_nonneg (hI0.trans hI) ha.le
  have hs : |z * (v * P) + t / σ * ((v ^ 2 - 1) * P)| ≤ |z| * c + t / σ * c := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul z, abs_mul (t / σ), abs_of_nonneg (by positivity : 0 ≤ t / σ)]
    gcongr
  rw [show t / σ ^ 2 * P / (D ^ 2 * E) * (z * v + t * (v ^ 2 - 1) / σ) =
      t / σ ^ 2 * D⁻¹ ^ 2 * E⁻¹ * (z * (v * P) + t / σ * ((v ^ 2 - 1) * P)) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / σ ^ 2 * D⁻¹ ^ 2 * E⁻¹)]
  calc _ ≤ t / σ ^ 2 * D⁻¹ ^ 2 * E⁻¹ * (|z| * c + t / σ * c) := by gcongr
    _ = t / σ ^ 2 * c * (|z| / D * D⁻¹ * E⁻¹ + t * D⁻¹ ^ 2 * E⁻¹ / σ) := by ring
    _ ≤ t / σ ^ 2 * c * (1 / a * (K / a) * (K / a) + t * (K / a) ^ 2 * (K / a) / σ) := by
      gcongr
    _ = _ := by
      linear_combination (t / (σ ^ 2 * a ^ 3) * (K + t * K ^ 2 / σ)) * hcK +
        (t ^ 2 / (2 * σ ^ 3 * a ^ 3)) * hK

/-- The algebra behind `SoS.MIS.abs_kernelXXYY_le`, with `D = φ(z)`, `E = φ(w)`. -/
private theorem abs_XXYY_le {t σ c K π' P D E w v a : ℝ} (ht : 0 ≤ t) (hσ : 0 < σ) (hD : 0 < D)
    (hE : 0 < E) (ha : 0 < a) (hcK : c * K = 1 / 2) (hK : K ^ 2 = π' / 2) (hI : D⁻¹ ≤ K / a)
    (hJ : E⁻¹ ≤ K / a) (hS : |w| / E ≤ 1 / a) (hvP : |v * P| ≤ c)
    (hv2P : |(v ^ 2 - 1) * P| ≤ c) :
    |t / σ ^ 2 * P / (D * E ^ 2) * (w * v + (1 - v ^ 2) / σ)| ≤
      (π' * t / (4 * σ ^ 3) + K * t / (2 * σ ^ 2)) / a ^ 3 := by
  have hI0 : 0 ≤ D⁻¹ := inv_nonneg.2 hD.le
  have hJ0 : 0 ≤ E⁻¹ := inv_nonneg.2 hE.le
  have hS0 : 0 ≤ |w| / E := div_nonneg (abs_nonneg w) hE.le
  have hc : 0 ≤ c := (abs_nonneg _).trans hvP
  have hK0 : 0 ≤ K := by
    simpa [div_mul_cancel₀ K ha.ne'] using mul_nonneg (hI0.trans hI) ha.le
  have hs : |w * (v * P) + 1 / σ * (-((v ^ 2 - 1) * P))| ≤ |w| * c + 1 / σ * c := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul w, abs_mul (1 / σ), abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / σ)]
    gcongr
  rw [show t / σ ^ 2 * P / (D * E ^ 2) * (w * v + (1 - v ^ 2) / σ) =
      t / σ ^ 2 * D⁻¹ * E⁻¹ ^ 2 * (w * (v * P) + 1 / σ * (-((v ^ 2 - 1) * P))) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / σ ^ 2 * D⁻¹ * E⁻¹ ^ 2)]
  calc _ ≤ t / σ ^ 2 * D⁻¹ * E⁻¹ ^ 2 * (|w| * c + 1 / σ * c) := by gcongr
    _ = t / σ ^ 2 * c * (D⁻¹ * E⁻¹ * (|w| / E) + D⁻¹ * E⁻¹ ^ 2 / σ) := by ring
    _ ≤ t / σ ^ 2 * c * (K / a * (K / a) * (1 / a) + K / a * (K / a) ^ 2 / σ) := by gcongr
    _ = _ := by
      linear_combination (t / (σ ^ 2 * a ^ 3) * (K + K ^ 2 / σ)) * hcK +
        (t / (2 * σ ^ 3 * a ^ 3)) * hK

theorem abs_kernelXXXX_le (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Icc a (1 - a)) (y : ℝ) : |kernelXXXX t x y| ≤ bound40 t a := by
  obtain ⟨h1, h2, h3⟩ := density_bounds (conditionalArg t (quantile x) (quantile y))
  exact abs_XXXX_le ht.1.le (sigma_pos ⟨by linarith [ht.1], ht.2⟩) (density_pos _) ha.1
    density_zero_mul_sqrt (Real.sq_sqrt (by positivity)) (inv_density_quantile_le ha hx)
    (abs_quantile_div_density_le ha hx hx) h1 h2 h3

theorem abs_kernelXXXY_le (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Icc a (1 - a)) (hy : y ∈ Icc a (1 - a)) : |kernelXXXY t x y| ≤ bound31 t a := by
  obtain ⟨-, h2, h3⟩ := density_bounds (conditionalArg t (quantile x) (quantile y))
  exact abs_XXXY_le ht.1.le (sigma_pos ⟨by linarith [ht.1], ht.2⟩) (density_pos _)
    (density_pos _) ha.1 density_zero_mul_sqrt (Real.sq_sqrt (by positivity))
    (inv_density_quantile_le ha hx) (inv_density_quantile_le ha hy)
    (abs_quantile_div_density_le ha hx hx) h2 h3

theorem abs_kernelXXYY_le (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Icc a (1 - a)) (hy : y ∈ Icc a (1 - a)) : |kernelXXYY t x y| ≤ bound22 t a := by
  obtain ⟨-, h2, h3⟩ := density_bounds (conditionalArg t (quantile x) (quantile y))
  exact abs_XXYY_le ht.1.le (sigma_pos ⟨by linarith [ht.1], ht.2⟩) (density_pos _)
    (density_pos _) ha.1 density_zero_mul_sqrt (Real.sq_sqrt (by positivity))
    (inv_density_quantile_le ha hx) (inv_density_quantile_le ha hy)
    (abs_quantile_div_density_le ha hy hy) h2 h3

/-- `-J_xx = (t/σ) exp((z² - v²)/2)`. -/
private theorem kernelXX_eq_exp {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (x y : ℝ) :
    kernelXX t x y = -(t / sigma t) *
      Real.exp ((quantile x ^ 2 - conditionalArg t (quantile x) (quantile y) ^ 2) / 2) := by
  have := (sigma_pos ht).ne'
  have := (density_pos 0).ne'
  have := (Real.exp_pos (-quantile x ^ 2 / 2)).ne'
  unfold kernelXX plackett
  rw [density_eq (quantile x), density_eq (conditionalArg t (quantile x) (quantile y)),
    show (quantile x ^ 2 - conditionalArg t (quantile x) (quantile y) ^ 2) / 2 =
      -conditionalArg t (quantile x) (quantile y) ^ 2 / 2 - -quantile x ^ 2 / 2 by ring,
    Real.exp_sub]
  field_simp

/-- `J_xy = (1/σ) exp((w² - v²)/2)`. -/
private theorem kernelXY_eq_exp {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (x y : ℝ) :
    kernelXY t x y = (sigma t)⁻¹ *
      Real.exp ((quantile y ^ 2 - conditionalArg t (quantile x) (quantile y) ^ 2) / 2) := by
  have := (sigma_pos ht).ne'
  have := (density_pos 0).ne'
  have := (density_pos (quantile x)).ne'
  have := (Real.exp_pos (-quantile y ^ 2 / 2)).ne'
  unfold kernelXY plackett
  rw [density_eq (quantile y), density_eq (conditionalArg t (quantile x) (quantile y)),
    show (quantile y ^ 2 - conditionalArg t (quantile x) (quantile y) ^ 2) / 2 =
      -conditionalArg t (quantile x) (quantile y) ^ 2 / 2 - -quantile y ^ 2 / 2 by ring,
    Real.exp_sub]
  field_simp

/-- The mean value inequality on the box `[a, 1 - a]`. -/
private theorem abs_sub_le_of_hasDerivAt {f f' : ℝ → ℝ} {a C u u' : ℝ}
    (hf : ∀ x ∈ Icc a (1 - a), HasDerivAt f (f' x) x) (hC : ∀ x ∈ Icc a (1 - a), |f' x| ≤ C)
    (hu : u ∈ Icc a (1 - a)) (hu' : u' ∈ Icc a (1 - a)) : |f u' - f u| ≤ C * |u' - u| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hf x hx).hasDerivWithinAt) (fun x hx ↦ by simpa using hC x hx)
    (convex_Icc a (1 - a)) hu hu'

/-- A combination `(α p + β q)/(1 - t²)` with `|p|, |q| ≤ 1/a` and `|α| + |β| ≤ 1 + t` is at
most `1/(a (1 - t))` in absolute value. -/
private theorem abs_comb_div_le {t a α β p q : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 < a)
    (hp : |p| ≤ 1 / a) (hq : |q| ≤ 1 / a) (hαβ : |α| + |β| ≤ 1 + t) :
    |(α * p + β * q) / (1 - t ^ 2)| ≤ 1 / (a * (1 - t)) := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h3 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs : |α * p + β * q| ≤ (1 + t) / a := by
    calc _ ≤ |α| * |p| + |β| * |q| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |α| * (1 / a) + |β| * (1 / a) := by gcongr
      _ = (|α| + |β|) / a := by ring
      _ ≤ (1 + t) / a := by gcongr
  rw [abs_div, abs_of_pos h3, div_le_div_iff₀ h3 (by positivity)]
  calc |α * p + β * q| * (a * (1 - t)) ≤ (1 + t) / a * (a * (1 - t)) := by gcongr
    _ = 1 * (1 - t ^ 2) := by field_simp; ring

/-- `∂_x ((z² - v²)/2) = ((1 - 2t²) z + t w)/((1 - t²) φ(z))`. -/
private theorem hasDerivAt_logXX {t x : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (w : ℝ) :
    HasDerivAt (fun x ↦ (quantile x ^ 2 - conditionalArg t (quantile x) w ^ 2) / 2)
      (((sigma t ^ 2 - t ^ 2) * (quantile x / density (quantile x)) +
        t * (w / density (quantile x))) / sigma t ^ 2) x := by
  have := (sigma_pos ht).ne'
  have := (density_pos (quantile x)).ne'
  have hq := quantile_deriv hx
  refine (((hq.pow 2).sub (((conditionalArg_deriv_u t (quantile x) w).comp x hq).pow
    2)).div_const 2).congr_deriv ?_
  simp only [Function.comp_apply, conditionalArg, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  field_simp
  ring

/-- `∂_x ((w² - v²)/2) = t (w - t z)/((1 - t²) φ(z))`. -/
private theorem hasDerivAt_logXY_x {t x : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (w : ℝ) :
    HasDerivAt (fun x ↦ (w ^ 2 - conditionalArg t (quantile x) w ^ 2) / 2)
      ((-t ^ 2 * (quantile x / density (quantile x)) + t * (w / density (quantile x))) /
        sigma t ^ 2) x := by
  have := (sigma_pos ht).ne'
  have := (density_pos (quantile x)).ne'
  refine ((((conditionalArg_deriv_u t (quantile x) w).comp x (quantile_deriv hx)).pow
    2).const_sub (w ^ 2) |>.div_const 2).congr_deriv ?_
  simp only [Function.comp_apply, conditionalArg, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  field_simp
  ring

/-- `∂_y ((w² - v²)/2) = t (z - t w)/((1 - t²) φ(w))`. -/
private theorem hasDerivAt_logXY_y {t y : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (z : ℝ) :
    HasDerivAt (fun y ↦ (quantile y ^ 2 - conditionalArg t z (quantile y) ^ 2) / 2)
      (((sigma t ^ 2 - 1) * (quantile y / density (quantile y)) +
        t * (z / density (quantile y))) / sigma t ^ 2) y := by
  have := (sigma_pos ht).ne'
  have := (density_pos (quantile y)).ne'
  have hq := quantile_deriv hy
  refine (((hq.pow 2).sub (((conditionalArg_deriv_v t z (quantile y)).comp y hq).pow
    2)).div_const 2).congr_deriv ?_
  simp only [Function.comp_apply, conditionalArg, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  field_simp
  ring

/-- `-J_xx` decreases by at most the factor `exp(-|x' - x|/(a (1 - t)))` along the box. -/
theorem kernelXX_le_mul_exp (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Icc a (1 - a)) (hx' : x' ∈ Icc a (1 - a)) (hy : y ∈ Icc a (1 - a)) :
    kernelXX t x' y ≤ kernelXX t x y * Real.exp (-(|x' - x| / (a * (1 - t)))) := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hlip := abs_sub_le_of_hasDerivAt
    (f := fun x ↦ (quantile x ^ 2 - conditionalArg t (quantile x) (quantile y) ^ 2) / 2)
    (fun u hu ↦ hasDerivAt_logXX ht' ((box ha).2.2 u hu).1 (quantile y))
    (fun u hu ↦ by
      rw [sigma_sq (Ioo_subset_Icc_self ht')]
      refine abs_comb_div_le ht ha.1 ?_ ?_ ?_
      · rw [abs_div, abs_of_pos (density_pos _)]; exact abs_quantile_div_density_le ha hu hu
      · rw [abs_div, abs_of_pos (density_pos _)]; exact abs_quantile_div_density_le ha hu hy
      · have h : |1 - t ^ 2 - t ^ 2| ≤ 1 :=
          abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
        rw [abs_of_pos ht.1]
        linarith)
    hx hx'
  have h := (abs_le.1 hlip).1
  rw [one_div_mul_eq_div] at h
  rw [kernelXX_eq_exp ht', kernelXX_eq_exp ht', mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.2 (by linarith))
    (neg_nonpos.2 (div_nonneg ht.1.le (sigma_pos ht').le))

theorem kernelXY_le_mul_exp_x (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Icc a (1 - a)) (hx' : x' ∈ Icc a (1 - a)) (hy : y ∈ Icc a (1 - a)) :
    kernelXY t x' y ≤ kernelXY t x y * Real.exp (|x' - x| / (a * (1 - t))) := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hlip := abs_sub_le_of_hasDerivAt
    (f := fun x ↦ (quantile y ^ 2 - conditionalArg t (quantile x) (quantile y) ^ 2) / 2)
    (fun u hu ↦ hasDerivAt_logXY_x ht' ((box ha).2.2 u hu).1 (quantile y))
    (fun u hu ↦ by
      rw [sigma_sq (Ioo_subset_Icc_self ht')]
      refine abs_comb_div_le ht ha.1 ?_ ?_ ?_
      · rw [abs_div, abs_of_pos (density_pos _)]; exact abs_quantile_div_density_le ha hu hu
      · rw [abs_div, abs_of_pos (density_pos _)]; exact abs_quantile_div_density_le ha hu hy
      · rw [abs_neg, abs_of_pos (pow_pos ht.1 2), abs_of_pos ht.1]
        nlinarith [ht.1, ht.2])
    hx hx'
  have h := (abs_le.1 hlip).2
  rw [one_div_mul_eq_div] at h
  rw [kernelXY_eq_exp ht', kernelXY_eq_exp ht', mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
    (inv_nonneg.2 (sigma_pos ht').le)

theorem kernelXY_le_mul_exp_y (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hx : x ∈ Icc a (1 - a)) (hy : y ∈ Icc a (1 - a)) (hy' : y' ∈ Icc a (1 - a)) :
    kernelXY t x y' ≤ kernelXY t x y * Real.exp (|y' - y| / (a * (1 - t))) := by
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hlip := abs_sub_le_of_hasDerivAt
    (f := fun y ↦ (quantile y ^ 2 - conditionalArg t (quantile x) (quantile y) ^ 2) / 2)
    (fun u hu ↦ hasDerivAt_logXY_y ht' ((box ha).2.2 u hu).1 (quantile x))
    (fun u hu ↦ by
      rw [sigma_sq (Ioo_subset_Icc_self ht')]
      refine abs_comb_div_le ht ha.1 ?_ ?_ ?_
      · rw [abs_div, abs_of_pos (density_pos _)]; exact abs_quantile_div_density_le ha hu hu
      · rw [abs_div, abs_of_pos (density_pos _)]; exact abs_quantile_div_density_le ha hu hx
      · rw [show 1 - t ^ 2 - 1 = -t ^ 2 by ring, abs_neg, abs_of_pos (pow_pos ht.1 2),
          abs_of_pos ht.1]
        nlinarith [ht.1, ht.2])
    hy hy'
  have h := (abs_le.1 hlip).2
  rw [one_div_mul_eq_div] at h
  rw [kernelXY_eq_exp ht', kernelXY_eq_exp ht', mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
    (inv_nonneg.2 (sigma_pos ht').le)

end MIS

end SoS
