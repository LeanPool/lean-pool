/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.LocalDetector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Local screen geometry for two outgoing spherical traces -/

@[expose] public section

namespace YoungInterference.Screen

noncomputable section
open scoped Topology
open Filter

/-- Distance to one source, divided by the midpoint-to-detector distance.
z is signed half-separation in these units and s is the baseline projection. -/
def radius (z s : ℝ) : ℝ := Real.sqrt (1 + z ^ 2 + 2 * z * s)

theorem radius_bounds {z s : ℝ} (_hz : |z| ≤ 1) (hs : |s| ≤ 1) :
    1 - |z| ≤ radius z s ∧ radius z s ≤ 1 + |z| := by
  have hm : |z * s| ≤ |z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hs
  have hp := abs_le.mp hm
  have hsq : |z| ^ 2 = z ^ 2 := sq_abs _
  have hl : (1 - |z|) ^ 2 ≤ 1 + z ^ 2 + 2 * z * s := by nlinarith [hp.1]
  have hu : 1 + z ^ 2 + 2 * z * s ≤ (1 + |z|) ^ 2 := by nlinarith [hp.2]
  have hr : 0 ≤ 1 + z ^ 2 + 2 * z * s := (sq_nonneg _).trans hl
  have he : radius z s ^ 2 = 1 + z ^ 2 + 2 * z * s := Real.sq_sqrt hr
  have hn : 0 ≤ radius z s := Real.sqrt_nonneg _
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr _hz) hn]
  · nlinarith [abs_nonneg z, mul_nonneg (abs_nonneg z) hn]

/-- Rationalized distance difference, with its finite expression also defined
at inverse distance zero. -/
def pathDifference (d s invR : ℝ) : ℝ :=
  2 * d * s / (radius (d * invR / 2) s + radius (-(d * invR / 2)) s)

theorem pathDifference_exact (d s invR : ℝ) (hi : 0 < invR) (hs : |s| ≤ 1)
    (hz : |d * invR / 2| < 1) :
    (radius (d * invR / 2) s - radius (-(d * invR / 2)) s) / invR =
      pathDifference d s invR := by
  let z := d * invR / 2
  have hp := (radius_bounds hz.le hs).1
  have hm := (radius_bounds (by simpa only [abs_neg] using hz.le : |(-z)| ≤ 1) hs).1
  have hp' : 0 ≤ 1 + z ^ 2 + 2 * z * s := by
    have hh := (abs_le.mp (show |z * s| ≤ |z| by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hs)).1
    nlinarith [sq_nonneg (1 - |z|), sq_abs z]
  have hm' : 0 ≤ 1 + (-z) ^ 2 + 2 * (-z) * s := by
    have hh := (abs_le.mp (show |z * s| ≤ |z| by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hs)).2
    nlinarith [sq_nonneg (1 - |z|), sq_abs z]
  have hsum : 0 < radius z s + radius (-z) s := by
    change |z| < 1 at hz
    change 1 - |z| ≤ radius z s at hp
    rw [abs_neg] at hm
    linarith
  unfold pathDifference
  change (radius z s - radius (-z) s) / invR =
    2 * d * s / (radius z s + radius (-z) s)
  rw [div_eq_div_iff hi.ne' hsum.ne']
  have h₁ : radius z s ^ 2 = _ := Real.sq_sqrt hp'
  have h₂ : radius (-z) s ^ 2 = _ := Real.sq_sqrt hm'
  calc
    _ = radius z s ^ 2 - radius (-z) s ^ 2 := by ring
    _ = _ := by rw [h₁, h₂]; dsimp [z]; ring

/-- A finite-distance geometric phase budget. -/
theorem pathDifference_error (d s invR : ℝ) (hs : |s| ≤ 1)
    (hz : |d * invR / 2| ≤ 1 / 2) :
    |pathDifference d s invR - d * s| ≤ 2 * |d * s| * |d * invR / 2| := by
  let z := d * invR / 2
  have hp := radius_bounds (show |z| ≤ 1 by linarith) hs
  have hm := radius_bounds (show |(-z)| ≤ 1 by rw [abs_neg]; linarith) hs
  rw [abs_neg] at hm
  let r := radius z s + radius (-z) s
  have hr : 1 ≤ r := by dsimp [r]; linarith [hp.1, hm.1]
  have hgap : |2 - r| ≤ 2 * |z| := by
    apply abs_le.mpr
    dsimp [r]
    constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]
  have he : pathDifference d s invR - d * s = (d * s) * (2 - r) / r := by
    unfold pathDifference
    change 2 * d * s / r - d * s = _
    field_simp [show r ≠ 0 by linarith]
  rw [he, abs_div, abs_mul, abs_of_pos (by linarith : 0 < r)]
  rw [div_le_iff₀ (by linarith : 0 < r)]
  calc
    |d * s| * |2 - r| ≤ |d * s| * (2 * |z|) :=
      mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
    _ = 2 * |d * s| * |z| := by ring
    _ ≤ 2 * |d * s| * |z| * r := le_mul_of_one_le_right (by positivity) hr

/-- Demodulated local amplitude after removing a common phase and multiplying
by midpoint-to-screen distance. The sign selects the launch control. -/
def amplitude (d s k invR sign : ℝ) : ℂ :=
  (↑(radius (-(d * invR / 2)) s)⁻¹ : ℂ) +
    (sign : ℂ) * (↑(radius (d * invR / 2) s)⁻¹ : ℂ) *
      phasor (k * pathDifference d s invR)

/-- Squared modulus of the two-source amplitude with common range scaling. -/
def intensity (d s k invR sign : ℝ) : ℝ :=
  Complex.normSq (amplitude d s k invR sign)

@[simp] theorem radius_zero (s : ℝ) : radius 0 s = 1 := by simp [radius]

@[simp] theorem pathDifference_zero (d s : ℝ) : pathDifference d s 0 = d * s := by
  simp [pathDifference]
  ring

theorem amplitude_tendsto (d s k sign : ℝ) :
    Tendsto (fun r => amplitude d s k r sign) (𝓝 0)
      (𝓝 (1 + (sign : ℂ) * phasor (k * (d * s)))) := by
  have hc : ContinuousAt (fun r : ℝ => radius (d * r / 2) s) 0 := by
    unfold radius
    fun_prop
  have hm : ContinuousAt (fun r : ℝ => radius (-(d * r / 2)) s) 0 := by
    unfold radius
    fun_prop
  have hc1 : Tendsto (fun r : ℝ => radius (d * r / 2) s) (𝓝 0) (𝓝 1) := by
    simpa using hc.tendsto
  have hm1 : Tendsto (fun r : ℝ => radius (-(d * r / 2)) s) (𝓝 0) (𝓝 1) := by
    simpa using hm.tendsto
  have hd : Tendsto (pathDifference d s) (𝓝 0) (𝓝 (d * s)) := by
    have ht := tendsto_const_nhds.div (hc1.add hm1) (by norm_num : (1 : ℝ) + 1 ≠ 0)
      (f := fun _ : ℝ => 2 * d * s)
    change Tendsto (pathDifference d s) (𝓝 0) (𝓝 (d * s))
    have he : pathDifference d s = (fun _ : ℝ => 2 * d * s) /
        (fun r => radius (d * r / 2) s + radius (-(d * r / 2)) s) := by
      funext r
      rfl
    rw [he]
    simpa only [show 2 * d * s / (1 + 1) = d * s by ring] using ht
  have hp : Continuous phasor := by
    have he : phasor = fun t => (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp only [phasor, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_zero]
    rw [he]
    fun_prop
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hc1.inv₀ (by norm_num : (1 : ℝ) ≠ 0))
  have hl := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (hm1.inv₀ (by norm_num : (1 : ℝ) ≠ 0))
  simpa [amplitude, Function.comp_def] using hl.add ((hr.const_mul (sign : ℂ)).mul
    ((hp.tendsto _).comp (hd.const_mul k)))

theorem intensity_far (d s k : ℝ) :
    Tendsto (fun r => intensity d s k r 1) (𝓝 0)
      (𝓝 (4 * Real.cos (k * (d * s) / 2) ^ 2)) ∧
    Tendsto (fun r => intensity d s k r (-1)) (𝓝 0)
      (𝓝 (4 * Real.sin (k * (d * s) / 2) ^ 2)) := by
  constructor
  · simpa [intensity, Function.comp_def, reinforcement_factor] using
      (Complex.continuous_normSq.tendsto _).comp (amplitude_tendsto d s k 1)
  · simpa [intensity, Function.comp_def, ← sub_eq_add_neg, opposite_factor] using
      (Complex.continuous_normSq.tendsto _).comp (amplitude_tendsto d s k (-1))


/-- On a plane at normal distance L, a ray with baseline sine s reaches
offset L*s/sqrt(1-s²). Equal increments in s become equal offsets near the axis. -/
def planeOffset (L s : ℝ) : ℝ := L * s / Real.sqrt (1 - s ^ 2)

theorem adjacent_spacing (L : ℝ) (hL : L ≠ 0) (m : ℤ) :
    Tendsto (fun q : ℝ =>
      (planeOffset L (((m : ℝ) + 1) * q) - planeOffset L ((m : ℝ) * q)) / (L * q))
      (𝓝[≠] 0) (𝓝 1) := by
  have he (r : ℝ) :
      Tendsto (fun q : ℝ => r / (Real.sqrt (1 - (r * q) ^ 2))) (𝓝 0) (𝓝 r) := by
    have hc : ContinuousAt (fun q : ℝ => Real.sqrt (1 - (r * q) ^ 2)) 0 := by fun_prop
    have ht : Tendsto (fun q : ℝ => Real.sqrt (1 - (r * q) ^ 2)) (𝓝 0) (𝓝 1) := by
      simpa using hc.tendsto
    have hu := tendsto_const_nhds.div ht (one_ne_zero : (1 : ℝ) ≠ 0) (f := fun _ : ℝ => r)
    change Tendsto (fun q => r / Real.sqrt (1 - (r * q) ^ 2)) (𝓝 0) (𝓝 (r / 1)) at hu
    simpa using hu
  have ht := (he ((m : ℝ) + 1)).sub (he m)
  rw [show ((m : ℝ) + 1) - (m : ℝ)=1 by ring] at ht
  refine ht.mono_left nhdsWithin_le_nhds |>.congr' ?_
  have hne : ∀ᶠ q : ℝ in 𝓝[≠] 0, q ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hne] with q hq
  unfold planeOffset
  field_simp [hL, hq]

end
end YoungInterference.Screen
