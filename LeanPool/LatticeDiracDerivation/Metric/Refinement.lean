/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.NativeVariation
public import LeanPool.LatticeDiracDerivation.Core.C19Fourier
public import LeanPool.LatticeDiracDerivation.Metric.Response
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Isotropic limit of the weighted C19 spatial response -/

@[expose] public section
namespace LeanMetric
open Filter Topology LeanDirac
noncomputable section

/-- Continuous extension of the centered second difference on a single
frequency. At zero step use the limiting value, never divide by zero. -/
def centered (t w : ℝ) := w ^ 2 * Real.sinc (t * w / 2) ^ 2

theorem centered_exact (t w : ℝ) :
    t ^ 2 * centered t w = 2 * (1 - Real.cos (t * w)) := by
  have e := Real.cos_two_mul_eq_one_sub (t*w/2)
  rw [show 2*(t*w/2) = t*w by ring] at e
  unfold centered
  rw [e]
  by_cases z : t*w/2 = 0
  · rw [z,Real.sin_zero,Real.sinc_zero]
    have h : t*w = 0 := by linarith
    rw [← mul_assoc, ← mul_pow,h]
    norm_num
  rw [Real.sinc_of_ne_zero z]
  have h : t ≠ 0 ∧ w ≠ 0 := by
    constructor <;> intro h <;> simp [h] at z
  field_simp [h.1,h.2]
  ring

theorem centered_limit {t w : ℕ → ℝ} {W : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 W)) :
    Tendsto (fun n => centered (t n) (w n)) atTop (𝓝 (W ^ 2)) := by
  have hc : Continuous (fun p : ℝ × ℝ => centered p.1 p.2) := by
    unfold centered
    fun_prop
  simpa [centered, Function.comp_def] using (hc.tendsto (0,W)).comp (ht.prodMk_nhds hw)

/-- Projection of a C19 neighbor displacement onto the direction `(i, j, k)`. -/
def proj19 (i j k : ℝ) (b : C19Neighbor) : ℝ :=
  c19PhaseAngle ![i, j, k] b

/-- The C19 transport symbol at the scaled momentum `a • (i, j, k)`. -/
def raw19 (a i j k : ℝ) : ℝ :=
  c19TransportSymbol ![a * i, a * j, a * k]

/-- C19 spatial symbol divided by the squared scale, with an extension to zero scale. -/
def zoom19 (a i j k : ℝ) : ℝ :=
  ∑ b : C19Neighbor, c19Weight b * centered a (proj19 i j k b)

theorem raw_zoom (a i j k : ℝ) : raw19 a i j k = a ^ 2 * zoom19 a i j k := by
  unfold raw19 c19TransportSymbol zoom19
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have phase : c19PhaseAngle ![a * i, a * j, a * k] b = a * proj19 i j k b := by
    simp [proj19, c19PhaseAngle, Fin.sum_univ_three]
    ring
  rw [c19Character, normSq_one_sub_exp_I, phase, ← centered_exact, mul_left_comm]

theorem zoom_zero (i j k : ℝ) : zoom19 0 i j k = 12 * (i ^ 2 + j ^ 2 + k ^ 2) := by
  simp only [zoom19, centered, zero_mul, zero_div, Real.sinc_zero, one_pow, mul_one, proj19]
  rw [← c19_quadratic_symbol_is_phase_square_sum]
  rfl

theorem spatial_refinement {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (i j k : ℝ) :
    Tendsto (fun n => raw19 (a n) i j k) atTop (𝓝 0) ∧
    Tendsto (fun n => zoom19 (a n) i j k) atTop (𝓝 (12 * (i ^ 2 + j ^ 2 + k ^ 2))) := by
  have hc : Continuous (fun t => zoom19 t i j k) := by unfold zoom19 centered; fun_prop
  have h := (hc.tendsto 0).comp ha
  change Tendsto (fun n => zoom19 (a n) i j k) atTop (𝓝 (zoom19 0 i j k)) at h
  rw [zoom_zero] at h
  exact ⟨by simpa [raw_zoom] using (ha.pow 2).mul h, h⟩

/-- Use one time step for both fields. A raw centered frequency can have
a finite gap while losing its spatial variation. The KG readout divides
only the excess over that gap by the squared spatial spacing. -/
theorem nativeAndZoom {a t w : ℕ → ℝ} (i j k M B : ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (nz : ∀ n, a n ≠ 0)
    (shell : ∀ n, centered (t n) (w n) = M + B * raw19 (a n) i j k) :
    Tendsto (fun n => centered (t n) (w n)) atTop (𝓝 M) ∧
    Tendsto (fun n => M + (centered (t n) (w n) - M) / a n ^ 2) atTop
      (𝓝 (M + B * (12 * (i ^ 2 + j ^ 2 + k ^ 2)))) := by
  obtain ⟨hr,hz⟩ := spatial_refinement ha i j k
  constructor
  · simpa [shell] using (hr.const_mul B).const_add M
  · apply ((hz.const_mul B).const_add M).congr'
    filter_upwards with n
    rw [shell,raw_zoom]
    have := nz n
    field_simp
    ring

/-- The spatial increment on the corrected readout still contains the
same stiffness, even if the prepared amplitudes are mesh dependent. -/
theorem gradientLimit {a r p : ℕ → ℝ} {R P : ℝ} (i j k u v : ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 R))
    (hp : Tendsto p atTop (𝓝 P)) :
    Tendsto (fun n => zoom19 (a n) i j k * stiffness (r n) (p n) u v)
      atTop (𝓝 (12 * (i ^ 2 + j ^ 2 + k ^ 2) * stiffness R P u v)) := by
  unfold stiffness
  exact (spatial_refinement ha i j k).2.mul
    (((((hp.mul_const u).sub (hr.mul_const v)).pow 2).div_const 361).const_add (u^2))

/-- A shared conversion from native squared frequencies to physical ones
cannot rescue raw spatial propagation while retaining a finite rest load. -/
theorem rawClock {a scale : ℕ → ℝ} {M : ℝ} (i j k : ℝ)
    (ha : Tendsto a atTop (𝓝 0))
    (rest : Tendsto (fun n => scale n * 361) atTop (𝓝 M)) :
    Tendsto (fun n => scale n * raw19 (a n) i j k) atTop (𝓝 0) := by
  have hs : Tendsto scale atTop (𝓝 (M/361)) := by
    simpa using rest.div_const 361
  simpa using hs.mul (spatial_refinement ha i j k).1

theorem limitMetricTest (R P : ℝ) :
    (∃ c : ℝ, ∀ u v : ℝ, 12 * stiffness R P u v = c * (u ^ 2 + v ^ 2)) ↔
      P = 0 ∧ R ^ 2 = 361 := by
  rw [← scalar_iff]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c/12, fun u v => by linarith [h u v]⟩
  · rintro ⟨c,h⟩
    exact ⟨12*c, fun u v => by rw [h]; ring⟩

/-- An unchanged native vacuum shell with convergent finite frequencies
retains only its rest load in the raw physical frequency. -/
theorem rawFrequency {a t w : ℕ → ℝ} {W : ℝ} (i j k M B : ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 W))
    (shell : ∀ n, centered (t n) (w n) = M + B * raw19 (a n) i j k) :
    W ^ 2 = M := by
  apply tendsto_nhds_unique (centered_limit ht hw)
  simpa [shell] using ((spatial_refinement ha i j k).1.const_mul B).const_add M

/-- Both vacuum readings use precisely the same step and spatial momentum.
These are limits of subtracted symbols, not of the unscaled frequencies. -/
theorem commonVacuum {a t light matter : ℕ → ℝ} (i j k : ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (nz : ∀ n, a n ≠ 0)
    (hl : ∀ n, centered (t n) (light n) = raw19 (a n) i j k)
    (hm : ∀ n, centered (t n) (matter n) = 361 + raw19 (a n) i j k) :
    Tendsto (fun n => centered (t n) (light n) / a n ^ 2) atTop
      (𝓝 (12 * (i ^ 2 + j ^ 2 + k ^ 2))) ∧
    Tendsto (fun n => 361 + (centered (t n) (matter n) - 361) / a n ^ 2) atTop
      (𝓝 (361 + 12 * (i ^ 2 + j ^ 2 + k ^ 2))) := by
  constructor
  · simpa using (nativeAndZoom (t:=t) (w:=light) i j k 0 1 ha nz (by simpa using hl)).2
  · simpa using (nativeAndZoom (t:=t) (w:=matter) i j k 361 1 ha nz (by simpa using hm)).2

end
end LeanMetric
