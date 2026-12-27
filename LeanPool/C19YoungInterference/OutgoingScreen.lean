/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Port of the MIT-licensed upstream proof by G. D. Partin. -/
module

public import LeanPool.C19YoungInterference.LocalScreen
public import LeanPool.C19YoungInterference.PulseReference

/-! # Local screen for the same pair of explicit outgoing launch profiles -/

@[expose] public section

namespace YoungInterference.OutgoingScreen

noncomputable section
open Native Amplitude Refinement Window Screen ScreenPulse ScreenPlacement
  PulseReference LocalScreen PeriodicSampling Filter
open scoped Topology

/-- The periodic origin, placed at the physical detector by the shot coordinates. -/
def detectorSite (m : ℕ) : Torus (meshSize m) := 0

/-- The two periodized outgoing profiles in detector-centered coordinates. -/
def shot (L R d s sign : ℝ) (offset : Point) (t : ℝ) (x : Point) : ℝ :=
  let p := offset + detectorPoint R s
  periodize L (spherical profile speed (offset + portPoint d)) t (x + p) +
    sign * periodize L (spherical profile speed (offset + portPoint (-d))) t (x + p)

theorem separation_offset (q x y : Point) :
    separation (q + x) (q + y) = separation x y := by
  unfold separation
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  ring

private theorem detector_trace (L R d s sign : ℝ) (offset : Point) (hL : 0 < L)
    (hR : 0 < R) (hs : |s| ≤ 1)
    (hp : ∀ i, 0 ≤ (offset + detectorPoint R s) i ∧ (offset + detectorPoint R s) i < L)
    (t : ℝ) :
    (shot L R d s sign offset t 0 : ℂ) =
      pairTrace speed (R * radius (-(d * R⁻¹ / 2)) s) (R * radius (d
        * R⁻¹ / 2) s) sign signal t := by
  simp only [shot, zero_add, periodize_on_cell L hL _ t _ hp]
  simp only [spherical, separation_offset]
  exact spherical_pair_at_detector R d s speed sign t hR hs profile

/-- This screen theorem takes source locations and a flight window as
preparation data. The native histories are the samples of the displayed
outgoing pair. The phase and intensity are conclusions. -/
theorem outgoing_screen (h L R d s sign margin : ℝ) (offset : Point)
    (hh : 0 ≤ h) (hL : 0 < L) (hR : 0 < R) (hs : |s| ≤ 1)
    (hz : |d * R⁻¹ / 2| < 1) (hCFL : 96 * h ^ 2 ≤ 3)
    (hm : 0 < margin) (hmL : margin < L)
    (hp : ∀ i, 0 ≤ (offset + detectorPoint R s) i ∧ (offset + detectorPoint R s) i < L)
    (hc₀ : ∀ i, margin + speed * (h * L + 5 / 2) < (offset + portPoint d) i ∧
      (offset + portPoint d) i < L - margin - speed * (h * L + 5 / 2))
    (hc₁ : ∀ i, margin + speed * (h * L + 5 / 2) < (offset + portPoint (-d)) i ∧
      (offset + portPoint (-d)) i < L - margin - speed * (h * L + 5 / 2))
    (ha₀ : 5 / 2 < (R * radius (-(d * R⁻¹ / 2)) s) / speed)
    (ha₁ : 5 / 2 < (R * radius (d * R⁻¹ / 2) s) / speed)
    (hb₀ : (R * radius (-(d * R⁻¹ / 2)) s) / speed - 3 / 2 ≤ h * L)
    (hb₁ : (R * radius (d * R⁻¹ / 2) s) / speed - 3 / 2 ≤ h * L) :
    let omega : ℝ := 1 / 10
    let f := fun m => sample (N := meshSize m) h L (shot L R d s sign offset)
    (∀ m, Tendsto (fun a => observedPower (screenDetector h L omega m (detectorSite m)) h a R⁻¹
      (f m 0) (f m 1)) (𝓝[≠] 0)
      (𝓝 (Complex.normSq ((screenDetector h L omega m (detectorSite m)).tangentRecord h
        (f m 0) (f m 1) / ((R⁻¹ : ℝ) : ℂ))))) ∧
    Tendsto (fun m => Complex.normSq ((screenDetector h L omega m (detectorSite m)).tangentRecord h
      (f m 0) (f m 1) / ((R⁻¹ : ℝ) : ℂ))) atTop
      (𝓝 (Complex.normSq (tone omega signal) * Screen.intensity d s (omega / speed) R⁻¹ sign)) := by
  dsimp only
  obtain ⟨C₀, hC₀, U, hU⟩ := periodic_pulse_reference L margin (h * L) hL hm hmL _ hc₀
  obtain ⟨C₁, hC₁, V, hV⟩ := periodic_pulse_reference L margin (h * L) hL hm hmL _ hc₁
  let p := offset + detectorPoint R s
  let F := (U.pair V sign).translate p
  have hF : F.field = shot L R d s sign offset := by
    funext t x
    change U.field t (x + p) + sign * V.field t (x + p) = _
    rw [hU, hV]
    rfl
  let r₀ := R * radius (-(d * R⁻¹ / 2)) s
  let r₁ := R * radius (d * R⁻¹ / 2) s
  obtain ⟨D, hD, hcontinuous, hlip⟩ := continuous_lipschitz_trace speed r₀ r₁ sign
  have hr0 : radius (-(d * R⁻¹ / 2)) s / R⁻¹ = r₀ := by simp [r₀, div_inv_eq_mul, mul_comm]
  have hr1 : radius (d * R⁻¹ / 2) s / R⁻¹ = r₁ := by simp [r₁, div_inv_eq_mul, mul_comm]
  have ht : Function.support (toneIntegrand (1 / 10) (pairTrace speed r₀ r₁ sign signal)) ⊆
      Set.Ioc 0 (h * L) :=
    complete_window _ speed r₀ r₁ sign (h * L) (by dsimp [r₀]; linarith)
      (by dsimp [r₁]; linarith) hb₀ hb₁
  have hb : 0 ≤ C₀ + |sign| * C₁ := by positivity
  have hmain := ordered_periodic_screen_power h L (1 / 10) _ _ D d s R⁻¹ sign hh hL.le hb hb hD
    hCFL (inv_pos.mpr hR) hs hz detectorSite F signal (reference_integrable _) ?_
  · simpa only [hF, speed] using hmain
  · dsimp only
    rw [hr0, hr1]
    refine ⟨hcontinuous, hlip, ht, fun m j => ?_⟩
    have hpos : position L (detectorSite m) = 0 := by
      let _ : NeZero (meshSize m) := ⟨by unfold meshSize; positivity⟩
      funext i
      simp [position, detectorSite]
    rw [hpos, hF]
    exact detector_trace L R d s sign offset hL hR hs hp _

/-- Side length of a box that clears both pulse fronts during the observation. -/
def extent (R d : ℝ) : ℝ := 32 * (R + |d| / 2 + 16)
/-- Coordinate time step divided by site spacing throughout refinement. -/
def clockRatio : ℝ := 1 / (32 * speed)
/-- The center of the finite periodic box before moving its origin to the detector. -/
def origin (R d : ℝ) : Point := fun _ => extent R d / 2

private theorem speed_sq : speed ^ 2 = 12 := Real.sq_sqrt (by norm_num)

private theorem detector_extent (R s : ℝ) (hR : 0 ≤ R) (hs : |s| ≤ 1) (i : Fin 3) :
    |detectorPoint R s i| ≤ R := by
  have hr := abs_le.mp hs
  have ha : Real.sqrt (1 - s ^ 2) ≤ 1 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith⟩
  fin_cases i
  · change |R * s| ≤ R
    rw [abs_mul, abs_of_nonneg hR]
    simpa using mul_le_mul_of_nonneg_left hs hR
  · change |R * Real.sqrt (1 - s ^ 2)| ≤ R
    rw [abs_of_nonneg (mul_nonneg hR (Real.sqrt_nonneg _))]
    simpa using mul_le_mul_of_nonneg_left ha hR
  · simpa [detectorPoint] using hR

private theorem port_extent (d : ℝ) (i : Fin 3) : |portPoint d i| ≤ |d| / 2 := by
  fin_cases i
  · change |d / 2| ≤ |d| / 2
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
  all_goals
    change |(0 : ℝ)| ≤ |d| / 2
    rw [abs_zero]
    positivity

/-- The geometrical premises admit an explicit family at every sufficiently
large distance, holding baseline, launch profile and coordinate units fixed. -/
theorem screen_family (R d s sign : ℝ) (hR : |d| / 2 + 16 ≤ R) (hs : |s| ≤ 1) :
    let h := clockRatio
    let L := extent R d
    let omega : ℝ := 1 / 10
    let f := fun m => sample (N := meshSize m) h L (shot L R d s sign (origin R d))
    (∀ m, Tendsto (fun a => observedPower (screenDetector h L omega m (detectorSite m)) h a R⁻¹
      (f m 0) (f m 1)) (𝓝[≠] 0)
      (𝓝 (Complex.normSq ((screenDetector h L omega m (detectorSite m)).tangentRecord h
        (f m 0) (f m 1) / ((R⁻¹ : ℝ) : ℂ))))) ∧
    Tendsto (fun m => Complex.normSq ((screenDetector h L omega m (detectorSite m)).tangentRecord h
      (f m 0) (f m 1) / ((R⁻¹ : ℝ) : ℂ))) atTop
      (𝓝 (Complex.normSq (tone omega signal) * Screen.intensity d s (omega / speed) R⁻¹ sign)) := by
  dsimp only
  have hd := abs_nonneg d
  have hRp : 0 < R := by linarith
  have hLp : 0 < extent R d := by unfold extent; positivity
  have ht : speed * (clockRatio * extent R d) = R + |d| / 2 + 16 := by
    unfold clockRatio extent
    field_simp [speed_pos.ne']
  have hc : speed < 4 := by nlinarith [speed_sq, speed_pos]
  have hCFL : 96 * clockRatio ^ 2 ≤ 3 := by
    unfold clockRatio
    rw [one_div, inv_pow, mul_pow, speed_sq]
    norm_num
  have hz : |d * R⁻¹ / 2| < 1 := by
    rw [show d * R⁻¹ / 2 = (d / 2) / R by ring, abs_div, abs_div, abs_of_nonneg hRp.le]
    rw [show |(2 : ℝ)| = 2 by norm_num]
    exact (div_lt_iff₀ hRp).2 (by linarith)
  have hp (i : Fin 3) :
      0 ≤ (origin R d + detectorPoint R s) i ∧ (origin R d + detectorPoint R s) i < extent R d := by
    have hv := abs_le.mp (detector_extent R s hRp.le hs i)
    simp only [origin, extent, Pi.add_apply]
    constructor <;> linarith [hv.1, hv.2]
  have hports (b : ℝ) (hb : |b| = |d|) (i : Fin 3) :
      1 + speed * (clockRatio * extent R d + 5 / 2) < (origin R d + portPoint b) i ∧
      (origin R d + portPoint b) i < extent R d - 1 - speed * (clockRatio * extent R d
        + 5 / 2) := by
    have hv := abs_le.mp (port_extent b i)
    rw [hb] at hv
    rw [mul_add, ht]
    simp only [origin, extent, Pi.add_apply]
    constructor <;> linarith [hv.1, hv.2]
  have harr (z : ℝ) (he : |z| = |d * R⁻¹ / 2|) :
      5 / 2 < (R * radius z s) / speed ∧
      (R * radius z s) / speed - 3 / 2 ≤ clockRatio * extent R d := by
    have hbounds := radius_bounds (he ▸ hz.le) hs
    have hlow := mul_le_mul_of_nonneg_left hbounds.1 hRp.le
    have hhigh := mul_le_mul_of_nonneg_left hbounds.2 hRp.le
    have heq : R * |z| = |d| / 2 := by
      rw [he, abs_div, abs_mul, abs_inv, abs_of_nonneg hRp.le]
      rw [show |(2 : ℝ)| = 2 by norm_num]
      field_simp [hRp.ne']
    rw [mul_sub, heq] at hlow
    rw [mul_add, heq] at hhigh
    refine ⟨(lt_div_iff₀ speed_pos).2 (by linarith), ?_⟩
    suffices hlt : (R * radius z s) / speed ≤ clockRatio * extent R d by linarith
    apply (div_le_iff₀ speed_pos).2
    rw [mul_comm (clockRatio * extent R d), ht]
    linarith
  have ha₀ := harr (-(d * R⁻¹ / 2)) (abs_neg _)
  have ha₁ := harr (d * R⁻¹ / 2) rfl
  exact outgoing_screen clockRatio (extent R d) R d s sign 1 (origin R d)
    (div_nonneg (by norm_num) (mul_nonneg (by norm_num) speed_pos.le)) hLp hRp hs hz hCFL (by
      norm_num)
    (by unfold extent; linarith) hp (hports d rfl) (hports (-d) (abs_neg _))
    ha₀.1 ha₁.1 ha₀.2 ha₁.2

/-- Far-screen limit of the refinement targets in `screen_family`. -/
theorem far_family (d s : ℝ) :
    Tendsto (fun R : ℝ => Complex.normSq (tone (1 / 10) signal) *
        Screen.intensity d s ((1 / 10) / speed) R⁻¹ 1) atTop
      (𝓝 (Complex.normSq (tone (1 / 10) signal) *
        (4 * Real.cos (((1 / 10) / speed) * (d * s) / 2) ^ 2))) ∧
    Tendsto (fun R : ℝ => Complex.normSq (tone (1 / 10) signal) *
        Screen.intensity d s ((1 / 10) / speed) R⁻¹ (-1)) atTop
      (𝓝 (Complex.normSq (tone (1 / 10) signal) *
        (4 * Real.sin (((1 / 10) / speed) * (d * s) / 2) ^ 2))) := by
  obtain ⟨hp, hn⟩ := intensity_far d s ((1 / 10) / speed)
  exact ⟨(hp.comp tendsto_inv_atTop_zero).const_mul _,
    (hn.comp tendsto_inv_atTop_zero).const_mul _⟩

end
end YoungInterference.OutgoingScreen
