/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.InnerSections
public import LeanPool.OpaqueSets.Infimum
public import LeanPool.OpaqueSets.Slicing

/-! A fixed body with interior and an outer radius admits a qualitative gap
once the planar width estimate and ordinary rectifiable slicing are supplied.
The bound uses a ball of offsets and is uniform in the competing barrier. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set
open scoped ENNReal

/-- A body between two balls has an explicit barrier-independent Jones excess.
For charts based at the nearest point of each parallel plane to the inner
center, the center distance is precisely the offset length. -/
theorem fixedBodyGap_of_coarea {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (chart : Ω → Space m → PlaneChart m)
    {K : Set (Space (m + 2))} {c o : Space (m + 2)} {C r R : ℝ}
    (hC : 0 < C) (hr : 0 < r) (hR : 0 < R)
    (hinner : Metric.closedBall c r ⊆ K) (houter : K ⊆ Metric.closedBall o R)
    (hcenter : ∀ ω y, y ∈ Metric.closedBall (0 : Space m) (r / 2) →
      dist (chart ω y 0) c ≤ r / 2)
    (hS : hmeasure (m + 1) (frontier K) ≠ ⊤) (hplanar : PlanarWidthEstimate C)
    (hslices : ∀ B : Set (Space (m + 2)), Rectifiable (m + 1) B → BlocksLines K B →
      hmeasure (m + 1) B ≠ ⊤ → Nonempty (FixedBodyCoarea μ chart K B)) :
    let g := volume.real (Metric.closedBall (0 : Space m) (r / 2)) * (C * r ^ 2 / (16 * R))
    0 < g ∧ hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal g ≤ barrierInf K := by
  classical
  let U := Metric.closedBall (0 : Space m) (r / 2)
  let t := C * r ^ 2 / (16 * R)
  let g := volume.real U * t
  change 0 < g ∧ _
  have hmeas : MeasurableSet U := Metric.isClosed_closedBall.measurableSet
  have hvol : 0 < volume.real U := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : Space m) (half_pos hr)).ne'
    measure_closedBall_lt_top.ne
  have ht : 0 < t := by dsimp [t]; positivity
  have hg : 0 < g := mul_pos hvol ht
  refine ⟨hg, ?_⟩
  have hdim : m + 2 - 1 = m + 1 := by omega
  suffices h : hmeasure (m + 2 - 1) (frontier K) / 2 + ENNReal.ofReal g ≤ barrierInf K by
    simpa only [hdim] using h
  apply barrierInf_lower_of_finite hg.le (by simpa only [hdim] using hS)
  intro B hrB hb hf
  rw [hdim] at hrB hf ⊢
  obtain ⟨F⟩ := hslices B hrB hb hf
  have hdir : ∀ᵐ ω ∂μ, g ≤ ∫ y, sectionExcess K B (chart ω y) := by
    filter_upwards [F.regular, F.inner_integrable] with ω hreg hint
    have hpt : ∀ᵐ y ∂(volume : Measure (Space m)),
        U.indicator (fun _ => t) y ≤ sectionExcess K B (chart ω y) := by
      filter_upwards [hreg] with y hy
      by_cases hyU : y ∈ U
      · rw [Set.indicator_of_mem hyU]
        have hnear := hcenter ω y hyU
        rcases hy with ⟨hempty, _⟩ | ⟨hbody, hrect, hfinite, hd⟩
        · have hin : (0 : Space 2) ∈ (chart ω y) ⁻¹' K :=
            hinner (Metric.mem_closedBall.mpr (le_trans hnear (by linarith)))
          simp only [hempty, Set.mem_empty_iff_false] at hin
        · obtain ⟨hw, hdiam⟩ := innerSection_width_diam (chart ω y) hr hinner houter hnear
          have hsq := pow_le_pow_left₀ hr.le hw 2
          have hsmall : t ≤ C * (planeWidth ((chart ω y) ⁻¹' K)) ^ 2 /
              (8 * Metric.diam ((chart ω y) ⁻¹' K)) := by
            dsimp only [t]
            apply (div_le_div_iff₀ (by positivity) (by positivity)).2
            have h₁ := mul_le_mul_of_nonneg_right hdiam (show 0 ≤ 8 * C * r ^ 2 by positivity)
            have h₂ := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 16 * C * R by positivity)
            nlinarith only [h₁, h₂]
          exact hsmall.trans (hplanar _ _ hbody hrect hfinite (blocksLines_section hb _))
      · rw [Set.indicator_of_notMem hyU]
        rcases hy with ⟨hempty, _⟩ | ⟨hbody, hrect, hfinite, hd⟩
        · simp [sectionExcess, hempty]
        · exact le_trans (by positivity) (hplanar _ _ hbody hrect hfinite (blocksLines_section hb
          _))
    have hnon : ∀ᵐ y ∂(volume : Measure (Space m)), 0 ≤ U.indicator (fun _ => t) y := by
      apply ae_of_all
      intro y
      by_cases hy : y ∈ U <;> simp [hy, ht.le]
    have hi := integral_mono_of_nonneg hnon hint hpt
    simpa only [integral_indicator hmeas, setIntegral_const, smul_eq_mul, g] using hi
  have h := integral_mono_ae (integrable_const g) F.outer_integrable hdir
  rw [F.coarea] at h
  have hfactor : g ≤ F.factor * ((hmeasure (m + 1)).real B - (hmeasure (m + 1)).real
    (frontier K) / 2) := by
    simpa using h
  exact unnormalizeGap _ _ _ _ F.pos F.le_one hg.le hfactor

/-- Compactness and nonempty interior provide positive radii around one
chosen point. This accommodates translated bodies as well as centered ones. -/
theorem fullBody_ball_radii {d : ℕ} {K : Set (Space d)} (hK : FullBody K) :
    ∃ (c : Space d) (r R : ℝ), 0 < r ∧ 0 < R ∧
      Metric.closedBall c r ⊆ K ∧ K ⊆ Metric.closedBall c R := by
  rcases hK with ⟨hk, _, c, hc⟩
  obtain ⟨s, hs, hin⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R, hR, hout⟩ := hk.isBounded.subset_closedBall_lt 0 c
  refine ⟨c, s / 2, R, half_pos hs, hR, ?_, hout⟩
  intro x hx
  exact hin (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith)))

/-- Qualitative fixed-body conclusion for arbitrary compact convex bodies with
interior. The radius and the final strictly positive gap are existential, and
the section coarea hypothesis is supplied for each actual finite competitor. -/
theorem fullBody_exists_gap_of_planar_and_coarea {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : Set (Space (m + 2))}
    (hK : FullBody K) (hS : hmeasure (m + 1) (frontier K) ≠ ⊤)
    {C : ℝ} (hC : 0 < C) (hplanar : PlanarWidthEstimate C)
    (hcharts : ∀ c : Space (m + 2), ∃ chart : Ω → Space m → PlaneChart m,
      (∀ ω y, dist (chart ω y 0) c ≤ ‖y‖) ∧
      ∀ B : Set (Space (m + 2)), Rectifiable (m + 1) B → BlocksLines K B →
        hmeasure (m + 1) B ≠ ⊤ → Nonempty (FixedBodyCoarea μ chart K B)) :
    ∃ g : ℝ, 0 < g ∧
      hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal g ≤ barrierInf K := by
  obtain ⟨c, r, R, hr, hR, hin, hout⟩ := fullBody_ball_radii hK
  obtain ⟨chart, hcenter, hslices⟩ := hcharts c
  refine ⟨_, fixedBodyGap_of_coarea μ chart hC hr hR hin hout ?_ hS hplanar hslices⟩
  intro ω y hy
  exact (hcenter ω y).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)

end OpaqueSets
