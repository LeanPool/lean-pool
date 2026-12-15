/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22E.PolarCollarEstimate
public import LeanPool.C182DirectionalRank.U22E.RadialCollarEnergy

/-! # Fourier Annulus -/

@[expose] public section

open Set MeasureTheory Metric
noncomputable section

namespace U22E.ExteriorCollar

/-- The unnormalized squared energy in the physical open shell has the explicit
degree and exponential-error factors in Draft 1, Appendix C. -/
theorem fourier_annulus_collar (d : ℕ) [NeZero d] {a P C₀ : ℝ}
    (ha : 0 < a) (hP : 0 ≤ P) (hC : 0 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (g : FrequencySpace d → ℂ),
      MemLp g 2 (volume.restrict (closedBall 0 (P*R))) →
      Real.sqrt (∫ ξ in closedBall 0 (P*R), ‖g ξ‖^2) ≤
        Real.exp (C₀*R) * exteriorNorm a (bandSynthesis (P*R) g) →
      ∀ {h : ℝ}, h ∈ Icc 0 (1/2:ℝ) →
      (∫ x in {x : FrequencySpace d | a < ‖x‖ ∧ ‖x‖ < a+h}, ‖bandSynthesis (P*R) g x‖^2) ≤
        10*h*((⌊K*R⌋₊:ℝ)+1)^2*(a+1)^(d-1) *
          ((a^(d-1))⁻¹ + Real.exp (-4*R) * (volume : Measure (FrequencySpace d)).toSphere.real
              univ) *
          exteriorNorm a (bandSynthesis (P*R) g)^2 := by
  obtain ⟨K,hK,hRay⟩ := fourier_ray_collar d hP hC
  refine ⟨K,hK,?_⟩
  intro R hR g hg hstrip h hh
  let f := bandSynthesis (P*R) g
  let Q := 10*h*((⌊K*R⌋₊:ℝ)+1)^2
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (by norm_num) hh.1) (sq_nonneg _)
  have hrr (ω : sphere (0:FrequencySpace d) 1) :
      (∫ t in 0..h, ‖f ((a+t) • (ω:FrequencySpace d))‖^2) ≤
        Q*(∫ t in (0:ℝ)..1, ‖f ((a+t) • (ω:FrequencySpace d))‖^2) +
          Q*(Real.exp (-2*R)*exteriorNorm a f)^2 := by
    simpa only [mul_add, Q, f] using
      hRay hR a g hg hstrip hh (ω:FrequencySpace d) (mem_sphere_zero_iff_norm.mp ω.property)
  have hmass := annulus_le_of_uniform_rays volume (bandSynthesis_continuous hg) ha
    hh.1 (show h ≤ 1 by linarith [hh.2]) hQ (bandSynthesis_exterior_integrable hg hstrip) hrr
  have hnorm : exteriorNorm a f ^ 2 =
      ∫ x in {x : FrequencySpace d | a < ‖x‖}, ‖f x‖^2 :=
    Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)
  have he : Real.exp (-2*R)^2 = Real.exp (-4*R) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  convert hmass using 1
  simp only [finrank_euclideanSpace_fin]
  change _ = (a+1)^(d-1)*Q/a^(d-1) *
    (∫ x in {x : FrequencySpace d | a < ‖x‖}, ‖f x‖^2) +
    (a+1)^(d-1)*(Q*(Real.exp (-2*R)*exteriorNorm a f)^2) *
    (volume : Measure (FrequencySpace d)).toSphere.real univ
  rw [← hnorm, mul_pow, he]
  dsimp only [Q, f]
  ring


/-- Taking the collar width to be exactly the reciprocal cube of the large parameter
gives an exterior-relative inverse-linear physical energy bound with uniform constant. -/
theorem inverse_cube_collar_fraction (d : ℕ) [NeZero d] {a P C₀ : ℝ}
    (ha : 0 < a) (hP : 0 ≤ P) (hC : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 2 ≤ R → ∀ (g : FrequencySpace d → ℂ),
      MemLp g 2 (volume.restrict (closedBall 0 (P*R))) →
      Real.sqrt (∫ ξ in closedBall 0 (P*R), ‖g ξ‖^2) ≤
        Real.exp (C₀*R) * exteriorNorm a (bandSynthesis (P*R) g) →
      (∫ x in {x : FrequencySpace d | a < ‖x‖ ∧ ‖x‖ < a + (R^3)⁻¹},
        ‖bandSynthesis (P*R) g x‖^2) ≤ C / R * exteriorNorm a (bandSynthesis (P*R) g)^2 := by
  obtain ⟨K,hK,h⟩ := fourier_annulus_collar d ha hP hC
  let S := (volume : Measure (FrequencySpace d)).toSphere.real univ
  let U := (a+1)^(d-1)
  let V := (a^(d-1))⁻¹ + S
  have hS : 0 ≤ S := measureReal_nonneg
  have hU : 0 < U := pow_pos (by linarith) _
  have hV : 0 < V := add_pos_of_pos_of_nonneg (inv_pos.mpr (pow_pos ha _)) hS
  refine ⟨10*(K+1)^2*U*V, by positivity, ?_⟩
  intro R hR g hg hstrip
  have hr : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hcube : 2 ≤ R^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hR 3]
  have hh : (R^3)⁻¹ ∈ Icc (0:ℝ) (1/2) :=
    ⟨inv_nonneg.mpr (pow_nonneg hr.le _), by rw [inv_eq_one_div]; gcongr⟩
  have hx := h hr1 g hg hstrip hh
  have hfloor := Nat.floor_le (mul_nonneg hK.le hr.le)
  have hdegree : ((⌊K*R⌋₊:ℝ)+1)^2 ≤ ((K+1)*R)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have hexp : Real.exp (-4*R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hweight : (a^(d-1))⁻¹ + Real.exp (-4*R)*S ≤ V :=
    add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right hexp hS)
  apply hx.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ 10*(R^3)⁻¹*((K+1)*R)^2*U*V := by
      apply mul_le_mul _ hweight (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdegree (by positivity)) hU.le
    _ = _ := by field_simp


end U22E.ExteriorCollar
