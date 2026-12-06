/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22E.PolynomialEndpoint
public import LeanPool.C182DirectionalRank.U22E.ExteriorRelativeFourier
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Polynomial

/-! Near-endpoint concentration on a radial segment and its Fourier application.
Restricting to the half-interval just to the right of each test point allows the endpoint
kernel to control every point of the inner half of the segment. -/

@[expose] public section


noncomputable section
namespace U22E.ExteriorCollar

open Set MeasureTheory Polynomial
open scoped Polynomial

/-- A point in the first half of the unit interval is an endpoint of a subinterval of
length one half. This gives the same degree exponent as the Legendre sup norm estimate. -/
theorem polynomial_inner_half (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ n)
    {t : ℝ} (ht : t ∈ Icc 0 (1 / 2 : ℝ)) :
    ‖p.eval (t:ℂ)‖^2 ≤ 2 * ((n:ℝ)+1)^2 * ∫ x in (0:ℝ)..1, ‖p.eval (x:ℂ)‖^2 := by
  let q : ℂ[X] := p.comp (C (t:ℂ) + C ((1/2:ℝ):ℂ) * X)
  have hdeg : q.natDegree ≤ n := by
    have ha : (C (t:ℂ) + C ((1/2:ℝ):ℂ) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hp ha)
  have hev (x : ℝ) : q.eval (x:ℂ) = p.eval ((t+(1/2)*x:ℝ):ℂ) := by
    simp [q, eval_comp]
  have he0 : q.eval 0 = p.eval (t:ℂ) := by simpa using hev 0
  have h := polynomial_endpoint_l2 n q hdeg
  rw [he0] at h
  let f (x : ℝ) := ‖p.eval (x:ℂ)‖^2
  have hc : Continuous f := (p.continuous.comp Complex.continuous_ofReal).norm.pow 2
  have hscale : (∫ x in (0:ℝ)..1, ‖q.eval (x:ℂ)‖^2) = 2 * ∫ x in t..(t+1/2), f x := by
    simp_rw [hev]
    change (∫ x in (0:ℝ)..1, f (t+(1/2)*x)) = _
    rw [intervalIntegral.integral_comp_add_mul f (by norm_num : (1/2:ℝ) ≠ 0)]
    norm_num
  rw [hscale] at h
  have hmono : (∫ x in t..(t+1/2), f x) ≤ ∫ x in (0:ℝ)..1, f x :=
    intervalIntegral.integral_mono_interval ht.1 (by linarith) (by linarith [ht.2])
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (hc.intervalIntegrable _ _)
  have hpos : 0 ≤ ∫ x in t..(t+1/2), f x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  calc
    _ ≤ _ := hsq
    _ = 2*((n:ℝ)+1)^2*(∫ x in t..(t+1/2), f x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)

/-- A continuous function uniformly within `ε` of a degree-`n` polynomial has the
thin-collar energy estimate on this ray. Both errors and the full unit-ray energy are explicit. -/
theorem ray_collar_of_polynomial (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ n)
    (f : ℝ → ℂ) (hf : Continuous f) {ε h : ℝ} (_hε : 0 ≤ ε)
    (hh : h ∈ Icc 0 (1 / 2 : ℝ))
    (ha : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x - p.eval (x : ℂ)‖ ≤ ε) :
    (∫ x in (0:ℝ)..h, ‖f x‖^2) ≤
      10*h*((n:ℝ)+1)^2*((∫ x in (0:ℝ)..1, ‖f x‖^2) + ε^2) := by
  let F (x : ℝ) := ‖f x‖^2
  let P (x : ℝ) := ‖p.eval (x:ℂ)‖^2
  have hF : Continuous F := hf.norm.pow 2
  have hP : Continuous P := (p.continuous.comp Complex.continuous_ofReal).norm.pow 2
  have pair {u v : ℂ} (hu : ‖u-v‖ ≤ ε) : ‖u‖^2 ≤ 2*‖v‖^2 + 2*ε^2 := by
    have htri : ‖u‖ ≤ ‖u-v‖ + ‖v‖ := by simpa using norm_add_le (u-v) v
    have hb : ‖u‖ ≤ ‖v‖+ε := by linarith
    nlinarith [pow_le_pow_left₀ (norm_nonneg u) hb 2, sq_nonneg (‖v‖-ε)]
  have hpoly : (∫ x in (0:ℝ)..1, P x) ≤ 2*(∫ x in (0:ℝ)..1, F x) + 2*ε^2 := calc
    _ ≤ ∫ x in (0:ℝ)..1, (2*F x+2*ε^2) := by
      apply intervalIntegral.integral_mono_on zero_le_one (hP.intervalIntegrable _ _)
        (((continuous_const.mul hF).add continuous_const).intervalIntegrable _ _)
      intro x hx
      apply pair
      rw [norm_sub_rev]
      exact ha x hx
    _ = _ := by
      rw [intervalIntegral.integral_add (f := fun x => 2*F x) (g := fun _ => 2*ε^2)
          ((continuous_const.mul hF).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
      simp
  have hmass : 0 ≤ ∫ x in (0:ℝ)..1, F x :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  let D : ℝ := ((n:ℝ)+1)^2
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hpoint (x : ℝ) (hx : x ∈ Icc 0 h) :
      F x ≤ 10*D*((∫ y in (0:ℝ)..1, F y) + ε^2) := by
    have hxh : x ∈ Icc 0 (1/2:ℝ) := ⟨hx.1,hx.2.trans hh.2⟩
    have happ := pair (ha x ⟨hx.1,by linarith [hxh.2]⟩)
    have htest := polynomial_inner_half n p hp hxh
    change P x ≤ 2*D*(∫ y in (0:ℝ)..1, P y) at htest
    change F x ≤ 2*P x+2*ε^2 at happ
    nlinarith [mul_le_mul_of_nonneg_left hpoly (show 0 ≤ D by linarith),
      mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg ε), mul_nonneg (show 0 ≤ D by linarith) hmass]
  calc
    _ ≤ ∫ _x in (0:ℝ)..h, 10*D*((∫ y in (0:ℝ)..1, F y)+ε^2) :=
      intervalIntegral.integral_mono_on hh.1 (hF.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hpoint
    _ = _ := by simp [D,F]; ring


/-- Band synthesis of square-integrable data on the closed frequency ball defines a
continuous representative at every spatial point. -/
theorem bandSynthesis_continuous {d : ℕ} {b : ℝ} {g : FrequencySpace d → ℂ}
    (hg : MemLp g 2 (volume.restrict (Metric.closedBall 0 b))) :
    Continuous (bandSynthesis b g) := by
  let μ : Measure (FrequencySpace d) := volume.restrict (Metric.closedBall 0 b)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall _
      _).measure_lt_top.ne
  have hL : MemLp g 2 μ := hg
  have h1 := hL.integrable (by norm_num)
  apply continuous_of_dominated (μ := μ) (bound := fun ξ => ‖g ξ‖)
  · intro x
    apply AEStronglyMeasurable.mul _ h1.aestronglyMeasurable
    apply Continuous.aestronglyMeasurable
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)).mul continuous_const)
  · intro x
    filter_upwards with ξ
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  · exact h1.norm
  · filter_upwards with ξ
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)).mul continuous_const)).mul continuous_const

/-- Physical Fourier specialization of the one-dimensional collar energy bound before
angular integration. All unit directions share the same `K` and relative error. -/
theorem fourier_ray_collar (d : ℕ) {P C₀ : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ (a : ℝ) (g : FrequencySpace d → ℂ),
      MemLp g 2 (volume.restrict (Metric.closedBall 0 (P*R))) →
      Real.sqrt (∫ ξ in Metric.closedBall 0 (P*R), ‖g ξ‖^2) ≤
        Real.exp (C₀*R) * exteriorNorm a (bandSynthesis (P*R) g) →
      ∀ {h : ℝ}, h ∈ Icc 0 (1/2:ℝ) → ∀ ω : FrequencySpace d, ‖ω‖ = 1 →
      (∫ t in (0:ℝ)..h, ‖bandSynthesis (P*R) g ((a+t) • ω)‖^2) ≤
        10*h*((⌊K*R⌋₊:ℝ)+1)^2*
          ((∫ t in (0:ℝ)..1, ‖bandSynthesis (P*R) g ((a+t) • ω)‖^2) +
            (Real.exp (-2*R)*exteriorNorm a (bandSynthesis (P*R) g))^2) := by
  obtain ⟨K,hK,hA⟩ := exists_uniform_radial_polynomial d hP hC
  refine ⟨K,hK,?_⟩
  intro R hR a g hg hstrip h hh ω hω
  obtain ⟨p,hdeg,happrox⟩ := hA hR a g hg hstrip ω hω
  exact ray_collar_of_polynomial ⌊K*R⌋₊ p hdeg _
    ((bandSynthesis_continuous hg).comp ((continuous_const.add continuous_id).smul
        continuous_const))
    (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hh happrox


/-- Under the stated strip bound, the exterior Bochner energy is integrable.
If its totalized integral vanished through nonintegrability, the strip estimate would force
zero frequency data almost everywhere and hence identically zero synthesis. -/
theorem bandSynthesis_exterior_integrable {d : ℕ} {a b c : ℝ} {g : FrequencySpace d → ℂ}
    (hg : MemLp g 2 (volume.restrict (Metric.closedBall 0 b)))
    (hstrip : Real.sqrt (∫ ξ in Metric.closedBall 0 b, ‖g ξ‖ ^ 2) ≤
      c * exteriorNorm a (bandSynthesis b g)) :
    IntegrableOn (fun x => ‖bandSynthesis b g x‖^2) {x | a < ‖x‖} := by
  by_contra hfail
  have he : exteriorNorm a (bandSynthesis b g) = 0 := by
    rw [exteriorNorm, integral_undef hfail, Real.sqrt_zero]
  rw [he, mul_zero] at hstrip
  have hi : (∫ ξ in Metric.closedBall 0 b, ‖g ξ‖^2) = 0 :=
    (Real.sqrt_eq_zero (integral_nonneg fun ξ => sq_nonneg _)).1
      (le_antisymm hstrip (Real.sqrt_nonneg _))
  have hz := (integral_eq_zero_iff_of_nonneg (f := fun ξ => ‖g ξ‖^2)
    (fun ξ => sq_nonneg _) ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)).mp hi
  have hf (x : FrequencySpace d) : bandSynthesis b g x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with ξ hξ
    have heq : g ξ = 0 := by simpa using hξ
    simp [heq]
  exact hfail (by simp [hf])


end U22E.ExteriorCollar
