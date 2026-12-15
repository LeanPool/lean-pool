/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14PhysicalPositiveTensorMass
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14PhysicalSincTensorFourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Eq14 Actual Physical Sinc Tensor Tail -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal FourierTransform

namespace C181Broader

/-- The actual mass-one d-fold physical window, using the manuscript's
fixed cycle padding b and the real-radius even-power schedule. -/
@[expose] def eq14RealRadiusSincTensor {d : ℕ} (b R : ℝ) (x : PhysicalSpace d) : ℝ :=
  eq14PhysicalPositiveTensor (eq14ScaledSincWeight (eq14SincPhysicalScale b R) ⌊R⌋₊) x

private theorem eq14_sinc_weight_measurable (a : ℝ) (n : ℕ) : Measurable (eq14ScaledSincWeight a
  n) := by
  unfold eq14ScaledSincWeight eq14SincWindowPower
  exact (continuous_const.mul ((Real.continuous_sinc.comp (continuous_const.mul
    continuous_id)).pow _)).measurable

/-- Integrable, measurable, nonnegative, and normalized in the native
Euclidean Haar measure, without any rotated or synthetic aperture. -/
theorem eq14_real_radius_sinc_tensor_mass {d : ℕ} {b R : ℝ}
    (hb : 0 < b) (hR : 1 ≤ R) :
    Integrable (eq14RealRadiusSincTensor (d:=d) b R) ∧
      Measurable (eq14RealRadiusSincTensor (d:=d) b R) ∧
      (∀ x, 0 ≤ eq14RealRadiusSincTensor (d:=d) b R x) ∧
      (∫ x, eq14RealRadiusSincTensor (d:=d) b R x) = 1 := by
  have hl := (eq14_sinc_real_radius_collar_argument hb (δ := 1) zero_lt_one hR).1
  let w := eq14ScaledSincWeight (eq14SincPhysicalScale b R) ⌊R⌋₊
  obtain ⟨hw, hw₀, hwM⟩ := eq14_scaled_sinc_weight_mass hl ⌊R⌋₊
  obtain ⟨hI, h₀, hM⟩ := eq14_physical_positive_tensor_mass (d := d) w hw hw₀ hwM
  refine ⟨hI, ?_, h₀, hM⟩
  exact Finset.measurable_prod Finset.univ (fun i _ =>
    (eq14_sinc_weight_measurable _ _).comp ((measurable_pi_apply i).comp
      (PiLp.volume_preserving_ofLp (Fin d)).measurable))

/-- An actual coefficient on the fixed physical padding cube yields the
exact normalized d-fold wave, with every phase using the native Fourier sign. -/
theorem eq14_real_radius_sinc_tensor_inverse {d : ℕ} {b : ℝ} (hb : 0 < b) (R : ℝ) :
    ∃ f : PhysicalSpace d → ℂ, Integrable f ∧ Function.support f ⊆ eq14CyclePaddingCube d b ∧
      ∀ x : PhysicalSpace d, (𝓕⁻ f : PhysicalSpace d → ℂ) x =
        (eq14RealRadiusSincTensor b R x : ℂ) := by
  obtain ⟨f, hI, hS, hRep⟩ := eq14_normalized_sinc_one_dim_cycle_producer hb R
  obtain ⟨hI', hS', hRep'⟩ := eq14_physical_cycle_tensor_support (fun _ : Fin d => f) b
    (fun _ => hI) (fun _ => hS)
  refine ⟨eq14PhysicalCycleTensor (fun _ : Fin d => f), hI', hS', ?_⟩
  intro x
  rw [hRep']
  simp only [hRep, eq14RealRadiusSincTensor, eq14PhysicalPositiveTensor, Complex.ofReal_prod]

private theorem eq14_outside_ball_has_coordinate {d : ℕ} {r : ℝ} (hr : 0 < r)
    (x : PhysicalSpace d) (hx : x ∉ Metric.closedBall 0 r) :
    ∃ i : Fin d, r / ((d : ℝ) + 1) ≤ |x.ofLp i| := by
  by_contra hn
  have hi (i : Fin d) : |x.ofLp i| ≤ r / ((d : ℝ) + 1) :=
    (lt_of_not_ge fun h => hn ⟨i, h⟩).le
  have hd : (d : ℝ) ≤ ((d : ℝ) + 1)^2 :=
    by nlinarith only [(Nat.cast_nonneg d : 0 ≤ (d : ℝ)), sq_nonneg (d : ℝ)]
  have h₁ : 0 < (d : ℝ) + 1 := by positivity
  apply hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg x) hr.le).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d, (r / ((d : ℝ) + 1))^2 := Finset.sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
    _ = (d : ℝ) * (r / ((d : ℝ) + 1))^2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((d : ℝ) + 1)^2 * (r / ((d : ℝ) + 1))^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = _ := by field_simp [h₁.ne']

/-- Whole physical d-dimensional collar tail of the actual mass-one sinc
product. The Euclidean outside ball is covered by genuine coordinate
events, whose exact Haar marginals give the finite d loss. -/
theorem eq14_real_radius_sinc_tensor_lintegral_tail {d : ℕ} {b δ : ℝ}
    (hb : 0 < b) (hδ : 0 < δ) :
    ∃ (C ρ : ℝ), 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ {R : ℝ}, 1 ≤ R →
      (∫⁻ x in (Metric.closedBall (0 : PhysicalSpace d) (δ * R))ᶜ,
        ENNReal.ofReal (eq14RealRadiusSincTensor b R x)) ≤
        (d : ℝ≥0∞) * ENNReal.ofReal (C * ρ^(2*⌊R⌋₊)) := by
  let δ₁ := δ / ((d : ℝ) + 1)
  have hδ₁ : 0 < δ₁ := div_pos hδ (by positivity)
  obtain ⟨C, ρ, hC, hρ, hρ₁, hTail⟩ := eq14_scaled_sinc_real_radius_tail hb hδ₁
  refine ⟨C, ρ, hC, hρ, hρ₁, ?_⟩
  intro R hR
  let w := eq14ScaledSincWeight (eq14SincPhysicalScale b R) ⌊R⌋₊
  let W := eq14RealRadiusSincTensor (d:=d) b R
  let η := fun x => ENNReal.ofReal (W x)
  let D : Set ℝ := {t | δ₁ * R ≤ |t|}
  let E (j : Fin d) : Set (PhysicalSpace d) := {x | x.ofLp j ∈ D}
  let S := (Metric.closedBall (0 : PhysicalSpace d) (δ * R))ᶜ
  have hRt : 0 < R := zero_lt_one.trans_le hR
  have hl := (eq14_sinc_real_radius_collar_argument hb hδ hR).1
  obtain ⟨hwi, hw₀, hwM⟩ := eq14_scaled_sinc_weight_mass hl ⌊R⌋₊
  obtain ⟨hI, hM, h₀, _⟩ := eq14_real_radius_sinc_tensor_mass (d:=d) hb hR
  change Integrable W at hI
  change Measurable W at hM
  have hη : Measurable η := hM.ennreal_ofReal
  have hD : MeasurableSet D := measurableSet_le measurable_const continuous_abs.measurable
  have hE (j : Fin d) : MeasurableSet (E j) := hD.preimage
    ((measurable_pi_apply j).comp (PiLp.volume_preserving_ofLp (Fin d)).measurable)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.compl
  have hPoint (x : PhysicalSpace d) : S.indicator η x ≤ ∑ j, (E j).indicator η x := by
    classical
    by_cases hx : x ∈ S
    · have hxx := eq14_outside_ball_has_coordinate (mul_pos hδ hRt) x hx
      obtain ⟨j, hj⟩ := hxx
      have hs : x ∈ E j := by
        change (δ / ((d : ℝ) + 1)) * R ≤ |x.ofLp j|
        rwa [div_mul_eq_mul_div]
      rw [indicator_of_mem hx]
      have hTerm : (E j).indicator η x ≤ ∑ j, (E j).indicator η x :=
        Finset.single_le_sum (f := fun i : Fin d => (E i).indicator η x) (fun _ _ => zero_le)
          (Finset.mem_univ j)
      rwa [indicator_of_mem hs] at hTerm
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hEach (j : Fin d) :
      (∫⁻ x in E j, η x) ≤ ENNReal.ofReal (C * ρ^(2*⌊R⌋₊)) := by
    change (∫⁻ x in E j, ENNReal.ofReal (W x)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hI.integrableOn (Eventually.of_forall h₀)]
    exact ENNReal.ofReal_le_ofReal ((eq14_physical_positive_tensor_marginal w hwM j hD).trans_le
      (hTail hR))
  change (∫⁻ x in S, η x) ≤ _
  calc
    _ = ∫⁻ x, S.indicator η x := (lintegral_indicator hS η).symm
    _ ≤ ∫⁻ x, ∑ j, (E j).indicator η x := lintegral_mono hPoint
    _ = ∑ j, ∫⁻ x in E j, η x := by
      rw [lintegral_finsetSum _ (fun j _ => hη.indicator (hE j))]
      exact Finset.sum_congr rfl (fun j _ => lintegral_indicator (hE j) η)
    _ ≤ ∑ _j : Fin d, ENNReal.ofReal (C * ρ^(2*⌊R⌋₊)) := Finset.sum_le_sum fun j _ => hEach j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end C181Broader
