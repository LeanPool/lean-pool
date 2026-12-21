/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeQuadraticExponential
public import LeanPool.TwoHarmonicPrice.NativeLevyBrownian

/-! # Native Lévy readback for literal scalar tests of the vector martingale -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal RealInnerProductSpace

namespace C201.Levy

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → E}

theorem compensated_of_directional_squares
    (hM : ∀ θ : E, Martingale (fun t ω => ⟪W t ω, θ⟫) F P)
    (hQ : ∀ θ : E, Martingale (fun t ω => ⟪W t ω, θ⟫ ^ 2 - ‖θ‖ ^ 2 * (t : ℝ)) F P)
    (h0 : ∀ᵐ ω ∂P, W 0 ω = 0) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (θ : E) :
    Martingale (compensated W θ) F P :=
  exponential_of_square_compensator (hM θ) (hQ θ) (sq_nonneg _)
    (h0.mono fun ω hω => by simp [hω]) (hc.mono fun _ h => h.inner continuous_const)

theorem original_brownian_of_directional_squares {d : ℕ}
    {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hw : Adapted F W)
    (hM : ∀ θ, Martingale (fun t ω => ⟪W t ω, θ⟫) F P)
    (hQ : ∀ θ, Martingale (fun t ω => ⟪W t ω, θ⟫ ^ 2 - ‖θ‖ ^ 2 * (t : ℝ)) F P)
    (h0 : ∀ᵐ ω ∂P, W 0 ω = 0) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) :
    (∀ i, IsBrownianReal (fun t ω => W t ω i) P) ∧
      (∀ {s t : ℝ≥0},
        s ≤ t →
          Indep (F s) (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance) P) := by
  have hm := compensated_of_directional_squares hM hQ h0 hc
  exact ⟨isBrownianReal_coordinate hw hm h0 hc, fun hst => indep_increment_original hw hm hst⟩

omit [IsProbabilityMeasure P] in
private theorem martingale_sum_rows {ι : Type*} (S : Finset ι) (M : ι → ℝ≥0 → Ω → ℝ)
    (hm : ∀ i, Martingale (M i) F P) : Martingale (∑ i ∈ S, M i) F P := by
  classical
    induction S using Finset.induction_on with
  | empty => simpa using martingale_zero ℝ F P
  | insert i S hi ih => rw [Finset.sum_insert hi]; exact (hm i).add ih

omit [IsProbabilityMeasure P] in
/-- Components and their original compensated products supply the scalar
directional hypotheses in finite-dimensional Euclidean coordinates. -/
theorem directional_squares_of_coordinates {d : ℕ} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : ∀ i, Martingale (fun r ω => W r ω i) F P)
    (hQ :
      ∀ i j, Martingale (fun r ω => W r ω i * W r ω j - (if i = j then (r : ℝ) else 0)) F P)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Martingale (fun r ω => ⟪W r ω, θ⟫) F P ∧
      Martingale (fun r ω => ⟪W r ω, θ⟫ ^ 2 - ‖θ‖ ^ 2 * (r : ℝ)) F P := by
  classical
  have dot (u : EuclideanSpace ℝ (Fin d)) : ⟪u, θ⟫ = ∑ i, θ i * u i := by
    simp [PiLp.inner_apply, RCLike.inner_apply]
  constructor
  · convert
      martingale_sum_rows Finset.univ (fun i => θ i • (fun r ω => W r ω i))
        (fun i => (hM i).smul (θ i)) using
      1
    funext r ω
    simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · let M (i j : Fin d) (r : ℝ≥0) (ω : Ω) := W r ω i * W r ω j - if i = j then (r : ℝ) else 0
    have H :=
      martingale_sum_rows Finset.univ (fun i => ∑ j, (θ i * θ j) • M i j)
        (fun i => martingale_sum_rows Finset.univ _ (fun j => (hQ i j).smul (θ i * θ j)))
    convert H using 1
    funext r ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, dot,
      EuclideanSpace.real_norm_sq_eq, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp [mul_ite, pow_two, Finset.sum_mul]

end C201.Levy
