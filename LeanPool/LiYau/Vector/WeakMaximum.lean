/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.WeakChain
public import LeanPool.LiYau.PositiveGlue

/-! # Weak directional decrease excludes an interior positive cap -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable {α : ι → ℝ} {A χ : X → ℝ} {ψ : ℝ → ℝ} {M : ℝ}
open LiYau.Envelope
variable [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {U : Set X} {r B δ : ℝ} {a : Space μ V}

theorem no_cap (D : Adjoint μ (along V α) A)
    (c : CMDiff ∞ χ) (k : HasCompactSupport χ) (n : ∀ x, 0 ≤ χ x)
    (u : tsupport χ ⊆ U) (t : Continuous f)
    (h : ∀ᵐ z ∂μ, z ∈ U → read μ V none a z = f z)
    (p : 0 < χ x) (q : 0 < f x) (w : ∀ z ∈ U, f z ≤ δ)
    (y : ∀ z ∈ U, 0 < f z → horizontal (along V α) χ z = 0)
    (l : 0 ≤ B) (b : ∀ z ∈ U, -B ≤ A z) (j : B * δ ^ 2 < r)
    (d : ∀ᵐ z ∂μ, z ∈ U → direction μ V α a z ≤ -r) : False := by
  let G := fun z => χ z * deriv expNegInvGlue (f z)
  have C : Continuous G := c.continuous.mul ((Glue.smooth.continuous_deriv (by simp)).comp t)
  have N : ∀ z, 0 ≤ G z := fun z => mul_nonneg (n z) (Glue.nonneg _)
  have K : HasCompactSupport G := k.mul_right
  have P : 0 < ∫ z, G z ∂μ := C.integral_pos_of_hasCompactSupport_nonneg_ne_zero K N
    (x:=x) (mul_pos p (Glue.positive q)).ne'
  obtain ⟨_,e⟩ := Glue.slope_bound
  have H := weak_chain a D c k Glue.smooth expNegInvGlue.zero Glue.bounded e
  have I := C.integrable_of_hasCompactSupport (μ:=μ) K
  let Z := direction μ V α a
  let Y := fun z => (A z * χ z - horizontal (along V α) χ z) * expNegInvGlue (f z)
  have J : Integrable Y μ :=
    (((D.1.mul c.continuous).sub (horizontal_continuous _ c)).mul
      (Glue.smooth.continuous.comp t)).integrable_of_hasCompactSupport
        (k.mul_left.sub (compact _ k)).mul_right
  have R : (∫ z, G z * Z z ∂μ) = ∫ z, Y z ∂μ := by
    refine Eq.trans ?_ (H.trans ?_)
    · apply integral_congr_ae
      filter_upwards [h] with z hz
      by_cases i : z ∈ tsupport χ
      · simp [G,Z,hz (u i)]
      simp [G,image_eq_zero_of_notMem_tsupport i]
    apply integral_congr_ae
    filter_upwards [h] with z hz
    by_cases i : z ∈ tsupport χ
    · simp [Y,hz (u i)]
    simp [Y,image_eq_zero_of_notMem_tsupport i,off _ i]
  have F : -(B * δ^2) * (∫ z, G z ∂μ) ≤ -r * (∫ z, G z ∂μ) := by
    rw [← integral_const_mul,← integral_const_mul]
    refine le_trans (b:=(∫ z, Y z ∂μ)) (integral_mono_ae (I.const_mul _) J ?_) ?_
    · filter_upwards with z
      by_cases i : z ∈ tsupport χ
      · by_cases g : 0 < f z
        · unfold Y G
          rw [y z (u i) g,sub_zero]
          have E := mul_le_mul_of_nonneg_left (Glue.estimate (w z (u i))) (mul_nonneg l (n z))
          have A' := mul_le_mul_of_nonneg_right (b z (u i))
            (mul_nonneg (n z) (expNegInvGlue.nonneg (f z)))
          linarith
        simp [Y,G,Glue.slope,expNegInvGlue.zero_of_nonpos (not_lt.mp g)]
      simp [Y,G,image_eq_zero_of_notMem_tsupport i,off _ i]
    rw [← R]
    apply integral_mono_ae
      ((C.memLp_of_hasCompactSupport (p:=2) K).integrable_mul (Lp.memLp Z)) (I.const_mul _)
    filter_upwards [d] with z hz
    by_cases i : z ∈ tsupport χ
    · rw [Pi.mul_apply,mul_comm (G z)]
      exact mul_le_mul_of_nonneg_right (hz (u i)) (N z)
    simp [G,image_eq_zero_of_notMem_tsupport i]
  exact (mul_lt_mul_of_pos_right (neg_lt_neg j) P).not_ge F

end VectorForm
end
end LiYau
