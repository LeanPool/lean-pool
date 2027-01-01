/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Volume

/-! # Integrating an exponential distance weight under local doubling -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R t r s M : ℝ} {x y o : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

/-- An exponent dominating the volume growth supplied by the doubling constant. -/
def growthRate (c : ℝ) := 4*log c + 1
/-- The prefactor in the exponential estimate for iterated volume growth. -/
def growthCost (c : ℝ) := c^2*exp (4*log c)
/-- The summed bound for the volume contribution of unit-width annuli. -/
def radialCost (c : ℝ) := growthCost c * ∑' n : ℕ, exp (-(n:ℝ))

theorem growthRate_one (hc : 1 ≤ c) : 1 ≤ growthRate c := by
  unfold growthRate
  linarith [log_nonneg hc]

theorem radialCost_nonneg (c : ℝ) : 0 ≤ radialCost c :=
  mul_nonneg (by unfold growthCost; positivity) (tsum_nonneg fun _ => (exp_pos _).le)

omit [ProperSpace X] in
theorem radial_integral (hc : 1 ≤ c) (D : G.rowVolume R c) (hr : 0 < r) (j : r ≤ R)
    (x : X) :
    Integrable (fun y => exp (-(growthRate c*(dist x y/r)))) G.μ ∧
    (∫ y, exp (-(growthRate c*(dist x y/r))) ∂G.μ) ≤ radialCost c * G.V x r := by
  let f := fun y => exp (-(growthRate c*(dist x y/r)))
  have g : 0 ≤ growthRate c := zero_le_one.trans (growthRate_one hc)
  have l : 0 ≤ growthCost c := by unfold growthCost; positivity
  have E : (∫⁻ y, ENNReal.ofReal (f y) ∂G.μ) ≤ ENNReal.ofReal (radialCost c * G.V x r) := by
    have q := cover_annuli x hr 0
    simp only [Nat.cast_zero,zero_mul,ball_zero,compl_empty,Nat.add_zero] at q
    unfold radialCost
    rw [ENNReal.ofReal_mul (mul_nonneg l (tsum_nonneg fun _ => (exp_pos _).le)),
      ENNReal.ofReal_mul l,ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le)
        summable_exp_neg_nat,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_right]
    rw [← setLIntegral_univ]
    refine (lintegral_mono_set q).trans ((lintegral_iUnion_le _ _).trans (tsum_le_tsum ?_))
    intro n
    let A := ball x (((n:ℝ)+1)*r) \ ball x ((n:ℝ)*r)
    have h₁ : ∀ y ∈ A, f y ≤ exp (-(growthRate c*n)) := by
      intro y hy
      unfold f
      rw [exp_le_exp,neg_le_neg_iff]
      apply mul_le_mul_of_nonneg_left _ g
      rw [le_div_iff₀ hr,dist_comm]
      exact not_lt.mp (mt mem_ball.mpr hy.2)
    have h₂ := rev_vol1 G.μ geo_step hc D x hr j
      (show 0 ≤ ((n:ℝ)+1)*r by positivity)
    rw [mul_div_cancel_right₀ _ hr.ne'] at h₂
    have h₃ : (∫⁻ y in A, ENNReal.ofReal (f y) ∂G.μ) ≤
        ∫⁻ _ in A, ENNReal.ofReal (exp (-(growthRate c*n))) ∂G.μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet A from
        measurableSet_ball.diff measurableSet_ball)] with y hy
      exact ENNReal.ofReal_le_ofReal (h₁ y hy)
    rw [setLIntegral_const] at h₃
    refine h₃.trans ((mul_le_mul_of_nonneg_left
      ((measure_mono sdiff_subset).trans h₂) zero_le).trans_eq ?_)
    dsimp only
    unfold HeatKernelSpace.V
    rw [ENNReal.ofReal_toReal (G.measure_ball_lt_top _ _).ne,← mul_assoc,
      ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul l]
    congr 2
    unfold growthRate growthCost
    rw [mul_left_comm,← exp_add,mul_assoc (c^2),← exp_add]
    ring_nf
  have I : Integrable f G.μ := by
    refine ⟨Continuous.aestronglyMeasurable (by unfold f; fun_prop),?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (exp_pos _).le)]
    exact E.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal I (Eventually.of_forall fun _ => (exp_pos _).le)] at E
  exact ⟨I,(ENNReal.ofReal_le_ofReal_iff (mul_nonneg (radialCost_nonneg c) (G.V_pos x hr).le)).mp E⟩

end ShortTimeKernel
end
end LiYau
