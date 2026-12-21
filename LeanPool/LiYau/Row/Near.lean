/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Row.Far

/-! # The near part of a heat step by testing on a small ball -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R C t s M : ℝ} {x y : X} {n : ℕ}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]
    {f : X → ℝ}
variable {k : ℕ}

omit [SecondCountableTopology X] in
theorem row_near_diff {δ : ℝ} (hδ : 0 ≤ δ) (hc : 1 ≤ c) (D : G.rowVolume R c) (hC : 0 ≤ C)
  (L : G.rowLip R C)
    (hR : 0 < R) (ht : 0 < t) (j : t ≤ R ^ 2) (hm : 0 ≤ M)
    (b : ∀ y, f y ≤ M * G.rowWeight δ t y) (u : ∀ y, 0 ≤ f y) (i : Measurable f)
    (q : 4 * C * c ^ (n + 2) ≤ 2 ^ k) (x w : X) (hw : w ∈ ball x (√t / 2 ^ k)) :
    (∫ y in ball x ((n:ℝ)*√t), G.p t x y * f y ∂G.μ) -
      (∫ y in ball x ((n:ℝ)*√t), G.p t w y * f y ∂G.μ) ≤ M * G.rowWeight δ (2*t) x * (1/4) := by
  let A := ball x ((n:ℝ)*√t)
  let g := A.indicator f
  have p := sqrt_pos.mpr ht
  have cp : 0 ≤ c := by linarith
  have r := hδ.trans (G.rowWeight_lower δ (2*t) x)
  have a (y) : |g y| ≤ M * (c^(n+2) * G.rowWeight δ (2*t) x) := by
    unfold g
    by_cases m : y ∈ A
    · rw [indicator_of_mem m,abs_of_nonneg (u _)]
      have z : dist y x ≤ ((n:ℝ)+1)*√t := by
        have := mem_ball.mp m
        linarith
      exact (b y).trans (mul_le_mul_of_nonneg_left
        (G.rowWeight_move hδ hc D ht ((sqrt_le_sqrt j).trans_eq (sqrt_sq hR.le)) z) hm)
    rw [indicator_of_notMem m,abs_zero]
    positivity
  have z : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall x ((n:ℝ)*√t))
    fun _ hy => indicator_of_notMem (fun m => hy (ball_subset_closedBall m)) _
  have e (w) : (∫ y, G.p t w y * g y ∂G.μ) = ∫ y in A, G.p t w y * f y ∂G.μ := by
    rw [← integral_indicator (show MeasurableSet A from measurableSet_ball)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases m : y ∈ A <;> simp [g,m]
  have v := L t ht j g (i.indicator measurableSet_ball) _ a z x w
  rw [e,e] at v
  apply ((le_abs_self _).trans v).trans
  have l : dist x w ≤ √t/2^k := by rw [dist_comm]; exact (mem_ball.mp hw).le
  apply (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ C/√t * (M*(c^(n+2)*G.rowWeight δ
    (2*t) x)))).trans
  calc
    _ = M * G.rowWeight δ (2*t) x * (C*c^(n+2)/2^k) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr (by linarith))
      (mul_nonneg hm r)

theorem row_step {δ : ℝ} (hδ : 0 ≤ δ) (hc : 1 ≤ c) (D : G.rowVolume R c) (hC : 0 ≤ C)
  (L : G.rowLip R C)
    (hR : 0 < R) (ht : 0 < t) (j : t ≤ R ^ 2) (hm : 0 ≤ M)
    (b : ∀ y, f y ≤ M * G.rowWeight δ t y) (u : ∀ y, 0 ≤ f y) (i : Measurable f)
    (q : 4 * C * c ^ (n + 2) ≤ 2 ^ k) (hn : 2 ≤ n)
    (a : (∑' j : ℕ, ENNReal.ofReal (rowTail c C (j + n))) ≤ ENNReal.ofReal (1 / 4))
    {g : X → ℝ} (m : Integrable g G.μ) (r : ∫ y, g y ∂G.μ ≤ 1)
    (e : ∀ w, (∫ y, G.p t w y * f y ∂G.μ) = g w)
    (l : ∀ w, Integrable (fun y => G.p t w y * f y) G.μ) (x : X) :
    g x ≤ (c^(k+1)+M/2) * G.rowWeight δ (2*t) x := by
  let A := ball x ((n:ℝ)*√t)
  let B := ball x (√t/2^k)
  let P (w) := ∫ y in A, G.p t w y * f y ∂G.μ
  let H := M * G.rowWeight δ (2*t) x * (1/4)
  have z (w y : X) := mul_nonneg (G.pos t ht w y).le (u y)
  have y (w) : 0 ≤ g w := by rw [← e]; exact integral_nonneg (z _)
  have v (w) (hw : w ∈ B) : P x - H ≤ g w := by
    have d : P x - P w ≤ H := G.row_near_diff hδ hc D hC L hR ht j hm b u i q x w hw
    rw [← e]
    exact (sub_le_comm.mp d).trans (setIntegral_le_integral (l w) (ae_of_all _ (z w)))
  have o : MeasurableSet B := measurableSet_ball
  have p := G.V_pos x (show 0 < √t/2^k by positivity)
  have w : P x - H ≤ (G.V x (√t/2^k))⁻¹ := by
    rw [← one_div,le_div_iff₀ p,mul_comm]
    have d := (setIntegral_mono_on (integrableOn_const (G.measure_ball_lt_top x _).ne)
      m.integrableOn o v).trans ((setIntegral_le_integral m (ae_of_all _ y)).trans r)
    rw [setIntegral_const,smul_eq_mul] at d
    exact d
  have h₁ := w.trans (G.rowWeight_dyadic hδ hc D ht ((sqrt_le_sqrt j).trans_eq (sqrt_sq hR.le)) k x)
  have h₂ : (∫ y in Aᶜ, G.p t x y * f y ∂G.μ) ≤ H :=
    G.row_far hδ hc D hC L hR ht j hm b x hn u (l x) a
  rw [← e,← integral_add_compl (show MeasurableSet A from measurableSet_ball) (l x)]
  change P x + _ ≤ _
  unfold H at *
  linarith

end ShortTimeKernel
end
end LiYau
