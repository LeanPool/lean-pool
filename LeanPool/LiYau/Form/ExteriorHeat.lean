/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Exterior

/-! # Gaussian decay of exterior energy on positive time windows -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]

open Real Metric
variable {R S T ε : ℝ} {a : F} {v : Lp ℝ 2 μ} {χ : X → ℝ} {U V : Set X}

omit [CompleteSpace X]

omit [μ.IsOpenPosMeasure] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem heat_test_bound {t : ℝ} (ht : 0 < t) (v : Lp ℝ 2 μ) (w : F) :
    D.energy (h.heatLift v t) w ≤ ‖v‖ / t * ‖D.j w‖ := by
  obtain ⟨g,⟨u,i,j⟩,_,k⟩ := h.heat_equation ht v
  rw [h.injective ((h.j_heatLift _ ht).trans i.symm),j]
  apply (le_abs_self _).trans
  apply (abs_real_inner_le_norm _ _).trans
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ ht).mpr (by rwa [mul_comm])) (norm_nonneg _)

-- Keep the kernel argument for callers of the original estimate.
include m in
@[deprecated_arg K _K (since := "2026-12-14")]
theorem exterior_heat {p : ℝ → X → X → ℝ} (_K : h.Kernel p)
    {t : ℝ} {f : X → ℝ} {R T ε : ℝ} {v : Lp ℝ 2 μ} (o : X) (p : 0 < R)
    (j : ∀ᵐ x ∂μ, x ∉ ball o R → v x = 0)
    (hs : 0 < ε) (l : ε ≤ t) (r : t ≤ T) (e : ⇑(h.heat t v) =ᵐ[μ] f) (c : Continuous f) :
    (∫ x in (ball o (2*R+1))ᶜ, h.localGamma d f x ∂μ) ≤
      (2/ε+4)*‖v‖^2 * exp (-R^2/(4*T)) := by
  have ht := hs.trans_le l
  have hT := ht.trans_le r
  let χ := fun x => 1 - LiYau.cutoff o (2*R) 1 x
  have ll : LipschitzWith 1 χ := by
    have q : LipschitzWith 1 (LiYau.cutoff o (2*R) 1) := by
      simpa using cutoff_lip (o := o) (r := 2*R) one_pos
    exact LipschitzWith.of_dist_le_mul fun x y => by
      unfold χ
      rw [Real.dist_eq,sub_sub_sub_cancel_left,dist_comm]
      simpa only [Real.dist_eq] using q.dist_le_mul y x
  have b (x) : |χ x| ≤ 1 := by
    have q := cutoff_mem (o := o) (r := 2*R) one_pos x
    unfold χ
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have i (x) (hx : x ∈ ball o (2*R)) : χ x = 0 := by simp [χ,cutoff_one hx]
  have z (x) (hx : x ∈ (ball o (2*R+1))ᶜ) : χ x = 1 := by
    have a : LiYau.cutoff o (2*R) 1 x = 0 := by
      by_contra hn
      exact hx (support_cutoff (by positivity : 0 < 2*R) one_pos hn)
    simp [χ,a]
  have u : ⇑(D.j (h.heatLift v t)) =ᵐ[μ] f := by rw [h.j_heatLift _ ht]; exact e
  obtain ⟨w,hw,q⟩ := h.exterior_cut d m ll b isOpen_ball i z measurableSet_ball.compl u c
  let A := (ball o (2*R))ᶜ
  let E := exp (-R^2/(4*T))
  have ne : 0 ≤ E := (exp_pos _).le
  have el : E ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have d1 : (∫ x in A, (f x)^2 ∂μ) ≤ (E * ‖v‖)^2 := by
    have q0 : (fun x => (h.heat t v x)^2) =ᵐ[μ.restrict A] fun x => (f x)^2 :=
      ae_restrict_of_ae (e.mono fun x hx => congrArg (fun r : ℝ => r^2) hx)
    rw [← integral_congr_ae q0]
    apply (h.davies_L2 d m j measurableSet_ball.compl p.le (by
      intro x hx y hy
      have g : 2*R ≤ dist x o := not_lt.mp hx
      rw [mem_ball] at hy
      linarith [dist_triangle x y o]) ht).trans
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold E
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    push_cast
    rw [show 2 * (-R^2 / (4*T)) = -R^2 / (2*T) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left r (sq_nonneg R)]
  have w1 : ‖D.j w‖ ≤ E * ‖v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← (sq_L2 _ hw).2]
    have mA : MeasurableSet A := measurableSet_ball.compl
    rw [← integral_indicator mA] at d1
    apply le_trans _ d1
    apply integral_mono (sq_L2 _ hw).1 ((sq_L2 _ e).1.indicator mA)
    intro x
    dsimp only
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx,mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (sq_nonneg _)
        (by simpa using pow_le_one₀ (abs_nonneg _) (b x) (n := 2)))
    rw [indicator_of_notMem hx,i x (notMem_compl_iff.mp hx)]
    simp
  have q1 := (h.heat_test_bound ht v w).trans (mul_le_mul
    (div_le_div_of_nonneg_left (norm_nonneg _) hs l) w1 (norm_nonneg _) (by positivity))
  have q2 : (E*‖v‖)^2 ≤ E * ‖v‖^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one ne el (by decide : 2 ≠ 0)) (sq_nonneg _)
  apply q.trans
  change _ ≤ (2/ε+4)*‖v‖^2 * E
  apply (add_le_add (mul_le_mul_of_nonneg_left q1 (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (d1.trans q2) (by norm_num : (0:ℝ) ≤ 4))).trans
  exact le_of_eq (by ring)

end
end LiYau.FormData.IsDirichlet
