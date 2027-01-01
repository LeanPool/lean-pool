/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.DaviesFlow

/-! # The Davies–Gaffney estimate on the complete intrinsic form -/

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
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric

variable {φ : X → ℝ} {M l R : ℝ} {v : Lp ℝ 2 μ} {A E : Set X}
omit [CompleteSpace X]
include m

theorem davies_initial (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ M) (p : 0 ≤ l)
    (j : ∀ᵐ x ∂μ, v x ≠ 0 → φ x = 0) (ht : 0 < t) :
    exp (-(2*l^2)*t) * (∫ x, daviesWeight l φ x * (h.heat t v x)^2 ∂μ) ≤ ‖v‖^2 := by
  obtain ⟨T,e⟩ := h.davies_multiplier d m a b p
  let C := exp (2*l*M)
  have hc : 0 ≤ C := (exp_pos _).le
  have q := ((((h.heat_continuous v).tendsto 0).sub_const v).norm.pow 2).const_mul C
  have r := q.const_add (‖v‖^2)
  rw [h.heat_zero,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at r
  rw [← (h.heatWeight_integral v e ht).2]
  apply ge_of_tendsto (r.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs hst
  change 0 < s at hs
  apply (h.heatWeight_antitone d m v e a hs ht (le_of_lt hst)).trans
  obtain ⟨i,z⟩ := h.heatWeight_integral v e hs
  dsimp only
  rw [z]
  have u : 0 ≤ ∫ x, daviesWeight l φ x * (h.heat s v x)^2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (exp_pos _).le (sq_nonneg _)
  apply (mul_le_of_le_one_left u (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) hs.le))).trans
  apply le_trans _ (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (h.heat_contract s v) 2) _)
  obtain ⟨I,B⟩ := sq_L2 (h.heat s v) EventuallyEq.rfl
  obtain ⟨J,G⟩ := sq_L2 (h.heat s v - v) (Lp.coeFn_sub _ _)
  rw [← B,← G,← integral_const_mul,← integral_add I (J.const_mul C)]
  apply integral_mono_ae i (I.add (J.const_mul C))
  filter_upwards [j] with x hx
  change daviesWeight l φ x * (h.heat s v x)^2 ≤ (h.heat s v x)^2 + C*(h.heat s v x - v x)^2
  by_cases y : v x = 0
  · rw [y,sub_zero]
    have w : daviesWeight l φ x ≤ C :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left (b x) (by positivity))
    exact (mul_le_mul_of_nonneg_right w (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [daviesWeight,hx y,mul_zero,exp_zero,one_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem davies_L2 (j : ∀ᵐ x ∂μ, x ∉ E → v x = 0) (i : MeasurableSet A)
    (r : 0 ≤ R) (sep : ∀ x ∈ A, ∀ z ∈ E, R ≤ dist x z) (ht : 0 < t) :
    (∫ x in A, (h.heat t v x)^2 ∂μ) ≤ exp (-R^2 / (2*t)) * ‖v‖^2 := by
  rcases E.eq_empty_or_nonempty with rfl|e
  · have z : v = 0 := by
      apply Lp.ext
      filter_upwards [j,Lp.coeFn_zero ℝ 2 μ] with x hx he
      exact (hx (notMem_empty _)).trans he.symm
    have k : h.heat t 0 = 0 := (h.heatMap t).map_zero
    rw [z,k]
    rw [integral_eq_zero_of_ae]
    · positivity
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 μ)] with x hx
    rw [hx]; simp
  let L := R/(2*t)
  let ψ := fun x => min R (infDist x E)
  have l : 0 ≤ L := by unfold L; positivity
  have a : LipschitzWith 1 ψ := by
    simpa [ψ] using (LipschitzWith.const R).min (lipschitz_infDist_pt E)
  have b (x) : ψ x ≤ R := min_le_left _ _
  have g : ∀ᵐ x ∂μ, v x ≠ 0 → ψ x = 0 := by
    filter_upwards [j] with x hx hy
    unfold ψ
    rw [infDist_zero_of_mem (by by_contra q; exact hy (hx q) : x ∈ E),
      min_eq_right r]
  obtain ⟨T,k⟩ := h.davies_multiplier d m a b l
  have I := (h.heatWeight_integral v k ht).1
  have y : exp (2*L*R) * (∫ x in A, (h.heat t v x)^2 ∂μ) ≤
      ∫ x, daviesWeight L ψ x * (h.heat t v x)^2 ∂μ := by
    rw [← integral_const_mul]
    refine le_trans (integral_mono_ae (((sq_L2 (h.heat t v)
      EventuallyEq.rfl).1.integrableOn).const_mul _) I.integrableOn ?_)
      (setIntegral_le_integral I (Eventually.of_forall fun _ =>
        mul_nonneg (exp_pos _).le (sq_nonneg _)))
    filter_upwards [ae_restrict_mem i] with x hx
    have z : ψ x = R := min_eq_left ((le_infDist e).mpr (sep x hx))
    exact le_of_eq (by rw [daviesWeight,z])
  have H := (mul_le_mul_of_nonneg_left y (exp_pos (-(2*L^2)*t)).le).trans
    (h.davies_initial d m a b l g ht)
  rw [← mul_assoc,← exp_add,show -(2*L^2)*t + 2*L*R = -(-R^2/(2*t)) by
    unfold L; field_simp; ring,exp_neg] at H
  exact (inv_mul_le_iff₀ (exp_pos _)).mp H

end
end LiYau.FormData.IsDirichlet
