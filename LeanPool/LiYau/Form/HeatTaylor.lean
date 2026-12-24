/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.Taylor
public import LeanPool.LiYau.Form.JetBound

/-! # Propagation of a zero heat pairing by Taylor's theorem -/

@[expose] public section

open Set Filter Topology MeasureTheory Real
open scoped ContDiff
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  {t s r : ℝ} {u v : Lp ℝ 2 μ}

theorem heat_pair_remainder (hs : 0 < s) (ht : s < t)
    (e : (fun r => inner ℝ (h.heat r u) v) =ᶠ[𝓝 s] fun _ => 0) (n : ℕ) :
    |inner ℝ (h.heat t u) v| ≤ (2*exp 1/s*(t-s))^(n+1) * (‖u‖*‖v‖) := by
  let f := fun r => inner ℝ (h.heat r u) v
  have i : ContDiffOn ℝ ∞ f (Ioi 0) := (h.heat_smooth u).inner ℝ contDiffOn_const
  have j : uIcc s t ⊆ Ioi 0 := by rw [uIcc_of_le ht.le]; exact fun _ hx => hs.trans_le hx.1
  have k : UniqueDiffOn ℝ (uIcc s t) := by rw [uIcc_of_le ht.le]; exact uniqueDiffOn_Icc ht
  have d (m : ℕ) (x : ℝ) (hx : x ∈ uIcc s t) :
      iteratedDerivWithin m f (uIcc s t) x = iteratedDeriv m f x :=
    iteratedDerivWithin_eq_iteratedDeriv k
      ((i.contDiffAt (Ioi_mem_nhds (j hx))).of_le (by simp)) hx
  have a := i.mono j
  have differentiable := a.differentiableOn_iteratedDerivWithin (m := n)
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) k
  obtain ⟨x, hx, H⟩ := taylor_mean_remainder_lagrange (n := n) ht.ne (a.of_le (by simp))
    (differentiable.mono uIoo_subset_uIcc_self)
  have z : taylorWithinEval f n (uIcc s t) s t = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro l _
    rw [d l s left_mem_uIcc]
    unfold f
    rw [e.iteratedDeriv_eq,iteratedDeriv_const]
    simp
  rw [z,sub_zero,d _ _ (uIoo_subset_uIcc_self hx)] at H
  rw [uIoo_of_lt ht] at hx
  unfold f at H
  rw [H,h.jet_pair_eq _ (hs.trans hx.1),abs_div,abs_mul,abs_pow,abs_of_pos (sub_pos.mpr ht),
    abs_of_pos (by positivity : 0 < ((n+1).factorial:ℝ))]
  have b := (abs_real_inner_le_norm (h.jet (n+1) x u) v).trans
    (mul_le_mul_of_nonneg_right (h.jet_factorial _ hs hx.1.le u) (norm_nonneg _))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b (by positivity :
    0 ≤ (t-s)^(n+1))) (by positivity : 0 ≤ ((n+1).factorial:ℝ))).trans_eq ?_
  rw [mul_pow]
  field_simp

theorem heat_pair_zero (hs : 0 < s) (ht : s < t) (k : 2 * exp 1 / s * (t - s) < 1)
    (e : (fun r => inner ℝ (h.heat r u) v) =ᶠ[𝓝 s] fun _ => 0) :
    inner ℝ (h.heat t u) v = 0 := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2*exp 1/s*(t-s) by have := sub_pos.mpr ht; positivity) k
  have b := (a.comp (tendsto_add_atTop_nat 1)).mul_const (‖u‖*‖v‖)
  rw [zero_mul] at b
  exact abs_nonpos_iff.mp (ge_of_tendsto' b (h.heat_pair_remainder hs ht e))

end
end LiYau.FormData.IsDirichlet
