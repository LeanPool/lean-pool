/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PositiveTrace

/-! # A later kernel dominates a first time derivative uniformly in both points -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
include K m

open Real

theorem derivative_dom (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hs : 0 < s) (st : s < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y, |iteratedDeriv 1 (fun u => p u x y) s| ≤ B * p t x y := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let G := K.entropyOfLY h d m hδ L
  have E : G.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  obtain ⟨i,j,k⟩ := thetaA_spec hA
  let κ := (1/s - 1/t)/(8*δ)
  have hk : 0 < κ := div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hs st)) (by positivity)
  let C := (|EntropyKernel.K0 A Λ δ (thetaA A) s| + (5*A+Λ*s)/δ)/s
  let D₀ := δ/s^2
  let B := exp (5*A/δ * (log t-log s) + Λ*(t-s)/δ)
  have hc : 0 < C := by unfold C; positivity
  have hd : 0 < D₀ := by unfold D₀; positivity
  have hb : 0 < B := exp_pos _
  refine ⟨B * (C + D₀/κ),by positivity,?_⟩
  intro x y
  let r := dist x y ^ 2
  have hr : 0 ≤ r := sq_nonneg _
  have P := G.time_gauss hA hΛ hδ E hs st.le x y
  have Q : |iteratedDeriv 1 (fun u => p u x y) s| ≤ G.p s x y * (C + D₀*r) :=
    G.deriv_dom hA hΛ hδ i j k E hs le_rfl le_rfl x y
  have Z : exp (-(κ*r)) * (C + D₀*r) ≤ C + D₀/κ := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_add]
    apply add_le_add
    · exact le_mul_of_one_le_left hc.le (one_le_exp (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ hk]
    have J := mul_le_mul_of_nonneg_right (show κ*r ≤ exp (κ*r) by
      linarith [Real.add_one_le_exp (κ*r)]) hd.le
    linarith
  have V : G.p s x y ≤ G.p t x y * (B * exp (-(κ*r))) := by
    unfold B κ r
    rw [← exp_add]
    convert P using 3
    ring
  apply Q.trans
  apply (mul_le_mul_of_nonneg_right V (by positivity : 0 ≤ C + D₀*r)).trans
  have eq : G.p t = p t := K.intrinsicHeat_pos_eq h d m (hs.trans st)
  rw [eq,mul_assoc,mul_assoc, mul_comm (B * _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Z hb.le)
    (K.pos _ (hs.trans st) x y).le
end Kernel
end
end LiYau.FormData.IsDirichlet
