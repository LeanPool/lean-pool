/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Test

/-! # Direct two-point logarithmic estimate for nonnegative harmonic functions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)


open Band
variable {f χ : X → ℝ} {a b : F} {U : Set X} {ε δ : ℝ}
variable [μ.IsOpenPosMeasure] [ProperSpace X] {h d} (P : Radial h d)
open Real


omit [μ.IsOpenPosMeasure] [ProperSpace X] [MetricSpace X] [MeasurableSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
    [SigmaFinite μ] [μ.Regular] in
theorem angle_gap {v w : ℝ} (p : 0 < |log (v + ε) - log (w + ε)|) :
    let α := log (w+ε)
    let Δ := |log (v+ε)-α|
    (angle α ε Δ v - angle α ε Δ w)^2 = (π/4)^2 := by
  dsimp only [angle]
  rw [sub_self,zero_div,arctan_zero,sub_zero]
  rcases (abs_pos.mp p).lt_or_gt with t|t
  · rw [abs_of_neg t,div_neg,div_self t.ne,arctan_neg,arctan_one,neg_sq]
  rw [abs_of_pos t,div_self t.ne',arctan_one]

include P
theorem Radial.log_bound (c : Continuous f) (n : ∀ x, 0 ≤ f x) (e : ⇑(D.j a) =ᵐ[μ] f)
    (l : ∀ v, D.Test U v → D.energy a v = 0)
    (q : Continuous χ) (k : HasCompactSupport χ) (t : tsupport χ ⊆ U)
    (j : ⇑(D.j b) =ᵐ[μ] χ) (z : ∀ u ∈ ball x r, χ u = 1)
    (p : 0 < ε) (m : dist x y < r) :
    |log (f x + ε) - log (f y + ε)| * (π/4)^2 ≤ dist x y * (4 * D.energy b b) := by
  let α := log (f y + ε)
  let Δ := |log (f x + ε) - α|
  rcases (abs_nonneg (log (f x + ε) - α)).eq_or_lt with o|o
  · have := h.nonneg b
    change Δ * _ ≤ _
    rw [show Δ = 0 from o.symm,zero_mul]
    positivity
  obtain ⟨B,i,u,v⟩ := test_energy h d c n e l q k t j α p o
  have g : ∀ᵐ w ∂μ, 0 ≤ B w := by
    filter_upwards [v] with w hw
    exact (mul_nonneg (mul_nonneg o.le (sq_nonneg _)) (h.localGamma_nonneg _ _ _)).trans hw
  let F := angle α ε Δ ∘ f
  have j₁ (x) : f x ∈ Ioi (-ε) := (neg_lt_zero.mpr p).trans_le (n x)
  have a₁ : Continuous F := continuous_iff_continuousAt.mpr fun w =>
    (angle_deriv α ε Δ (j₁ w)).continuousAt.comp c.continuousAt
  have b₁ := (h.localGamma_chain d isOpen_Ioi j₁ (fun _ => angle_deriv α ε Δ)
    (angleD_cont α ε Δ o) c (.of_global e)).1
  have a₂ := P.local_bound a₁ b₁ ⟨2,fun w => angle_le _ _ _ _⟩ m
  have b₂ : Δ * (∫ w in ball x r, h.localGamma d F w ∂μ) ≤ 4 * D.energy b b := by
    rw [← u,← integral_const_mul]
    refine le_trans (integral_mono_of_nonneg
      (ae_of_all _ fun w => mul_nonneg o.le (h.localGamma_nonneg _ _ _)) i.integrableOn ?_)
      (setIntegral_le_integral i g)
    filter_upwards [ae_restrict_of_ae v,ae_restrict_mem measurableSet_ball] with w hw h₁
    rw [z w h₁,one_pow,mul_one] at hw
    exact hw
  change Δ * _ ≤ _
  rw [← angle_gap o]
  exact (mul_le_mul_of_nonneg_left a₂ o.le).trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left b₂ dist_nonneg)

end Tree
end
end LiYau
