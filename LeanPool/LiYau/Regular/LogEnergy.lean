/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Regular.Log
public import LeanPool.LiYau.Form.IntrinsicHeat

/-! # Logarithmic Caccioppoli estimate for supersolutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
namespace Regularity
variable {f g v w χ : X → ℝ} {U : Set X} {α β : ℝ}


omit [MetricSpace X] [MeasurableSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [BorelSpace X] in
theorem young {a b u v : ℝ} (p : 0 ≤ a) (i : 0 ≤ u) (j : 0 ≤ v)
    (l : |b| ≤ √u * √v) : 4*a*b ≤ a^2*u + 4*v := by
  have H := sq_nonneg (a*√u - 2*√v)
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt i,sq_sqrt j] at H
  nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self b).trans l) p]

variable (m : h.Intrinsic d) [CompleteSpace X] {ε : ℝ}

include m in
theorem log_energy (hr : 0 < r) (p : 0 < ε) (q : 0 ≤ M) (u : M * r ^ 2 ≤ ε)
    (H : Super h d (ball o (2 * r)) f M) :
    ∃ a : F, (∀ᵐ x ∂μ, x ∈ ball o r → D.j a x = log (f x + ε)) ∧
      (∫ x in ball o r, h.formGamma d a x ∂μ) ≤
        (24/r^2) * μ.real (ball o (2*r)) := by
  let : ProperSpace X := h.intrinsic_proper d m
  let v := fun x => (f x + ε)⁻¹
  let w := fun x => log (f x + ε)
  obtain ⟨i,B,j,⟨N,A⟩,L⟩ := reciprocal_rule h d H.1 H.2.2.2.1 p H.2.2.1
  obtain ⟨g,a,e,_,k⟩ := h.bounded_extension j A ((abs_nonneg _).trans (A o))
    (isCompact_closedBall o r) (subset_univ _)
  have E : ∀ᵐ x ∂μ, x ∈ ball o r → D.j a x = w x := by
    filter_upwards [e] with x hx hy
    exact hx.trans (k (ball_subset_closedBall hy))
  refine ⟨a,E,?_⟩
  obtain ⟨χ,l,b,y,z,G,t⟩ := cutoff h d m o (by linarith : r < 2*r)
  rw [show 2*r-r = r by ring] at G
  have n (x : X) : 0 < v x := inv_pos.mpr (add_pos_of_nonneg_of_pos (H.2.2.1 x) p)
  obtain ⟨I,Q,J⟩ := test h d H l b z t i B (fun x => (n x).le)
  have W := (integrableOn_const (C:=24/r^2)
    (h.intrinsic_ball_finite d m o (2*r)).ne).integrable_indicator measurableSet_ball
  rw [← integral_indicator measurableSet_ball]
  refine (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) Q)).trans ?_
  rw [← integral_const_mul, ← integral_add
    ((h.formGamma_integrable d a).indicator measurableSet_ball) (I.const_mul 8)]
  refine (integral_mono_ae (((h.formGamma_integrable d a).indicator measurableSet_ball).add
    (I.const_mul 8)) W ?_).trans_eq ?_
  · filter_upwards [J,G,L,h.localBilin_cs d f χ,E,h.localGamma_values d
      (.of_global (a:=a) EventuallyEq.rfl) j,h.localGamma_global d (u:=a) EventuallyEq.rfl]
      with x hx hg hv hc he hw ha
    rw [Pi.add_apply,hx,hv.1]
    by_cases h₂ : x ∈ ball o (2*r)
    · rw [indicator_of_mem h₂]
      have h₀ : (ball o r).indicator (h.formGamma d a) x ≤
          4*(χ x*v x)^2*h.localGamma d f x := by
        by_cases h₁ : x ∈ ball o r
        · rw [indicator_of_mem h₁,y x h₁,one_mul,← ha,hw (he h₁)]
          exact hv.2
        rw [indicator_of_notMem h₁]
        exact mul_nonneg (by positivity) (h.localGamma_nonneg d f x)
      have h₁ := young (mul_nonneg (b x).1 (n x).le) (h.localGamma_nonneg d f x)
        (h.localGamma_nonneg d χ x) hc
      have h₃ : M*(χ x*(χ x*v x)) ≤ 1/r^2 := by
        refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left
          (mul_nonneg (b x).1 (n x).le) (b x).2).trans
          (mul_le_of_le_one_left (n x).le (b x).2)) q).trans ?_
        unfold v
        have h₄ := H.2.2.1 x
        field_simp
        linarith
      rw [inv_pow,← one_div] at hg
      have h₅ : 24/r^2 = 24*(1/r^2) := by ring
      rw [h₅]
      change _ + 8*(χ x ^ 2 * (-(v x)^2 * _) + 2*χ x*v x*_ + M*(χ x*(χ x*v x))) ≤ _
      linarith only [h₀,h₁,h₃,hg]
    have h₁ : x ∉ ball o r := mt (@ball_subset_ball _ _ o r (2*r) (by linarith) x) h₂
    simp [z x h₂,h₁,h₂]
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_comm]

end Regularity
end
end LiYau.FormData.IsDirichlet
