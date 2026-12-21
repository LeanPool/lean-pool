/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicHeat
public import LeanPool.LiYau.Form.Rademacher

/-! # Energy cutoffs on concentric balls -/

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


variable (m : h.Intrinsic d) [CompleteSpace X]

include m in
theorem cutoff (o : X) (j : r < s) :
    ∃ χ : X → ℝ, D.LocalDomain univ χ ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ x ∈ ball o r, χ x = 1) ∧ (∀ x ∉ ball o s, χ x = 0) ∧
      (∀ᵐ x ∂μ, h.localGamma d χ x ≤ ((s-r)⁻¹)^2) ∧
      (∀ v : X → ℝ, HasCompactSupport (fun x => χ x * v x)) := by
  let : ProperSpace X := h.intrinsic_proper d m
  have p := sub_pos.mpr j
  let L : NNReal := ⟨(s-r)⁻¹,by positivity⟩
  let χ := fun x => max (min ((s-r)⁻¹*(s-dist x o)) 1) 0
  have l : LipschitzWith L χ := by
    apply LipschitzWith.max_const
    apply LipschitzWith.min_const
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr p),
      sub_sub_sub_cancel_left,← Real.dist_eq,dist_comm (dist y o)]
    exact mul_le_mul_of_nonneg_left (dist_dist_dist_le_left x y o) (by positivity)
  obtain ⟨u,v⟩ := h.intrinsic_rademacher d m isOpen_univ l.lipschitzOnWith
  rw [Measure.restrict_univ] at v
  have z (x : X) (hx : x ∉ ball o s) : χ x = 0 :=
    max_eq_right ((min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (not_lt.mp (mt mem_ball.mpr hx)))))
  refine ⟨χ,u,fun _ => ⟨le_max_right _ _,max_le (min_le_right _ _) zero_le_one⟩,?_,z,v,?_⟩
  · intro x hx
    unfold χ
    rw [min_eq_right ((le_inv_mul_iff₀ p).mpr (by linarith [mem_ball.mp hx])),
      max_eq_left zero_le_one]
  · intro w
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall o s)
    intro x hx
    exact ball_subset_closedBall (by
      by_contra hn
      exact hx (by simp [z x hn]) : x ∈ ball o s)

end Regularity
end
end LiYau.FormData.IsDirichlet
