/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CoreRate

/-! # Approximation of a point mass by nonnegative densities in the heat semigroup -/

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

variable {a : F} {C : ℝ}
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric


namespace Kernel
variable {v : Lp ℝ 2 μ} {r α β : ℝ} {o : X}
include K



omit [LocallyCompactSpace X] [SecondCountableTopology X] [μ.Regular] [SigmaFinite μ] in
theorem heat_test_norm (ht : 0 < t) (r0 : 0 ≤ r) (e : ⇑v =ᵐ[μ] f) (j : ∀ x, 0 ≤ f x)
    (m : ∫ x, f x ∂μ = 1) (k : Integrable f μ)
    (z : ∀ x, f x ≠ 0 → dist (K.row t x) (K.row t o) ≤ r) :
    ‖h.heat t v - K.row t o‖ ≤ r := by
  let w := h.heat t v - K.row t o
  have b : inner ℝ (h.heat t v) w = ∫ x, f x * inner ℝ w (K.row t x) ∂μ := by
    rw [h.heat_symm ht.le,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [e,K.heat_version ht w] with x hx hy
    rw [hx,hy]
    simp [RCLike.inner_apply,mul_comm]
  have i : Integrable (fun x => f x * inner ℝ w (K.row t x)) μ :=
    ((Lp.memLp v).ae_eq e).integrable_mul ((Lp.memLp _).ae_eq (K.heat_version ht w))
  let C := inner ℝ w (K.row t o) + ‖w‖ * r
  have y : inner ℝ (h.heat t v) w ≤ C := by
    rw [b]
    refine le_trans (integral_mono i (k.mul_const C) ?_) (by rw [integral_mul_const,m,one_mul])
    intro x
    by_cases q : f x = 0
    · simp [q]
    apply mul_le_mul_of_nonneg_left _ (j x)
    have l := (real_inner_le_norm w _).trans
      (mul_le_mul_of_nonneg_left (show ‖K.row t x - K.row t o‖ ≤
        r by rw [← dist_eq_norm];exact z x q)
        (norm_nonneg w))
    rw [inner_sub_right] at l
    exact sub_le_iff_le_add'.mp l
  have d : ‖w‖^2 ≤ ‖w‖ * r := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (h.heat t v - K.row t o) w ≤ _
    rw [inner_sub_left,real_inner_comm w (K.row t o)]
    exact sub_le_iff_le_add'.mpr y
  rw [sq] at d
  rcases (norm_nonneg w).eq_or_lt with l|l
  · exact l.ge.trans r0
  exact le_of_mul_le_mul_left d l

end Kernel
end
end LiYau.FormData.IsDirichlet
