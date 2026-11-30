/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralQubitAffineSupport
public import LeanPool.C149.C149GeneralQubitLateSupport

/-!
Affine supergradients for the scalar profile on its left interval.
-/

@[expose] public section


noncomputable section
namespace C149.GeneralQubitScalar.Params
variable (P : C149.GeneralQubitScalar.Params)

lemma H_le_left_endpoint (xi : ℝ) (hxi : xi ≤ P.Cap 1) : P.H xi ≤ P.H (P.Cap 1) := by
  have hh : P.H (P.Cap 1)=P.a*P.Cap 1 := by
    rw [P.H_product (P.Cap 1) ⟨le_rfl,P.Cap_one_le_beta⟩]
  rw [hh]
  apply P.H_le
  · exact mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) hxi) P.a_pos.le
  · intro z hz
    have h1 := P.G_le_Y z xi hz
    have h2 := P.Y_mono hz.1 P.d_le_one hz.2
    rw [P.Y_one] at h2
    exact le_trans h1 h2

/-- Every point through xi_s admits an actual affine supergradient on the
whole left interval, including both endpoints and all branch joins. -/
lemma exists_left_affine_support (hc : 0 < P.c) (xi : ℝ)
    (hxi : xi ∈ Set.Icc 0 (P.Cap 1)) :
    ∃ lam intercept, intercept+lam*xi=P.H xi ∧
      ∀ y ∈ Set.Icc 0 (P.Cap 1), P.H y ≤ intercept+lam*y := by
  by_cases h1 : xi ≤ P.Cap P.zs
  · obtain ⟨lam,intercept,hs,he⟩ := P.exists_early_support xi ⟨hxi.1,h1⟩
    exact ⟨lam,intercept,he,fun y hy =>  P.H_support_bound lam intercept y hs hy.1⟩
  · by_cases h2 : xi < P.Cap 1
    · refine ⟨deriv P.H xi,P.H xi-deriv P.H xi*xi,by ring,?_⟩
      intro y hy
      have h := P.H_tangent_restricted hc xi y ⟨lt_of_not_ge h1,h2⟩ hy.2
      nlinarith
    · have he : xi=P.Cap 1 := le_antisymm hxi.2 (le_of_not_gt h2)
      refine ⟨0,P.H (P.Cap 1),?_,?_⟩
      · simp [he]
      · intro y hy
        simpa only [zero_mul,add_zero] using P.H_le_left_endpoint y hy.2

/-- The printed general qubit curve is concave through xi_s from the left. -/
theorem concaveOn_H_left (hc : 0 < P.c) : ConcaveOn ℝ (Set.Icc 0 (P.Cap 1)) P.H := by
  exact concaveOn_of_affine_support _ _ (convex_Icc _ _) (P.exists_left_affine_support hc)

end C149.GeneralQubitScalar.Params
