/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanMadelungDerivation. -/
module
public import LeanPool.MadelungChoquardConvergence.BoostedSpatial
public import LeanPool.MadelungChoquardConvergence.BoostedTime

/-! # The full complex C19 stiffness from second-derivative caps -/

@[expose] public section

namespace C19Madelung

open Complex Set Finset LeanDirac C19SchrodingerPoisson C19Core.CoarseGraining
  Stage1Native.SharedAction
noncomputable section

private theorem ray_sample_neighbor (mesh : ℝ) (f : MacroPoint → ℂ)
    (i : CubicSite) (d : C19Neighbor) :
    macroRay f (samplePoint mesh i) d mesh = f (samplePoint mesh (infiniteC19.neighbor i d)) := by
  unfold macroRay
  congr 1
  funext j
  change mesh * (i j : ℝ) + mesh * (c19Coord j d : ℝ) = mesh * ((i j + c19Coord j d : ℤ) : ℝ)
  push_cast
  ring

private theorem ray_sample_reverse (mesh : ℝ) (f : MacroPoint → ℂ)
    (i : CubicSite) (d : C19Neighbor) :
    macroRay f (samplePoint mesh i) d (-mesh) =
      f (samplePoint mesh (infiniteC19.neighbor i (c19Reverse d))) := by
  rw [← ray_sample_neighbor mesh f i (c19Reverse d)]
  unfold macroRay
  congr 1
  funext j
  change mesh * (i j : ℝ) + (-mesh) * (c19Coord j d : ℝ) =
    mesh * (i j : ℝ) + mesh * (c19Coord j (c19Reverse d) : ℝ)
  rw [c19_reverse_coord]
  push_cast
  ring

theorem scaledStiffness_of_ray_second (mesh M : ℝ) (hm : 0 < mesh) (f : MacroPoint → ℂ)
    (hf : ContDiff ℝ 2 f) (i : CubicSite)
    (hM : ∀ d r, r ∈ Icc (-mesh) mesh →
      ‖iteratedDeriv 2 (macroRay f (samplePoint mesh i) d) r‖ ≤ M) :
    ‖scaledStencil infiniteC19 (mesh ^ 2) (fun j => f (samplePoint mesh j)) i‖ ≤ 48 * M := by
  let x := samplePoint mesh i
  let p := fun j => f (samplePoint mesh j)
  let R := fun d : C19Neighbor => macroRay f x d
  have hd (d : C19Neighbor) :
      ‖R d mesh + R d (-mesh) - 2 * R d 0‖ ≤ 2 * M * mesh ^ 2 := by
    have hs : ContDiff ℝ 2 (R d) := by unfold R macroRay; exact hf.comp (by fun_prop)
    have h₁ := time_taylor_one (R d) hs 0 mesh M hm.le
      (by simpa only [zero_sub, zero_add] using hM d) mesh (by
        rw [zero_sub, zero_add]
        exact right_mem_Icc.mpr (by linarith))
    have h₂ := time_taylor_one (R d) hs 0 mesh M hm.le
      (by simpa only [zero_sub, zero_add] using hM d) (-mesh) (by
        rw [zero_sub, zero_add]
        exact left_mem_Icc.mpr (by linarith))
    simp only [sub_zero] at h₁ h₂
    rw [show R d mesh + R d (-mesh) - 2 * R d 0 =
      (R d mesh - R d 0 - mesh • deriv (R d) 0) + (R d (-mesh) - R d 0 - (-mesh) • deriv (R d) 0) by
        rw [neg_smul]; ring]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hw (d : C19Neighbor) : c19Weight (c19Reverse d) = c19Weight d := c19_reverse_weight d
  let rev : C19Neighbor ≃ C19Neighbor :=
    ⟨c19Reverse, c19Reverse, c19_reverse_involutive, c19_reverse_involutive⟩
  have hrev := rev.sum_comp (fun d => (c19Weight d : ℂ) * (p (infiniteC19.neighbor i d) - p i))
  change (∑ d, (c19Weight (c19Reverse d) : ℂ) * (p (infiniteC19.neighbor i (c19Reverse d)) - p i))
    = _
    at hrev
  have hr : ∑ d : C19Neighbor, (c19Weight d : ℂ) * (p (infiniteC19.neighbor i (c19Reverse d)) - p
    i) =
      ∑ d : C19Neighbor, (c19Weight d : ℂ) * (p (infiniteC19.neighbor i d) - p i) := by
    simpa only [hw] using hrev
  have hst : stencil infiniteC19 p i =
      ∑ d : C19Neighbor, (c19Weight d : ℂ) * (R d mesh + R d (-mesh) - 2 * R d 0) := by
    have h0 (d : C19Neighbor) : R d 0 = p i := by simp [R, macroRay, x, p]
    have hp (d : C19Neighbor) : R d mesh = p (infiniteC19.neighbor i d) := ray_sample_neighbor
      mesh f i d
    have hn (d : C19Neighbor) : R d (-mesh) = p (infiniteC19.neighbor i (c19Reverse d)) :=
      ray_sample_reverse mesh f i d
    simp_rw [h0, hp, hn, show ∀ a b c w : ℂ, w * (a + b - 2 * c) = w * (a - c) + w * (b - c) by
      intros; ring]
    rw [sum_add_distrib, hr]
    unfold stencil spectralRulerForce
    simp_rw [Complex.real_smul, ofReal_mul, mul_assoc, ← mul_sum]
    push_cast
    ring
  have htotal : ‖stencil infiniteC19 p i‖ ≤ 48 * M * mesh ^ 2 := by
    rw [hst]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ d : C19Neighbor, c19Weight d * (2 * M * mesh ^ 2) := by
        apply sum_le_sum
        intro d _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (c19_weight_positive d)]
        exact mul_le_mul_of_nonneg_left (hd d) (c19_weight_positive d).le
      _ = _ := by rw [← sum_mul, weights_sum]; ring
  change ‖scaledStencil infiniteC19 (mesh ^ 2) p i‖ ≤ _
  rw [scaledStencil, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hm),
    div_le_iff₀ (sq_pos_of_pos hm)]
  exact htotal

end
end C19Madelung
