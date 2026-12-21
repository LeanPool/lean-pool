/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Subelliptic.Difference

/-! # A general smooth profile evaluated at the rescaled difference -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Subelliptic
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}
namespace Localizer

theorem Jet.sum {ι : Type*} [Fintype ι] {g : ι → ℝ → (E × E) → ℝ} (h : ∀ i, Jet K n (g i)) :
    Jet K n (fun r z => ∑ i, g i r z) := by
  classical
  suffices ∀ S : Finset ι, Jet K n (fun r z => ∑ i ∈ S, g i r z) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Jet.scalar (by simp)
  | @insert i S j k =>
    simp_rw [Finset.sum_insert j]
    exact (h i).add k

/-- The profile evaluated at the scaled difference of the spatial coordinates. -/
def profile (φ : E → ℝ) (r : ℝ) (z : B) := φ (delta id r z)

variable [FiniteDimensional ℝ E] {φ : E → ℝ}
local notation "b₀" => Module.finBasis ℝ E

omit [FiniteDimensional ℝ E] in
theorem profile_uniform (c : ContDiff ℝ ∞ φ) [ProperSpace E] : Uniform K (profile φ) := by
  obtain ⟨C,h⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    c.continuous.continuousOn
  refine ⟨fun r => c.comp (delta_smooth r contDiff_id),|C|,abs_nonneg _,fun r p z i => ?_⟩
  apply le_trans _ (le_abs_self C)
  apply h
  rw [mem_closedBall,dist_zero_right,delta,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0
    < r)]
  exact i.2.2

theorem profile_deriv (c : ContDiff ℝ ∞ φ) (V : (B) → (B)) (r : ℝ) (z : B) :
    derivK V (profile φ) r z = ∑ i, (b₀).coord i (r • ((V z).1 - (V z).2)) *
      profile (fun x => fderiv ℝ φ x (b₀ i)) r z := by
  have t := (delta_smooth r (contDiff_id (E := E))).differentiable (by simp)
  change fderiv ℝ (φ ∘ delta id r) z (V z) = _
  rw [fderiv_comp _ (c.differentiable (by simp) _) (t z),ContinuousLinearMap.comp_apply,
    delta_diff contDiff_id]
  simp only [fderiv_id,ContinuousLinearMap.id_apply]
  conv_lhs => arg 2; rw [← (b₀).sum_repr (r • ((V z).1 - (V z).2))]
  simp [map_sum,profile,smul_eq_mul]

theorem Jet.profile_test (c : ContDiff ℝ ∞ φ) : Jet K n (profile φ) := by
  induction n generalizing φ with
  | zero => exact profile_uniform c
  | succ n ih =>
    refine ⟨profile_uniform c,fun V => ?_⟩
    have d i := ih (φ := fun x => fderiv ℝ φ x (b₀ i))
      ((c.fderiv_right (by simp)).clm_apply contDiff_const)
    constructor
    · unfold diag
      have l (i) := Jet.delta (K := K) (n := n)
        (((b₀).coord i).toContinuousLinearMap.contDiff.comp V.property)
      have e : derivK (shift V) (profile φ) = fun r z =>
          ∑ i, Localizer.delta (fun x => (b₀).coord i (V.val x)) r z *
            profile (fun x => fderiv ℝ φ x (b₀ i)) r z := by
        funext r z
        simp [profile_deriv c,shift,Localizer.delta]
      rw [e]
      exact Jet.sum fun i => (l i).mul (d i)
    have e : scaled V (profile φ) = fun r z =>
        ∑ i, (r⁻¹ * r * (b₀).coord i (V.val z.1)) *
          profile (fun x => fderiv ℝ φ x (b₀ i)) r z := by
      funext r z
      simp [scaled,profile_deriv c,left,Finset.mul_sum,mul_assoc]
    rw [e]
    have t : Jet K n (fun r _ => r⁻¹*r) := Jet.scalar (fun r p =>
      by simp [inv_mul_cancel₀ (by linarith : r ≠ 0)])
    exact Jet.sum fun i =>
      (t.mul (Jet.smooth (((b₀).coord i).toContinuousLinearMap.contDiff.comp
        (V.property.comp contDiff_fst)))).mul (d i)

end Localizer
end
end LiYau.Subelliptic
