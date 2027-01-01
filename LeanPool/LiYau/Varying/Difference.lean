/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Jet

/-! # Uniform cancellation of the dilated coefficient difference -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Distributions ContDiff
namespace LiYau.Varying
noncomputable section
open Subelliptic
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : TopologicalSpace.Compacts E}
local notation "D" => 𝓓_{K}(E, ℝ)
open Subelliptic.Localizer (Near Uniform)
local notation "B" => E × E
local notation "A" => ℝ → (E × E) → ℝ
variable {a b : ℝ → (E × E) → ℝ} {n : ℕ} {r : ℝ} {z : E × E}

variable {g : ℝ → E → ℝ}

/-- The parameterwise scaled difference of a regular function family. -/
def delta (g : ℝ → E → ℝ) (r : ℝ) := Localizer.delta (g r) r

theorem uniform_difference (c : Family g) : Uniform K (delta g) := by
  refine ⟨fun r => Localizer.delta_smooth r (c.smooth r),?_⟩
  obtain ⟨P,_,_,L,u,h,k,l,b,e⟩ := c
  obtain ⟨M,j⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (k.prod K.isCompact)
    ((b.of_le (show 1 ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn)
  refine ⟨M,by positivity,fun r p z i => ?_⟩
  have d := j.norm_sub_le (x:=(u r,z.1)) (y:=(u r,z.2)) ⟨l r,i.1⟩ ⟨l r,i.2.1⟩
  simp only [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
    ← e,Real.norm_eq_abs] at d
  rw [delta,Localizer.delta,smul_eq_mul,abs_mul,abs_of_pos (by linarith : 0 < r)]
  refine (mul_le_mul_of_nonneg_left d (by linarith : 0 ≤ r)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) i.2.2

theorem Jet.delta_test (c : Family g) : Jet K n (delta g) := by
  induction n generalizing g with
  | zero => exact uniform_difference c
  | succ n ih =>
    refine ⟨uniform_difference c,fun V => ?_⟩
    let m : ℝ → E → ℝ := fun r => Localizer.along (V.val r) (g r)
    have h : Family m := c.deriv.apply V.property
    have e : diag V (delta g) = delta m := by
      funext r z
      exact Localizer.delta_diff (c.smooth r) r z (shift V r z)
    have q : scaled V (delta g) =
        (fun r _ => r⁻¹ * r) * (fun r (z : B) => m r z.1) := by
      funext r z
      simp only [scaled,derivK,delta,Localizer.delta_diff (c.smooth r),left,Localizer.left,
        m,Localizer.along,Pi.mul_apply,map_zero,sub_zero,smul_eq_mul,mul_assoc]
    rw [e,q]
    exact ⟨ih h,(Jet.scalar (fun r p => by simp [inv_mul_cancel₀ (by linarith : r ≠ 0)])).mul
      (Jet.smooth (h.pre contDiff_fst))⟩

end
end LiYau.Varying
