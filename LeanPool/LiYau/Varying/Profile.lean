/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Difference

/-! # Uniform derivative bounds for the regularizing profile -/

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

open Subelliptic.Localizer (profile profile_uniform profile_deriv)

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

variable [FiniteDimensional ℝ E] {φ : E → ℝ}
local notation "b₀" => Module.finBasis ℝ E

theorem Jet.profile_test (c : ContDiff ℝ ∞ φ) : Jet K n (profile φ) := by
  induction n generalizing φ with
  | zero => exact profile_uniform c
  | succ n ih =>
    refine ⟨profile_uniform c,fun V => ?_⟩
    have d i := ih (φ := fun x => fderiv ℝ φ x (b₀ i))
      ((c.fderiv_right (by simp)).clm_apply contDiff_const)
    constructor
    · unfold diag
      have l (i) := Jet.delta_test (K := K) (n := n)
        (V.property.post ((b₀).coord i).toContinuousLinearMap.contDiff)
      have e : derivK (shift V) (profile φ) = fun r z =>
          ∑ i, Localizer.delta (fun x => (b₀).coord i ((V.val r).val x)) r z *
            profile (fun x => fderiv ℝ φ x (b₀ i)) r z := by
        funext r z
        change Localizer.derivK (Localizer.shift (V.val r)) (profile φ) r z = _
        simp [Localizer.shift,Localizer.delta,profile_deriv c]
      rw [e]
      exact Jet.sum fun i => (l i).mul (d i)
    have e : scaled V (profile φ) = fun r z =>
        ∑ i, (r⁻¹ * r * (b₀).coord i ((V.val r).val z.1)) *
          profile (fun x => fderiv ℝ φ x (b₀ i)) r z := by
      funext r z
      change r⁻¹ * Localizer.derivK (Localizer.left (V.val r)) (profile φ) r z = _
      simp [profile_deriv c,Localizer.left,Finset.mul_sum,mul_assoc]
    rw [e]
    have t : Jet K n (fun r _ => r⁻¹*r) := Jet.scalar (fun r p =>
      by simp [inv_mul_cancel₀ (by linarith : r ≠ 0)])
    exact Jet.sum fun i => (t.mul (Jet.smooth
      ((V.property.post ((b₀).coord i).toContinuousLinearMap.contDiff).pre contDiff_fst))).mul (d i)
end
end LiYau.Varying
