/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativePhysicalMaskLinear
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14CrossCubeGramBudget

/-! # Eq14 Native Cross Cube Trial -/

public section
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace

namespace C181Broader

/-- Simultaneous Gram and aperture-loss bounds on the *same* sum of
actual full-plane native waves. Only the masks retained on their own
disjoint physical cubes are treated as orthogonal. -/
theorem eq14_native_cross_cube_trial {d : ℕ} {I : Type*}
    (A : Set (PhysicalSpace d)) (hA : MeasurableSet A)
    (J : Finset I) (D : I → Set (PhysicalSpace d)) (hD : ∀ i, MeasurableSet (D i))
    (u : I → PhysicalL2 d) (s : I → ℝ)
    (hdA : ∀ i ∈ J, D i ⊆ A)
    (hdD : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (D i) (D j))
    (hs : ∀ i ∈ J, 0 ≤ s i) {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hcore : ∀ i ∈ J, α ^ 2 * s i ≤ ‖eq14PhysicalCut (D i) (hD i) (u i)‖ ^ 2)
    (htail : ∀ i ∈ J, ‖eq14PhysicalCut (D i)ᶜ (hD i).compl (u i)‖ ^ 2 ≤ ε * s i) :
    (α - Real.sqrt ((J.card : ℝ) * ε)) * Real.sqrt (∑ i ∈ J, s i) ≤ ‖∑ i ∈ J, u i‖ ∧
      ‖eq14PhysicalCut Aᶜ hA.compl (∑ i ∈ J, u i)‖^2 ≤
        ((J.card : ℝ) * ε) * ∑ i ∈ J, s i := by
  let r i := eq14PhysicalCut (D i) (hD i) (u i)
  let e i := eq14PhysicalCut (D i)ᶜ (hD i).compl (u i)
  have hSplit (i : I) : r i + e i = u i := eq14PhysicalCut_add_compl _ _ _
  have hS : 0 ≤ ∑ i ∈ J, s i := Finset.sum_nonneg hs
  have hCore : α^2 * (∑ i ∈ J, s i) ≤ ∑ i ∈ J, ‖r i‖^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hcore
  have hTail : (∑ i ∈ J, ‖e i‖^2) ≤ ε * (∑ i ∈ J, s i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum htail
  have hO : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → inner ℂ (r i) (r j) = 0 := fun i hi j hj hne =>
    eq14PhysicalCut_orthogonal_of_disjoint (hD i) (hD j) (hdD i hi j hj hne) (u i) (u j)
  constructor
  · simpa only [hSplit] using eq14_cross_cube_gram_lower J r e hS hα hε hO hCore hTail
  · have hMask (i : I) (hi : i ∈ J) :
        eq14PhysicalCut Aᶜ hA.compl (u i) = eq14PhysicalCut Aᶜ hA.compl (e i) := by
      conv_lhs => rw [← hSplit i]
      rw [eq14PhysicalCut_add]
      have hh : Disjoint Aᶜ (D i) := Set.disjoint_left.mpr (fun _ hx hy => hx (hdA i hi hy))
      have hz : eq14PhysicalCut Aᶜ hA.compl (r i) = 0 :=
        eq14PhysicalCut_cut_disjoint_zero hA.compl (hD i) hh (u i)
      rw [hz, zero_add]
    have hMaskTotal : eq14PhysicalCut Aᶜ hA.compl (∑ i ∈ J, u i) =
        eq14PhysicalCut Aᶜ hA.compl (∑ i ∈ J, e i) := by
      rw [eq14PhysicalCut_sum, eq14PhysicalCut_sum]
      exact Finset.sum_congr rfl hMask
    rw [hMaskTotal, mul_assoc]
    exact (eq14PhysicalCut_sq_contract Aᶜ hA.compl (∑ i ∈ J, e i)).trans
      ((eq14_finite_coherent_leakage_budget J e).trans
        (mul_le_mul_of_nonneg_left hTail (Nat.cast_nonneg J.card)))

end C181Broader
