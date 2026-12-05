/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109CycleReduction

/-! The exact homogeneous cycle-kernel application of the positive-energy
lemma to an oriented candidate in C109 Appendix B.3. -/

@[expose] public section

open Matrix
open scoped BigOperators

namespace C109CycleEnergyJoin

open C109CycleReduction

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A genuine nonzero-scale reference with the unswapped pattern supplies
both normalization identities of (B10). -/
theorem energy_normalization {Z : Matrix (Edge P) (Edge P) ℝ}
    {h : Edge P → ℝ} (he : Equations Z h) (ha : h a ≠ 0)
    (v d : P → ℝ) (hd : ∀ i, 0 < d i) (r κ γ : ℝ) (hκ : κ ≠ 0)
    (hr : r ≠ 1) (hs : h c = h a * (r - 1))
    (hA : ∀ i, Z a (path i) = κ * v i)
    (hC : ∀ i, Z (path i) c = γ)
    (hP : ∀ i j, Z (path i) (path j) = v j + (if j = i then d i else 0)) :
    let s := r - 1
    let L := Z a c * s / κ
    let c₀ := γ * s - L
    c₀ ≠ 0 ∧ c₀ * (∑ i, (d i)⁻¹) = s ∧ c₀ * (∑ i, v i * (d i)⁻¹) = L := by
  let s := r - 1
  let L := Z a c * s / κ
  let c₀ := γ * s - L
  have hz := reduced_path_system he (fun _ _ : P ↦ False) v d r κ γ hκ hs hA hC
    (fun i j ↦ by simpa only [C109OrientationEnergy.swapEntry, ite_false, add_zero] using hP i j)
  change (∑ i, h (path i)) = h a * s ∧
    (∑ i, v i * h (path i)) = h a * L ∧ _ at hz
  rcases hz with ⟨hSum, hMoment, hRows⟩
  have hRow (i : P) : d i * h (path i) = h a * c₀ := by
    simpa only [C109OrientationEnergy.swapEntry, ite_false, zero_mul, Finset.sum_const_zero,
      add_zero]
      using hRows i
  have hx (i : P) : h (path i) = h a * c₀ * (d i)⁻¹ := by
    rw [← hRow i]
    field_simp [ne_of_gt (hd i)]
  have hS : c₀ * (∑ i, (d i)⁻¹) = s := by
    apply mul_left_cancel₀ ha
    rw [← hSum, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ (hx i).symm)
  have hL : c₀ * (∑ i, v i * (d i)⁻¹) = L := by
    apply mul_left_cancel₀ ha
    rw [← hMoment, ← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hx]
    ring
  have hc : c₀ ≠ 0 := by
    intro hc0
    rw [hc0, zero_mul] at hS
    exact hr (sub_eq_zero.mp hS.symm)
  exact ⟨hc, hS, hL⟩

/-- After a nonzero anchor pivot has fixed the homogeneous scale, every
nonzero vector in the full cycle stack forces the original path orientation. -/
theorem homogeneous_cycle_rigidity {Z : Matrix (Edge P) (Edge P) ℝ}
    {h : Edge P → ℝ} (he : Equations Z h)
    (swap : P → P → Prop) [DecidableRel swap]
    (hSym : ∀ ⦃i j⦄, swap i j → swap j i) (hIrr : ∀ i, ¬ swap i i)
    (v d : P → ℝ) (hv : Function.Injective v) (hd : ∀ i, 0 < d i)
    (r κ γ : ℝ) (hκ : κ ≠ 0) (p : Edge P)
    (hp : Z p b - Z p c ≠ 0)
    (hr : (Z p b - Z p c) * r + Z p c - Z p a = 0)
    (hA : ∀ i, Z a (path i) = κ * v i)
    (hC : ∀ i, Z (path i) c = γ)
    (hP : ∀ i j, Z (path i) (path j) = v j + (if j = i then d i else 0) +
      C109OrientationEnergy.swapEntry swap v i j)
    (hc : γ * (r - 1) - Z a c * (r - 1) / κ ≠ 0)
    (hTotal : (γ * (r - 1) - Z a c * (r - 1) / κ) * (∑ i, (d i)⁻¹) = r - 1) :
    (h b = h a * r ∧ h c = h a * (r - 1)) ∧
      (∀ i, h (path i) = h a * (γ * (r - 1) - Z a c * (r - 1) / κ) * (d i)⁻¹) ∧
      (h ≠ 0 → ∀ i j, ¬ swap i j) := by
  have hAnchor := anchor_scale he r p hp hr
  obtain ⟨hSum, _, hRows⟩ := reduced_path_system he swap v d r κ γ hκ hAnchor.2 hA hC hP
  obtain ⟨hx, hswap⟩ :=
    C109OrientationEnergy.homogeneous_path_rigidity swap hSym hIrr v d (fun i ↦ h (path i))
      hv hd (h a) _ (r - 1) hc hTotal hSum hRows
  refine ⟨hAnchor, hx, fun hnz ↦ hswap (fun ha ↦ hnz ?_)⟩
  funext e
  rcases e with i | i
  · fin_cases i
    · exact ha
    · change h b = 0
      rw [hAnchor.1, ha, zero_mul]
    · change h c = 0
      rw [hAnchor.2, ha, zero_mul]
  · change h (path i) = 0
    rw [hx, ha, zero_mul, zero_mul]

end C109CycleEnergyJoin

end
