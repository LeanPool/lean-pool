/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109CycleEnergyJoin

/-! A single polynomial guard for the full-column-rank assertion in
C109 Appendix B.3. The Gram determinant replaces selecting a full minor. -/

@[expose] public section

open Matrix

namespace C109CycleGram

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A rectangular real matrix and its column Gram matrix have the same kernel. -/
theorem gram_kernel (M : Matrix I J ℝ) (x : J → ℝ) :
    (Mᵀ * M) *ᵥ x = 0 ↔ M *ᵥ x = 0 := by
  constructor
  · intro h
    have hz := congrArg (dotProduct x) h
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_zero] at hz
    funext i
    have hf : ∀ j ∈ Finset.univ, 0 ≤ (M *ᵥ x) j * (M *ᵥ x) j :=
      fun j _ ↦ mul_self_nonneg _
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hf).mp hz i (Finset.mem_univ i))
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- The column Gram determinant is nonzero if and only if the only homogeneous
solution is zero. -/
theorem gram_det_ne_zero_iff [DecidableEq J] (M : Matrix I J ℝ) :
    (Mᵀ * M).det ≠ 0 ↔ ∀ x, M *ᵥ x = 0 → x = 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hi x hx
    apply hi
    rw [(gram_kernel M x).mpr hx, Matrix.mulVec_zero]
  · intro hk x y hxy
    apply sub_eq_zero.mp
    apply hk
    apply (gram_kernel M (x - y)).mp
    rw [Matrix.mulVec_sub, hxy, sub_self]

open C109CycleReduction

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A genuinely flipped path assignment has a nonzero explicit Gram guard
whenever its anchor and mixed entries agree with the positive reference chart. -/
theorem flipped_cycle_gram_ne_zero (Z : Matrix (Edge P) (Edge P) ℝ)
    (swap : P → P → Prop) [DecidableRel swap]
    (hSym : ∀ ⦃i j⦄, swap i j → swap j i) (hIrr : ∀ i, ¬ swap i i)
    (hFlip : ∃ i j, swap i j)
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
    let M := CXS61.SharedRankOneCycles.cycleStack Z cycle
    (Mᵀ * M).det ≠ 0 := by
  apply (gram_det_ne_zero_iff _).mpr
  intro h hh
  have he := (equations_iff_stack Z h).mpr hh
  have hhRig := C109CycleEnergyJoin.homogeneous_cycle_rigidity he swap hSym hIrr v d hv hd
    r κ γ hκ p hp hr hA hC hP hc hTotal
  by_contra hne
  obtain ⟨i, j, hij⟩ := hFlip
  exact hhRig.2.2 hne i j hij

end C109CycleGram

end
