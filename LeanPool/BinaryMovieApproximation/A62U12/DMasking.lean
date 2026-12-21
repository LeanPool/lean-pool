/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.CStencil

/-! Exact signed-count cancellation over equiprobable binary arrays on a finite
window. The revealing weight may be any real function unchanged by the hidden flip. -/

@[expose] public section
namespace A62U12
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Encode a Boolean as a sign, with `true` mapped to `-1`. -/
def bitSign (b : Bool) : ℤ := if b then -1 else 1
theorem bitSign_not (b : Bool) : bitSign (!b) = - bitSign b := by cases b <;> decide
/-- Toggle just the Boolean coordinate at `i`. -/
def flip (i : I) (z : I → Bool) (j : I) : Bool := if j = i then !(z j) else z j
/-- The involution on Boolean configurations that toggles coordinate `i`. -/
def flipEquiv (i : I) : Equiv.Perm (I → Bool) where
  toFun := flip i
  invFun := flip i
  left_inv := by intro z; funext j; by_cases h : j=i <;> simp [flip,h]
  right_inv := by intro z; funext j; by_cases h : j=i <;> simp [flip,h]

/-- Product of coordinate signs with the multiplicities specified by `n`. -/
def character (n : I → ℕ) (z : I → Bool) : ℤ :=
  ∏ j, bitSign (z j) ^ n j

theorem character_flip_once (n : I → ℕ) (z : I → Bool) (i : I) (hi : n i = 1) :
    character n (flip i z) = -character n z := by
  unfold character
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => bitSign (z j) ^ n j) (Finset.mem_univ i)]
  have he : (∏ j ∈ Finset.univ.erase i, bitSign (flip i z j) ^ n j) =
      ∏ j ∈ Finset.univ.erase i, bitSign (z j) ^ n j := by
    apply Finset.prod_congr rfl; intro j hj; simp [flip,(Finset.mem_erase.mp hj).1]
  rw [he]; simp [flip, hi, bitSign_not]

theorem weighted_walsh_zero (n : I → ℕ) (w : (I → Bool) → ℤ) (i : I)
    (hi : n i = 1) (hw : ∀ z, w (flip i z) = w z) :
    ∑ z, w z * character n z = 0 := by
  let F := fun z => w z * character n z
  have h := Equiv.sum_comp (flipEquiv i) F
  change (∑ z, w (flip i z) * character n (flip i z)) = ∑ z, w z * character n z at h
  simp only [hw, character_flip_once _ _ _ hi, mul_neg, Finset.sum_neg_distrib] at h
  omega

/-- For any nonempty selected set of B rows, and fewer than 2k revealed A
sites, the selected XOR's character sums to zero on any full-word fiber. -/
theorem stencil_fiber_cancellation {k : ℕ} (R A : Finset ℤ) (hR : R.Nonempty)
    (hA : A.card < 2 * k) (D : Finset (ℤ × Fin k))
    (hd : ∀ a j, (hitRows R j a).Nonempty → (a, j) ∈ D)
    (w : (D → Bool) → ℤ)
    (hw : ∀ z z', (∀ q : D, q.val.1 ∈ A → z q = z' q) → w z = w z') :
    ∑ z, w z * character (fun q : D => (hitRows R q.val.2 q.val.1).card) z = 0 := by
  obtain ⟨a,ha,j,hj⟩ := unrevealed_singleton R A hR hA
  let i : D := ⟨(a,j),hd a j (Finset.card_pos.mp (by omega))⟩
  apply weighted_walsh_zero _ _ i hj
  intro z; apply hw; intro q hq
  have hne : q ≠ i := by rintro rfl; exact ha hq
  simp [flip,hne]
end A62U12
