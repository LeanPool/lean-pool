/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.Strips

/-!
# Row estimates for polynomial evaluations on independent inputs

Each Horner step multiplies the remaining row by a scalar of known
cost and adds an independent element of the original set.
-/

@[expose] public section

open Finset
noncomputable section
namespace Slopes.Interpolation
open Dilates Slopes.Dilation Slopes.Strips
variable {A S T : Finset ℚ} {u : ℚ} {K : ℝ} {c b n : ℕ}

open Classical in
/-- A bound on the size of A minus S in terms of the power cost K^c. -/
def Width (A S : Finset ℚ) (K : ℝ) (c : ℕ) :=
  ((minus A S).card : ℝ) ≤ K ^ c * A.card

open Classical in
lemma initial (A : Finset ℚ) (K : ℝ) : Width A {0} K 0 := by
  have hh : minus A {0} ⊆ A := by
    intro x hx
    obtain ⟨a, ha, t, ht, rfl⟩ := minus_iff.mp hx
    rw [mem_singleton.mp ht, sub_zero]; exact ha
  unfold Width
  rw [pow_zero, one_mul]
  exact Nat.cast_le.mpr (card_le_card hh)

open Classical in
lemma Width.subset (hs : Width A S K c) (h : T ⊆ S) : Width A T K c := by
  unfold Width at *
  apply le_trans _ hs
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := minus_iff.mp hz
  exact minus_iff.mpr ⟨x, hx, y, h hy, rfl⟩

open Classical in
lemma Width.product (hA : A.Nonempty) (hk : 1 ≤ K)
    (hs : Width A S K c) (ht : Width A T K b) :
    ((minus S T).card : ℝ) ≤ K ^ (c + b) * A.card := by
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hn : 0 ≤ K := by linarith
  apply le_of_mul_le_mul_right _ hp
  apply (minus_triangle S A T).trans
  rw [minus_symm S A]
  unfold Width at hs ht
  apply (mul_le_mul hs ht (by positivity) (by positivity)).trans_eq
  rw [pow_add]; ring

open Classical in
lemma Width.multiply (hA : A.Nonempty) (hk : 1 ≤ K)
    (hs : Width A S K c) (hu : Good A u (K ^ b)) :
    Width A (scale u S) K (b + c) := by
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hn : 0 ≤ K := by linarith
  by_cases hz : u = 0
  · subst u
    have hh : scale 0 S ⊆ {0} := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      simp
    have he := Width.subset (initial A K) hh
    unfold Width at he ⊢
    exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk (Nat.zero_le _)) hp.le)
  have ht := minus_triangle A (scale u A) (scale u S)
  rw [← scale_minus, scale_card hz, scale_card hz] at ht
  unfold Width at *
  unfold Good at hu
  apply le_of_mul_le_mul_right _ hp
  apply ht.trans
  apply (mul_le_mul hu hs (by positivity) (by positivity)).trans_eq
  rw [pow_add]; ring

open Classical in
lemma Width.plusA (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hs : Width A S K c) : Width A (plus A S) K (3 + c) := by
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hn : 0 ≤ K := by linarith
  have sub : minus A (plus A S) ⊆ minus (minus A A) S := by
    intro z hz
    obtain ⟨x, hx, a, ha, rfl⟩ := minus_iff.mp hz
    obtain ⟨y, hy, v, hv, rfl⟩ := plus_iff.mp ha
    exact minus_iff.mpr ⟨_, minus_iff.mpr ⟨x, hx, y, hy, rfl⟩, v, hv, by ring⟩
  have sub' : minus (minus A A) A ⊆ minus A (plus A A) := by
    intro z hz
    obtain ⟨a, ha, x, hx, rfl⟩ := minus_iff.mp hz
    obtain ⟨y, hy, v, hv, rfl⟩ := minus_iff.mp ha
    exact minus_iff.mpr ⟨y, hy, _, plus_iff.mpr ⟨v, hv, x, hx, rfl⟩, by ring⟩
  unfold Good at h1
  rw [scale_one] at h1
  have hu := (Nat.cast_le.mpr (card_le_card sub')).trans (triple hA (Or.inr h1) hk).1
  unfold Width at hs ⊢
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  apply le_of_mul_le_mul_right _ hp
  apply (minus_triangle _ A _).trans
  apply (mul_le_mul hu hs (by positivity) (by positivity)).trans_eq
  rw [pow_add]; ring

open Classical in
lemma width_layer (hA : A.Nonempty) (hk : 1 ≤ K) (h1 : Good A 1 K)
    (hu : Good A u (K ^ b)) (n : ℕ) :
    Width A (layer u n A) K (n * (b + 3)) := by
  induction n with
  | zero =>
    rw [zero_mul]
    apply (initial A K).subset
    intro z hz
    obtain ⟨a, _, rfl⟩ := layer_iff.mp hz
    simp [poly]
  | succ n ih =>
    rw [show (n + 1) * (b + 3) = 3 + (b + n * (b + 3)) by ring]
    apply (Width.plusA hA hk h1 (Width.multiply hA hk ih hu)).subset
    intro z hz
    obtain ⟨a, ha, rfl⟩ := layer_iff.mp hz
    have ht : poly u n (fun i ↦ a (i + 1)) ∈ layer u n A :=
      layer_iff.mpr ⟨_, fun _ hi ↦ ha _ (Nat.succ_lt_succ hi), rfl⟩
    exact plus_iff.mpr ⟨a 0, ha 0 (by omega), _, mem_image_of_mem _ ht,
      by rw [poly_succ u n a]; ring⟩

end Slopes.Interpolation
