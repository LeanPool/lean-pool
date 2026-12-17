/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.FaceNativeOffset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Face Branch Count -/

@[expose] public section

namespace U1.OpenFace
open Finset
noncomputable section

/-- Equality of both offset coordinates modulo the current dyadic scale. -/
def OffsetModEq (s : ℤ) (p q : ℤ × ℤ) : Prop :=
  p.1 ≡ q.1 [ZMOD s] ∧ p.2 ≡ q.2 [ZMOD s]

/-- Attach the refined low bits and coarse Laurent shift to a parent residue representative.
-/
def refinedOffset (s : ℤ) (p : ℤ × ℤ) (i : Fin 4) (w : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 + s * (fineOffset i w).1, p.2 + s * (fineOffset i w).2)

theorem same_refinement_implies_parent_congruence (s : ℤ) (p q : ℤ × ℤ) (i j : Fin 4)
    (a b : ℤ × ℤ) (h : OffsetModEq (s * 2) (refinedOffset s p i a) (refinedOffset s q j b)) :
    OffsetModEq s p q := by
  have h₁ := Int.ModEq.of_mul_right 2 h.1
  have h₂ := Int.ModEq.of_mul_right 2 h.2
  unfold refinedOffset at h₁ h₂
  exact
    ⟨Int.ModEq.add_right_cancel
        (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right s _) |>.trans
          (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right s _)).symm)
        h₁,
      Int.ModEq.add_right_cancel
        (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right s _) |>.trans
          (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right s _)).symm)
        h₂⟩

theorem same_refinement_implies_child_class (s : ℤ) (hs : s ≠ 0) (p : ℤ × ℤ) (i j : Fin 4)
    (a b : ℤ × ℤ) (h : OffsetModEq (s * 2) (refinedOffset s p i a) (refinedOffset s p j b)) :
    i = j :=
  by
  have h₁ := Int.ModEq.mul_left_cancel' hs (Int.ModEq.add_left_cancel' p.1 h.1)
  have h₂ := Int.ModEq.mul_left_cancel' hs (Int.ModEq.add_left_cancel' p.2 h.2)
  exact fineOffset_mod_two_inj i j a b h₁.eq h₂.eq

/-- Pairwise residue separation is an invariant of a set of chosen live representatives. -/
def ResiduesDistinct (s : ℤ) (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, OffsetModEq s p q → p = q

/-- Exact factor-three growth of representatives from one dyadic level to the next.
No two children merge, either across different parents or within a parent. -/
theorem triple_refinement (s : ℤ) (hs : s ≠ 0) (S : Finset (ℤ × ℤ))
    (hsep : ResiduesDistinct s S) (classes : (ℤ × ℤ) → Finset (Fin 4))
    (hclasses : ∀ p ∈ S, 3 ≤ (classes p).card) (w : (ℤ × ℤ) → Fin 4 → ℤ × ℤ) :
    let N := (S.sigma classes).image (fun p => refinedOffset s p.1 p.2 (w p.1 p.2))
    3 * S.card ≤ N.card ∧ ResiduesDistinct (s * 2) N :=
  by
  classical
  let f : (Σ _ : ℤ × ℤ, Fin 4) → (ℤ × ℤ) := fun p => refinedOffset s p.1 p.2 (w p.1 p.2)
  have inj (p q : Σ _ : ℤ × ℤ, Fin 4) (hp : p ∈ S.sigma classes) (hq : q ∈ S.sigma classes)
    (he : OffsetModEq (s * 2) (f p) (f q)) : p = q :=
    by
    rcases p with ⟨p, i⟩
    rcases q with ⟨q, j⟩
    have e :=
      hsep p (mem_sigma.mp hp).1 q (mem_sigma.mp hq).1
        (same_refinement_implies_parent_congruence s p q i j (w p i) (w q j) he)
    subst q
    have e := same_refinement_implies_child_class s hs p i j (w p i) (w p j) he
    subst j
    rfl
  have fi : Set.InjOn f (↑(S.sigma classes) : Set (Σ _ : ℤ × ℤ, Fin 4)) :=
    by
    intro p hp q hq e
    apply inj p q hp hq
    rw [e]
    exact ⟨Int.ModEq.rfl, Int.ModEq.rfl⟩
  change
    3 * S.card ≤ ((S.sigma classes).image f).card ∧
      ResiduesDistinct (s * 2) ((S.sigma classes).image f)
  constructor
  · rw [card_image_of_injOn fi, card_sigma, mul_comm]
    exact le_trans (by simp) (sum_le_sum hclasses)
  · intro p hp q hq he
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := mem_image.mp hq
    exact congrArg f (inj p' q' hp' hq' he)

end
end U1.OpenFace
