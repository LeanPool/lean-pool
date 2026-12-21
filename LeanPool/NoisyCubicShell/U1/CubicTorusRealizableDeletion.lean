/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTorusHamiltonian
public import LeanPool.NoisyCubicShell.U1.FaceFiniteMass

/-! # Cubic Torus Realizable Deletion -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- Separate occurrence events in both check types, without treating the signs
of different violations as independent. -/
def syndromeContained (N : ℕ) (fixed actual : TorusCheckPair N) : Prop :=
  (∀ p, fixed.1 p = 1 → actual.1 p = 1) ∧ (∀ p, fixed.2 p = 1 → actual.2 p = 1)

theorem bit_sub_occupied {a b : F₂} (h : b = 1 → a = 1) : a - b = 1 ↔ a = 1 ∧ b ≠ 1 :=
  (show ∀ a b : F₂, (b = 1 → a = 1) → (a - b = 1 ↔ a = 1 ∧ b ≠ 1) by decide) a b h

/-- Removing an occupied specified syndrome costs exactly its true mass in the
two original check families, including all boundary identifications. -/
theorem torusSyndromeMass_sub (N : ℕ) [NeZero N] (s t : TorusCheckPair N)
    (h : syndromeContained N t s) :
    torusSyndromeMass N s = torusSyndromeMass N t + torusSyndromeMass N (s - t) := by
  classical
  have hp (a b : TorusSpin N) (hh : ∀ p, b p = 1 → a p = 1) :
    (univ.filter (fun p => a p = 1)).card =
      (univ.filter (fun p => b p = 1)).card + (univ.filter (fun p => a p - b p = 1)).card :=
    by
    let A := (univ : Finset (TorusSite N)).filter (fun p => a p = 1)
    let B := (univ : Finset (TorusSite N)).filter (fun p => b p = 1)
    have hBA : B ⊆ A := by
      intro p hp
      exact mem_filter.mpr ⟨mem_univ _, hh p (mem_filter.mp hp).2⟩
    have he : (univ.filter (fun p => a p - b p = 1)) = A \ B :=
      by
      ext p
      simp [A, B, bit_sub_occupied (hh p)]
    rw [he, card_sdiff_of_subset hBA]
    change A.card = B.card + (A.card - B.card)
    have := card_le_card hBA
    omega
  change
    (univ.filter (fun p => s.1 p = 1)).card + (univ.filter (fun p => s.2 p = 1)).card =
      ((univ.filter (fun p => t.1 p = 1)).card + (univ.filter (fun p => t.2 p = 1)).card) +
        ((univ.filter (fun p => s.1 p - t.1 p = 1)).card +
          (univ.filter (fun p => s.2 p - t.2 p = 1)).card)
  rw [hp s.1 t.1 h.1, hp s.2 t.2 h.2]
  omega

/-- Any prescribed realizable union of occupied syndrome components can be removed
by subtracting one fixed spin preimage. The whole union must be realizable;
its individual wrapping components need not be. -/
theorem torusRealizable_deletion (N : ℕ) [NeZero N] (u : ℝ) (hu : 0 ≤ u)
    (t : TorusCheckPair N) (ht : t ∈ LinearMap.range (torusSyndrome N)) :
    U1.OpenFace.finiteEventMass
        (fun q : TorusSpin N =>
          torusSpinWeight N u q / (∑ q' : TorusSpin N, torusSpinWeight N u q'))
        (fun q => syndromeContained N t (torusSyndrome N q)) ≤
      u ^ torusSyndromeMass N t :=
  by
  classical
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp ht
  let w := torusSpinWeight N u
  let Z := ∑ q : TorusSpin N, w q
  have hw (q : TorusSpin N) : 0 ≤ w q := pow_nonneg hu _
  have h0 : w 0 = 1 := by simp [w, torusSpinWeight, torusSyndromeMass]
  have hZ : 0 < Z :=
    by
    have hz : w 0 ≤ Z := single_le_sum (fun q _ => hw q) (mem_univ (0 : TorusSpin N))
    rw [h0] at hz
    linarith
  let S :=
    (univ : Finset (TorusSpin N)).filter (fun q => syndromeContained N t (torusSyndrome N q))
  have he (q : TorusSpin N) (hq : q ∈ S) : w q = u ^ torusSyndromeMass N t * w (q - v) :=
    by
    have hh := torusSyndromeMass_sub N (torusSyndrome N q) t (mem_filter.mp hq).2
    change
      u ^ torusSyndromeMass N (torusSyndrome N q) =
        u ^ torusSyndromeMass N t * u ^ torusSyndromeMass N (torusSyndrome N (q - v))
    rw [← pow_add, map_sub, hv, ← hh]
  have hi : Function.Injective (fun q : TorusSpin N => q - v) := sub_left_injective
  have hc : (∑ q ∈ S, w (q - v)) ≤ Z :=
    by
    rw [← sum_image (fun _ _ _ _ heq => hi heq)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => hw q)
  unfold U1.OpenFace.finiteEventMass
  rw [← sum_filter]
  change (∑ q ∈ S, w q / Z) ≤ _
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv]
  apply (div_le_iff₀ hZ).2
  calc
    _ = ∑ q ∈ S, u ^ torusSyndromeMass N t * w (q - v) := sum_congr rfl he
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hc (pow_nonneg hu _)

/-- After removing all realizable small components from a physical torus
syndrome, the remaining union of large components is still realizable. -/
theorem torusRealizable_remove_family (N : ℕ) {I : Type*} (S : Finset I)
    (A : TorusCheckPair N) (hA : A ∈ LinearMap.range (torusSyndrome N))
    (V : I → TorusCheckPair N) (hv : ∀ i ∈ S, V i ∈ LinearMap.range (torusSyndrome N)) :
    A - (∑ i ∈ S, V i) ∈ LinearMap.range (torusSyndrome N) :=
  Submodule.sub_mem _ hA (Submodule.sum_mem _ hv)

end
end U1.Chi
