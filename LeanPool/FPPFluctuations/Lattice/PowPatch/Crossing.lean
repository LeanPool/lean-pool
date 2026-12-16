/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.LineWinding
import Mathlib.Algebra.BigOperators.Intervals

/-! A finite transversal locates the left side of an oriented simple lattice line. -/

public section

namespace FPPLattice

open AhlbergHoffman.Planar

private theorem powPatch_crossing_diff {u v : ℤ × ℤ} (hadj : squareLattice.Adj u v)
    {a b c : ℤ} (hbc : b ≤ c) :
    crossing u v (a, c) - crossing u v (a, b) =
      if u.2 = v.2 ∧ b < u.2 ∧ u.2 ≤ c then colRight (a, 0) v - colRight (a, 0) u else 0 := by
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨v₁, v₂⟩ := v
  rw [squareLattice_adj_iff] at hadj
  simp only [crossing, colRight] at hadj ⊢
  split_ifs <;> omega

/-- When a vertical segment captures precisely the column crossings of a subarc, its winding
jump is the change in the subarc's column indicator. A net crossing to the right locates the
upper endpoint on the left side of the line. -/
theorem powPatch_isLeftOf_of_vertical_crossing {ℓ : ℤ → ℤ × ℤ}
    (hℓ : IsLine squareLattice ℓ) (hfinite : ColumnFinite ℓ) {i j a b c : ℤ}
    (hij : i ≤ j) (hbc : b ≤ c)
    (hi : (ℓ i).1 ≤ a) (hj : a < (ℓ j).1)
    (hends : (a, b) ∉ Set.range ℓ ∧ (a, c) ∉ Set.range ℓ)
    (hwindow : ∀ k : ℤ, colRight (a, 0) (ℓ (k + 1)) ≠ colRight (a, 0) (ℓ k) →
      (((ℓ k).2 = (ℓ (k + 1)).2 ∧ b < (ℓ k).2 ∧ (ℓ k).2 ≤ c) ↔ i ≤ k ∧ k < j)) :
    IsLeftOf ℓ (a, c) := by
  let F (k : ℤ) := colRight (a, 0) (ℓ k)
  let G (k : ℤ) := crossing (ℓ k) (ℓ (k + 1)) (a, c) - crossing (ℓ k) (ℓ (k + 1)) (a, b)
  have hG (k : ℤ) : G k = if i ≤ k ∧ k < j then F (k + 1) - F k else 0 := by
    rw [show G k = _ from powPatch_crossing_diff (hℓ.adj k) hbc]
    by_cases h : F (k + 1) = F k
    · simp only [F] at h
      simp [F, h]
    · simp only [hwindow k h, F]
  have hfiniteCross (d : ℤ) : (Function.support
      (fun k : ℤ => crossing (ℓ k) (ℓ (k + 1)) (a, d))).Finite := by
    apply ((hfinite a).union (hfinite (a + 1))).subset
    intro k hk
    exact crossing_ne_zero_fst hk
  have hsum : lineWinding ℓ (a, c) - lineWinding ℓ (a, b) = F j - F i := by
    unfold lineWinding
    rw [← finsum_sub_distrib (hfiniteCross c) (hfiniteCross b)]
    change (∑ᶠ k, G k) = _
    have hfin : Function.support G ⊆ ↑((Finset.range (j - i).toNat).image
        (fun k : ℕ => i + (k : ℤ))) := by
      intro k hk
      have hm : i ≤ k ∧ k < j := by
        by_contra hm
        exact hk (by rw [hG, ite_eq_right hm])
      apply Finset.mem_image.mpr
      exact ⟨(k - i).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    rw [finsum_eq_sum_of_support_subset G hfin, Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hterm (k : ℕ) (hk : k ∈ Finset.range (j - i).toNat) :
        G (i + (k : ℤ)) = F (i + (↑(k + 1) : ℤ)) - F (i + (k : ℤ)) := by
      have hk' := Finset.mem_range.mp hk
      rw [hG, ite_eq_left (by omega)]
      push_cast
      rw [add_assoc]
    rw [Finset.sum_congr rfl hterm]
    let f (k : ℕ) := F (i + (k : ℤ))
    change (∑ k ∈ Finset.range (j - i).toNat, (f (k + 1) - f k)) = _
    rw [Finset.sum_range_sub]
    have he : i + (↑(j - i).toNat : ℤ) = j := by omega
    simp only [f, he, Nat.cast_zero, add_zero]
  have hFi : F i = 0 := by simpa [F, colRight] using hi
  have hFj : F j = 1 := by simpa [F, colRight] using hj
  rw [hFi, hFj] at hsum
  rcases isLeftOf_or_isRightOf hℓ hends.2 with hl | hr
  · exact hl
  · have hu := IsRightOf.lineWinding_eq hℓ hfinite hr
    rcases isLeftOf_or_isRightOf hℓ hends.1 with hlow | hlow
    · have hlow' := IsLeftOf.lineWinding_eq hℓ hfinite hlow
      omega
    · have hlow' := IsRightOf.lineWinding_eq hℓ hfinite hlow
      omega

end FPPLattice
