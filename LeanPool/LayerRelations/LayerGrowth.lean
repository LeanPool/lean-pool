/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.LayerOrbit
public import LeanPool.LayerRelations.Subexp

/-!
# From the least period to the number of labelled relations

The existing classification supplies the least period and the transient.
An estimate on the weight of that period suffices for the growth bound.
-/

@[expose] public section

namespace NP13

/-- Minimality among positive shifts that work from some depth on. -/
def Least {Q B : Type} (φ : Q → List Q) (h : Q → B) (d : ℕ) : Prop :=
  0 < d ∧ Tail φ h d ∧ ∀ e, 0 < e → Tail φ h e → d ≤ e

theorem least_exists {Q B : Type} [Fintype Q] {k : ℕ} (φ : Q → List Q)
    (u : ∀ x, (φ x).length = k) (h : Q → B) :
    ∃ d s, Least φ h d ∧ R φ h = s + d ∧
      s ≤ max 1 (Fintype.card Q - 2) * (Fintype.card Q).choose 2 := by
  obtain ⟨s, d, le, pos, size, _, classify'⟩ := classify φ u h
  refine ⟨d, s, ⟨pos, ⟨s, ?_⟩, ?_⟩, size, le⟩
  · exact fun r sr => (classify' r d pos).mpr ⟨sr, dvd_refl _⟩
  · rintro e he ⟨i, a⟩
    exact Nat.le_of_dvd he ((classify' i e he).mp (a i le_rfl)).2

theorem layer_subexp_of_weight (m : ℕ) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ (Q B : Type) [Fintype Q], n₀ ≤ Fintype.card Q →
      ∀ (k : ℕ) (φ : Q → List Q) (_ : ∀ x, (φ x).length = k) (h : Q → B),
      (∀ d, Least φ h d → weight d ≤ Fintype.card Q - 1) →
        (R φ h) ^ m < 2 ^ Fintype.card Q := by
  obtain ⟨n₀, bound⟩ := subexponential m hm
  refine ⟨n₀, ?_⟩
  intro Q B inst small k φ u h budget
  obtain ⟨d, s, least, size, le⟩ := least_exists φ u h
  rw [size]
  exact bound _ small _ _ least.1 le (budget _ least)

end NP13
