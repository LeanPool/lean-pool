/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.PermWeight
public import LeanPool.LayerRelations.PermShift

/-!
# Uniform substitutions with a permutation column

One chosen column suffices for the divisibility and weight bounds. The length
may be one. The other columns and the output coding are arbitrary.
-/

@[expose] public section

namespace NP13

variable {Q B : Type} {k : ℕ} [Fintype Q]
  (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B)

theorem permuted_period (d : Fin k) (σ : Equiv.Perm Q)
    (col : IsColumn φ u d σ) (P : ℕ) (least : Least φ h P) :
    P ∣ orderOf σ ∧ weight P ≤ Fintype.card Q - 1 := by
  obtain ⟨s, L, _, pos, _, _, rep⟩ := classify φ u h
  obtain ⟨hp, ⟨a, tail⟩, least'⟩ := least
  have le : P ≤ L := least' L pos ⟨s, fun i hi => (rep i L pos).mpr ⟨hi, dvd_refl _⟩⟩
  have ge : L ≤ P := Nat.le_of_dvd hp ((rep a P hp).mp (tail a le_rfl)).2
  have dvd : P ∣ orderOf σ := by
    rw [Nat.le_antisymm le ge]
    exact column_period φ u h d σ col s L pos rep
  exact ⟨dvd, (weight_dvd (orderOf_pos σ) dvd).trans (weight_order σ)⟩

theorem permuted_bound (d : Fin k) (σ : Equiv.Perm Q) (col : IsColumn φ u d σ) :
    R φ h ≤ max 1 (Fintype.card Q - 2) * (Fintype.card Q).choose 2 + orderOf σ := by
  obtain ⟨P, s, least, size, le⟩ := least_exists φ u h
  rw [size]
  exact Nat.add_le_add le
    (Nat.le_of_dvd (orderOf_pos σ) (permuted_period φ u h d σ col P least).1)

theorem permuted_subexponential (m : ℕ) (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ (Q B : Type) [Fintype Q], n₀ ≤ Fintype.card Q →
      ∀ (k : ℕ) (φ : Q → List Q) (u : ∀ x, (φ x).length = k) (h : Q → B)
        (d : Fin k) (σ : Equiv.Perm Q), IsColumn φ u d σ →
          (R φ h) ^ m < 2 ^ Fintype.card Q := by
  obtain ⟨n₀, bound⟩ := layer_subexp_of_weight m hm
  refine ⟨n₀, ?_⟩
  intro Q B inst large k φ u h d σ col
  exact bound Q B large k φ u h fun P least => (permuted_period φ u h d σ col P least).2

end NP13
