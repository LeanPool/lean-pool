/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.RowsBound
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fintype

/-!
# Counting partitions up to a global relabelling

Colourings with the same equality relation differ by a permutation of the palette, including
when some colours are unused.
-/

@[expose] public section

namespace FactorBound.Many
noncomputable section

variable {n b : ℕ}

theorem relabel (u v : Fin n → Fin b)
    (same : ∀ x y, u x = u y ↔ v x = v y) :
    ∃ σ : Equiv.Perm (Fin b), ∀ x, σ (u x) = v x := by
  let rep (z : Set.range u) : Fin n := Classical.choose z.property
  have hit (z : Set.range u) : u (rep z) = z.val := Classical.choose_spec z.property
  have inj : Function.Injective (fun z : Set.range u => v (rep z)) := by
    intro a c h
    apply Subtype.ext
    rw [← hit a, ← hit c]
    exact (same _ _).mpr h
  obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair
    (fun z : Set.range u => z.val) _ Subtype.val_injective inj
  refine ⟨σ, fun x => ?_⟩
  let z : Set.range u := ⟨u x, x, rfl⟩
  exact (hs z).trans ((same _ _).mp (hit z))

theorem unlabeled {J : Type} [Fintype J] (f : J → Fin n → Fin b)
    (inj : Function.Injective f) :
    ∃ (c : ℕ) (g : Fin c → J), Fintype.card J ≤ c * b.factorial ∧
      ∀ d e, (∀ x y, f (g d) x = f (g d) y ↔ f (g e) x = f (g e) y) → d = e := by
  let K (i : J) (x y : Fin n) := f i x = f i y
  let R := Set.range K
  let _ : Fintype R := Fintype.ofFinite _
  let rep (z : R) : J := Classical.choose z.property
  have hit (z : R) : K (rep z) = z.val := Classical.choose_spec z.property
  let sub (i : J) : R := ⟨K i, i, rfl⟩
  have rename (i : J) : ∃ σ : Equiv.Perm (Fin b), ∀ x, σ (f (rep (sub i)) x) = f i x := by
    apply relabel
    intro x y
    change K (rep (sub i)) x y ↔ K i x y
    rw [hit]
  choose σ hσ using rename
  have one : Function.Injective (fun i => (sub i, σ i)) := by
    intro i j h
    obtain ⟨eq1, eq2⟩ := Prod.mk.inj h
    apply inj
    funext x
    rw [← hσ i x, ← hσ j x, eq1, eq2]
  let e := (Fintype.equivFin R).symm
  refine ⟨Fintype.card R, fun i => rep (e i), ?_, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] using
      Fintype.card_le_of_injective _ one
  · intro i j h
    apply e.injective
    apply Subtype.ext
    rw [← hit, ← hit]
    exact funext fun x => funext fun y => propext (h x y)

end
end FactorBound.Many
