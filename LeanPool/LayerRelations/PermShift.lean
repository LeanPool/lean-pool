/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.LayerRelations.LayerOrbit

/-!
# Iterating a fixed column

Equality of coded blocks implies equality after reading the chosen column.
For a permutation column, iteration by its order gives a chain of inclusions.
-/

@[expose] public section

namespace NP13
variable {Q B : Type} {k : ℕ} (φ : Q → List Q)
  (u : ∀ x, (φ x).length = k) (h : Q → B)

/-- The specified position of each image agrees with the chosen permutation. -/
def IsColumn (d : Fin k) (σ : Equiv.Perm Q) : Prop :=
  ∀ x, (φ x).get (Fin.cast (u x).symm d) = σ x

open LayerCount in
theorem at_step (d : Fin k) (σ : Equiv.Perm Q) (col : IsColumn φ u d σ)
    (r : ℕ) {x y : Q} (e : At φ h (r + 1) x y) : At φ h r (σ x) (σ y) := by
  let f : Q → Fin k → Q := fun x i => (φ x).get (Fin.cast (u x).symm i)
  have row (l : List Q) (hl : l.length = k) :
      List.ofFn (fun i => l.get (Fin.cast hl.symm i)) = l := by
    subst k
    exact List.ofFn_get l
  have hf (a : Q) : List.ofFn (f a) = φ a := row _ (u a)
  have step : morphism f = List.flatMap φ := by
    funext w
    simp only [morphism, hf]
  have L : At φ h = Layer f h := by
    funext n a b
    simp only [At, Layer, block_direct, step]
  rw [L, layer_step] at e
  rw [L, ← col x, ← col y]
  exact e d

theorem at_shift (d : Fin k) (σ : Equiv.Perm Q) (col : IsColumn φ u d σ)
    (r l : ℕ) {x y : Q} (e : At φ h (r + l) x y) :
    At φ h r ((σ ^ l) x) ((σ ^ l) y) := by
  induction l generalizing x y with
  | zero => exact e
  | succ l ih =>
    rw [pow_succ]
    exact ih (at_step φ u h d σ col (r + l) e)

theorem column_refine (d : Fin k) (σ : Equiv.Perm Q) (col : IsColumn φ u d σ)
    (r : ℕ) {x y : Q} (e : At φ h (r + orderOf σ) x y) : At φ h r x y := by
  have z := at_shift φ u h d σ col r (orderOf σ) e
  rwa [pow_orderOf_eq_one σ] at z

theorem column_period [Finite Q] (d : Fin k) (σ : Equiv.Perm Q) (col : IsColumn φ u d σ)
    (r P : ℕ) (pos : 0 < P)
    (rep : ∀ i e : ℕ, 0 < e → (At φ h i = At φ h (i + e) ↔ r ≤ i ∧ P ∣ e)) :
    P ∣ orderOf σ := by
  let L := orderOf σ
  have hl : 0 < L := orderOf_pos σ
  have mono (j : ℕ) (x y : Q) (e : At φ h (r + L + j * L) x y) : At φ h (r + L) x y := by
    induction j with
    | zero => simpa only [Nat.zero_mul, Nat.add_zero] using e
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc] at e
      exact ih (column_refine φ u h d σ col _ e)
  refine ((rep r L hl).mp ?_).2
  have eq := (rep r (P * L) (Nat.mul_pos pos hl)).mpr ⟨le_rfl, Nat.dvd_mul_right ..⟩
  funext x y
  apply propext
  refine ⟨?_, column_refine φ u h d σ col _⟩
  intro hit
  rw [eq] at hit
  apply mono (P - 1)
  rwa [Nat.add_assoc, Nat.add_comm L, ← Nat.succ_mul, show (P - 1).succ = P by omega]

end NP13
