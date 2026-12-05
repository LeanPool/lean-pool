/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Chambers.Basic

/-!
# Rank-one wall test descriptors

`Wall` describes the wall comparisons needed for the lifted-alcove protocol.
We include data which simplify the geometric proof of the wall law, even where
it could instead be inferred. Existence will be checked for concrete wall tests.
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole

/-- A grid point and axis defining a chamber wall. -/
structure Wall where
  /-- T of `Wall`, of type `TorusAngles`. -/
  t : TorusAngles
  t_mem : t ∈ grid
  /-- Axis of `Wall`, of type `Fin 3`. -/
  axis : Fin 3
  /-- N of `Wall`, of type `ℕ`. -/
  n : ℕ
  n_valid : n = 2 ∨ n = 3
  /-- Weight of `Wall`, of type `Fin n → Weight`. -/
  weight : Fin n → Weight
  axial (i : Fin n) :
    (weight i).coeff axis.castSucc =
      (if upper t axis then (1 : ℤ) else -1) * ((n : ℤ) - 1 - 2 * i.val)
  constValue (k : Fin 4) (hk : k ≠ axis.castSucc) (i j : Fin n) :
    (weight i).coeff k = (weight j).coeff k
  moving : ∃ k : Fin 4, k ≠ axis.castSucc ∧ ∀ i, (weight i).coeff k ≠ 0
  roots (k : Fin 3) : (∃ m : ℤ, 2 * t k.castSucc = m) ↔ k = axis
  resonant (w : Weight) : (∃ m : ℤ, w.eval t = m) ↔ ∃ i, w = weight i ∨ w = (weight i).flip
  /-- Sector of `Wall`, of type `Fin (n + 1) → Chamber`. -/
  sector : Fin (n + 1) → Chamber
  incident (k : Fin (n + 1)) : t ∈ (sector k).cell
  plus (k : Fin (n + 1)) (w : Weight) :
    w ∈ (sector k).plus t ↔ ∃ i, w = if i.val < k.val then weight i else (weight i).flip

/-- Weak form of the doublet and triplet wall identities,
in terms of unoriented transport of orientable degrees. -/
def WallLaw {n : ℕ} (d : Fin (n + 1) → Option ℕ) : Prop :=
  (∀ i j, d i = none → d j = none) ∧
  (∀ i, (∀ j, j ≠ i → d j = some 0) → d i ≠ none → d i = some 0)

end Yamabe.TorusCap.Chambers

end

end

end ExoticFourSphere
