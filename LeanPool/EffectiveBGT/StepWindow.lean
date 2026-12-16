/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyExponents
public import LeanPool.EffectiveBGT.StepBox
public import LeanPool.EffectiveBGT.StepCost

/-! The class bound uses the original short cover and holds together
with the quasipolynomial size, covering and rank estimates. -/

@[expose] public noncomputable section
namespace BGT.Root
open Layers Finset Local Local.Chart


variable {G : Type} {L : Local G} {K : Local.Budget} {A X : Finset G} {u : ℕ}

theorem cube_count (size : (X.card : ℝ) ≤ K.base) : X.card ≤ param K :=
  (Nat.cast_le.mp (size.trans (Nat.le_ceil _))).trans (le_max_right _ _)

theorem window_step (h : L.Covered K A) (lo : 2 ^ 32 ≤ u) (lim : param K ≤ 2 ^ u)
    (cube : (X : Set G) ⊆ L.power A 3) (cov : L.pair A A ⊆ L.pair X A)
    (card : X.card ≤ param K) :
    ∃ (P : Finset G) (r s : ℕ), P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
      (∀ W : Finset G, (W : Set G) ⊆ L.power A 72 →
        W.card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent) * P.card) ∧
      (∃ Y ⊆ A, Y.card ≤ 2 ^ (u ^ quasipolyLogStepLossExponent) ∧ (A : Set G) ⊆ L.pair Y P) ∧
      r ≤ u ^ quasipolyStructureExponent ∧ s ≤ r ∧ 2 ^ s ≤ 4 * (param K) ^ 7 ∧
      StepWide L P r s ((4 : ℝ) ^ r) := by
  classical
  let : Fintype (Window L A) := (finite_window h).fintype
  have C := scales lo
  obtain ⟨Z⟩ := C.rich h lim
  obtain ⟨P, r, s, ne, sub, sz, ⟨Y, ys, yc, cover⟩, hr, sr, cls, wide⟩ := Z.stepBox cube cov card
      lim
  have et := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (quasi_cost C.first).1
  have b := class_cost lo et
  refine ⟨P, r, s, ne, sub,?_, ⟨Y, ys, yc.trans (Nat.pow_le_pow_right (by decide) b), cover⟩,
    hr.trans et, sr, cls,?_⟩
  · intro W hw
    exact (window_lower hw).trans (sz.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) b)))
  simpa only [normalC, factor, Nat.cast_pow, Nat.cast_ofNat] using wide

end BGT.Root
