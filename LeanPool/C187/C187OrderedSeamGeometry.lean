/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ConfluentAlternant
public import LeanPool.C187.C187SeamGeometry

/-! # Ordered seam geometry -/

@[expose] public section

namespace C187.PassB

noncomputable section

/-- The signed index displacement of a spectator from the chosen label. -/
def adjacentSpectatorSlope {n : ℕ} (i j : Fin n) : ℝ := (j.val : ℝ) - i.val

theorem adjacentSpectatorSlope_injective {n : ℕ} (i : Fin n) :
    Function.Injective (adjacentSpectatorSlope i) := by
  intro a b h
  unfold adjacentSpectatorSlope at h
  exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

theorem deleted_adjacent_succAbove {n : ℕ} (i : Fin n) :
    i.succ.succAbove i = i.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (by
    change i.val < i.val + 1
    omega)

theorem adjacentAffineSeamGeometry_singleTie {n : ℕ} (i : Fin n) (ξ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (y : Fin (n + 1) → ℝ) :
    IsSingleTie i (fun j => (affineSeamGeometry i.succ ξ ε (adjacentSpectatorSlope i) y j).1) := by
  let x (j : Fin (n + 1)) := (affineSeamGeometry i.succ ξ ε (adjacentSpectatorSlope i) y j).1
  have hzero : ∃ j : Fin n, i.succ.succAbove j = i.castSucc ∧ adjacentSpectatorSlope i j = 0 :=
    ⟨i, deleted_adjacent_succAbove i, by unfold adjacentSpectatorSlope; ring⟩
  have hTie := affineSeamGeometry_tie ξ ε (adjacentSpectatorSlope i) y hzero
  have hEq : x i.castSucc = x i.succ := hTie.1.trans hTie.2.1.symm
  have hOrd {a b : Fin (n + 1)} (ha : a ≠ i.succ) (hb : b ≠ i.succ) (hab : a < b) : x a < x b := by
    obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hb
    have hpq : p < q := (Fin.strictMono_succAbove _).lt_iff_lt.mp hab
    have hlt : (p.val : ℝ) < q.val := by exact_mod_cast (show p.val < q.val from hpq)
    simp only [x, affineSeamGeometry, Fin.insertNth_apply_succAbove, adjacentSpectatorSlope]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hlt _) hε) _
  refine ⟨hEq, ?_⟩
  intro a b hab hne
  change x a < x b
  by_cases hb : b = i.succ
  · subst b
    have ha : a < i.castSucc := by
      have h := show a.val < i.val+1 from hab
      have hn : a ≠ i.castSucc := fun h' => hne (by rw [h'])
      have hv : a.val ≠ i.val := fun h' => hn (Fin.ext h')
      change a.val < i.val
      omega
    rw [← hEq]
    exact hOrd (ne_of_lt hab) (adjacent_positions_ne i) ha
  · by_cases ha : a = i.succ
    · subst a
      rw [← hEq]
      have hlt : i.castSucc < i.succ := by change i.val < i.val+1; omega
      exact hOrd (adjacent_positions_ne i) hb (hlt.trans hab)
    · exact hOrd ha hb hab

end

end C187.PassB
