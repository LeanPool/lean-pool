/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

public import LeanPool.FourTranslations.Boards
public import LeanPool.FourTranslations.Checks
public import Mathlib.Tactic.FinCases

/-! # A square and a regular hexagon with four translations -/

@[expose] public section

namespace FourTranslations.Cert.Example
noncomputable section

/-- The four batches indexed by their assigned translations. -/
def group : Fin 4 → Batch := ![batchA, batchB, batchC, batchD]

theorem valid (i : Fin 4) : (group i).valid square hexagon = true := by
  fin_cases i
  · exact validA
  · exact validB
  · exact validC
  exact validD

/-- The closed-triangle data on the square side of one translation. -/
def lists (i : Fin 4) := Batch.faces (b := group i) (m := square) (n := hexagon) (valid i)

theorem lists_ne (i : Fin 4) : lists i ≠ [] := by
  apply Batch.faces_ne (b := group i) (m := square) (n := hexagon)
  fin_cases i <;> exact List.cons_ne_nil _ _

/-- The complex translation vector of the indexed batch. -/
def motion (i : Fin 4) := (group i).v.loc

theorem injective_motion : Function.Injective motion := by
  have rea : (fun i => (motion i).re) = ![(-3 / 4 : ℝ), 0, 0, 3 / 4] := by
    funext i
    fin_cases i <;>
      norm_num [motion, group, batchA, batchB, batchC, batchD, Point.loc, Scalar.val]
  have imag : (motion 2).im < (motion 1).im := by
    change batchC.v.loc.im < batchB.v.loc.im
    norm_num [batchB, batchC, Point.loc, Scalar.val]
    nlinarith only [mul_pos (by linarith [S_bounds.1] : 0 < S)
      (by linarith [W_bounds.2] : 0 < 1 - W)]
  intro i j eq
  have p := congrFun rea i
  rw [eq] at p
  have q := congrFun rea j
  have e := p.symm.trans q
  fin_cases i <;> fin_cases j <;> norm_num at e <;> try rfl
  · exact (imag.ne' (congrArg Complex.im eq)).elim
  exact (imag.ne (congrArg Complex.im eq)).elim

theorem source (w : ChainTest) : ∑ i, w.total (lists i) = w.rim 4 center radius := by
  have h := square.boundary w square_rim flat_square paired_square
  have e (i : Fin 4) : w.total (lists i) =
      (((group i).pairs.map Match.src).map (square.eval w)).sum :=
    Batch.source_sum (m := square) (n := hexagon) (b := group i) (valid i) w
  rw [Fin.sum_univ_four, e, e, e, e]
  simp only [pairs, List.map_append, List.sum_append] at h
  exact h

theorem target (w : ChainTest) :
    ∑ i, w.total ((lists i).map (Face.move (motion i))) = w.rim 6 0 1 := by
  have h := hexagon.boundary w hexagon_rim flat_hexagon paired_hexagon
  have e (i : Fin 4) : w.total ((lists i).map (Face.move (motion i))) =
      (((group i).pairs.map Match.dst).map (hexagon.eval w)).sum :=
    Batch.dest_sum (m := square) (n := hexagon) (b := group i) (valid i) w
  rw [Fin.sum_univ_four, e, e, e, e]
  simp only [pairs, List.map_append, List.sum_append] at h
  exact h

theorem square_to_hexagon : Moves (regular 4 center radius) (regular 6 0 1) 4 := by
  simpa only [Fintype.card_fin] using moves_of_boundary (by decide : 3 ≤ 4) nonzero
    (by decide : 3 ≤ 6) one_ne_zero motion injective_motion lists lists_ne source target

theorem realization : Admits 4 6 (3 * S / 2) 4 :=
  ⟨_, _, _, _, nonzero, one_ne_zero, square_area, hexagon_area, square_to_hexagon⟩

end
end FourTranslations.Cert.Example
