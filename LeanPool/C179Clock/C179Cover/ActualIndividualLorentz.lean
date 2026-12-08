/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeLorentzScalar
import Mathlib.Tactic.Ring

/-! Appendix E: Actual Individual Lorentz. -/

@[expose] public section
namespace C179Cover

open Matrix
open scoped MatrixGroups

theorem c179_normalized_lorentz_bilinear_det_square
    (g : A62U5.Deck.RGL) (x y : CoverVector) :
    lorentzPair ((normalizedLorentz g).mulVec x) ((normalizedLorentz g).mulVec y) =
      (g.det.val) ^ 2 * lorentzPair x y := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  simp [lorentzPair, normalizedLorentz, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  ring

theorem c179_actual_individual_deck_lorentz (p : PGL(2, ℝ)) (x y : CoverVector) :
    lorentzPair ((actualDeckMatrix p).mulVec x) ((actualDeckMatrix p).mulVec y) =
      lorentzPair x y := by
  let g := Classical.choose (A62U5.Deck.exists_normalized p)
  have hg : |g.det.val| = 1 := (Classical.choose_spec (A62U5.Deck.exists_normalized p)).1
  have hSq : (g.det.val) ^ 2 = 1 := by
    calc
      _ = |g.det.val| ^ 2 := (sq_abs _).symm
      _ = 1 := by rw [hg, one_pow]
  change lorentzPair ((normalizedLorentz g).mulVec x) ((normalizedLorentz g).mulVec y) =
    lorentzPair x y
  rw [c179_normalized_lorentz_bilinear_det_square, hSq, one_mul]

end C179Cover
