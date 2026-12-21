/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
public import LeanPool.KPZDirectedLandscape.TASEP.Array.Triangle2
import Mathlib.GroupTheory.Perm.Fin

/-! Terminal modes and the row-reversal sign in BFPS (3.13)–(3.18). -/

@[expose] public section

open scoped BigOperators NNReal

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- Terminal modes with the signs for the decreasing order of initial labels. -/
noncomputable def bfpsTerminal {N : ℕ} (t : ℝ≥0) (y : Config N) (z : ℤ) (j : Fin N) : ℝ :=
  (-1 : ℝ) ^ (N - 1 - j.val) * schutzF ((j.val : ℤ) - (N - 1 : ℕ)) t (z - y.val j)

open Classical in
private theorem rowTail_rev_sign (N : ℕ) :
    Equiv.Perm.sign (Fin.revPerm (n := N)) = ∏ j : Fin N, (-1 : ℤˣ) ^ j.val := by
  induction N with
  | zero => simp [Subsingleton.elim (Fin.revPerm (n := 0)) 1]
  | succ N ih =>
    have hperm :
        finRotate (N + 1) * Fin.revPerm =
          Equiv.Perm.decomposeFin.symm (0, Fin.revPerm (n := N)) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [Equiv.Perm.mul_apply, Fin.revPerm, Fin.rev_zero]
      · rw [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_succ]
        congr 1
        change finRotate (N + 1) j.succ.rev = Equiv.swap 0 0 j.rev.succ
        rw [Equiv.swap_self, Equiv.refl_apply]
        have hn : j.succ.rev ≠ Fin.last N := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_rev, Fin.val_succ, Fin.val_last] at hv
          omega
        apply Fin.ext
        rw [coe_finRotate_of_ne_last hn]
        simp only [Fin.val_succ, Fin.val_rev]
        omega
    have hs := congrArg Equiv.Perm.sign hperm
    rw [map_mul, sign_finRotate, Equiv.Perm.decomposeFin.symm_sign] at hs
    simp only [Nat.succ_sub_one, ite_true, one_mul] at hs
    rw [Fin.prod_univ_castSucc, Fin.val_last, mul_comm]
    change _ = (-1 : ℤˣ) ^ N * (∏ j : Fin N, (-1 : ℤˣ) ^ j.val)
    rw [← ih]
    have hm : ((-1 : ℤˣ) ^ N)⁻¹ = (-1 : ℤˣ) ^ N := by
      simp
    exact (eq_inv_mul_iff_mul_eq.mpr hs).trans (by rw [hm])

open Classical in
private theorem rowTail_rev_sign_real (N : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℝ) =
      ∏ j : Fin N, (-1 : ℝ) ^ (N - 1 - j.val) := by
  rw [rowTail_rev_sign]
  push_cast
  refine Fintype.prod_equiv (Fin.revPerm (n := N)) _ _ fun j => ?_
  congr 1
  simp only [Fin.revPerm_apply, Fin.val_rev]
  omega

open Classical in
/-- In diagonal order, the column signs compensate for the reversal of edge rows. -/
theorem schutzDet_eq_rowTail_det {N : ℕ} (t : ℝ≥0) (y : Config N) (x : Fin N → ℤ) :
    schutzDet t y x =
      (Matrix.of fun i j : Fin N => (-1 : ℝ) ^ (N - 1 - j.val) *
        schutzF ((j.val : ℤ) - i.rev.val) t (x i.rev - y.val j)).det := by
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j => schutzF ((j.val : ℤ) - i.val) t (x i - y.val j)
  have he : schutzDet t y x = M.det := by
    rw [← Matrix.det_submatrix_equiv_self (Fin.revPerm (n := N)) M]
    apply congrArg Matrix.det
    funext i j
    change schutzF ((i.val : ℤ) - j.val) t (x i.rev - y.val j.rev) =
      schutzF ((j.rev.val : ℤ) - i.rev.val) t (x i.rev - y.val j.rev)
    congr 1
    simp only [Fin.val_rev]
    omega
  have hm : (Matrix.of fun i j : Fin N => (-1 : ℝ) ^ (N - 1 - j.val) *
        schutzF ((j.val : ℤ) - i.rev.val) t (x i.rev - y.val j)).det =
      (∏ j : Fin N, (-1 : ℝ) ^ (N - 1 - j.val)) *
        (M.submatrix Fin.revPerm id).det := by
    exact Matrix.det_mul_row _ _
  rw [he, hm, Matrix.det_permute, ← rowTail_rev_sign_real]
  have hs : ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℝ) *
      ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := N))) with h | h <;>
      rw [h] <;> norm_num
  rw [← mul_assoc, hs, one_mul]

end KPZDirectedLandscape.TASEP
