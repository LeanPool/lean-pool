/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S000.Rows0To11
public import LeanPool.SandierSerfaty.CertData.Box.Both.S000.Rows12To23

/-!
# Outer and negative-part certificate block for rows 0–23

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_0 : allFrom (fun j => oGrid.row evalE j) 0 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 0) o_row_0 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 1) o_row_1 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 2)
    o_row_2 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 3) o_row_3 (allFrom_cons (f := fun
    j => oGrid.row evalE j) (a := 4) o_row_4 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    5) o_row_5 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 6) o_row_6 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 7) o_row_7 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 8) o_row_8 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 9) o_row_9 (allFrom_cons (f
    := fun j => oGrid.row evalE j) (a := 10) o_row_10 (allFrom_cons (f := fun j => oGrid.row evalE
    j) (a := 11) o_row_11 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 12) o_row_12
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 13) o_row_13 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 14) o_row_14 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 15)
    o_row_15 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 16) o_row_16 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 17) o_row_17 (allFrom_cons (f := fun j => oGrid.row evalE j)
    (a := 18) o_row_18 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 19) o_row_19
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 20) o_row_20 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 21) o_row_21 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 22)
    o_row_22 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 23) o_row_23 (allFrom_zero (fun j
    => oGrid.row evalE j) 24)))))))))))))))))))))))))

theorem n_blk_0 : allFrom (fun j => nGrid.row evalE j) 0 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 0) n_row_0 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 1) n_row_1 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 2)
    n_row_2 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 3) n_row_3 (allFrom_cons (f := fun
    j => nGrid.row evalE j) (a := 4) n_row_4 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    5) n_row_5 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 6) n_row_6 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 7) n_row_7 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 8) n_row_8 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 9) n_row_9 (allFrom_cons (f
    := fun j => nGrid.row evalE j) (a := 10) n_row_10 (allFrom_cons (f := fun j => nGrid.row evalE
    j) (a := 11) n_row_11 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 12) n_row_12
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 13) n_row_13 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 14) n_row_14 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 15)
    n_row_15 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 16) n_row_16 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 17) n_row_17 (allFrom_cons (f := fun j => nGrid.row evalE j)
    (a := 18) n_row_18 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 19) n_row_19
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 20) n_row_20 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 21) n_row_21 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 22)
    n_row_22 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 23) n_row_23 (allFrom_zero (fun j
    => nGrid.row evalE j) 24)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
