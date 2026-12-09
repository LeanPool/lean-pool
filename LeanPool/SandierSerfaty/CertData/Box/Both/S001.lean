/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S001.Rows24To35
public import LeanPool.SandierSerfaty.CertData.Box.Both.S001.Rows36To47

/-!
# Outer and negative-part certificate block for rows 24–47

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_24 : allFrom (fun j => oGrid.row evalE j) 24 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 24) o_row_24 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 25) o_row_25 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 26)
    o_row_26 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 27) o_row_27 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 28) o_row_28 (allFrom_cons (f := fun j => oGrid.row evalE j)
    (a := 29) o_row_29 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 30) o_row_30
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 31) o_row_31 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 32) o_row_32 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 33)
    o_row_33 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 34) o_row_34 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 35) o_row_35 (allFrom_cons (f := fun j => oGrid.row evalE j)
    (a := 36) o_row_36 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 37) o_row_37
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 38) o_row_38 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 39) o_row_39 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 40)
    o_row_40 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 41) o_row_41 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 42) o_row_42 (allFrom_cons (f := fun j => oGrid.row evalE j)
    (a := 43) o_row_43 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 44) o_row_44
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 45) o_row_45 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 46) o_row_46 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 47)
    o_row_47 (allFrom_zero (fun j => oGrid.row evalE j) 48)))))))))))))))))))))))))

theorem n_blk_24 : allFrom (fun j => nGrid.row evalE j) 24 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 24) n_row_24 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 25) n_row_25 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 26)
    n_row_26 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 27) n_row_27 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 28) n_row_28 (allFrom_cons (f := fun j => nGrid.row evalE j)
    (a := 29) n_row_29 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 30) n_row_30
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 31) n_row_31 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 32) n_row_32 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 33)
    n_row_33 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 34) n_row_34 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 35) n_row_35 (allFrom_cons (f := fun j => nGrid.row evalE j)
    (a := 36) n_row_36 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 37) n_row_37
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 38) n_row_38 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 39) n_row_39 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 40)
    n_row_40 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 41) n_row_41 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 42) n_row_42 (allFrom_cons (f := fun j => nGrid.row evalE j)
    (a := 43) n_row_43 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 44) n_row_44
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 45) n_row_45 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 46) n_row_46 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 47)
    n_row_47 (allFrom_zero (fun j => nGrid.row evalE j) 48)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
