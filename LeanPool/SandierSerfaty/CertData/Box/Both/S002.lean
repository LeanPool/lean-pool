/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S002.Rows48To59
public import LeanPool.SandierSerfaty.CertData.Box.Both.S002.Rows60To71

/-!
# Outer and negative-part certificate block for rows 48–71

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_48 : allFrom (fun j => oGrid.row evalE j) 48 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 48) o_row_48 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 49) o_row_49 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 50)
    o_row_50 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 51) o_row_51 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 52) o_row_52 (allFrom_cons (f := fun j => oGrid.row evalE j)
    (a := 53) o_row_53 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 54) o_row_54
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 55) o_row_55 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 56) o_row_56 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 57)
    o_row_57 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 58) o_row_58 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 59) o_row_59 (allFrom_cons (f := fun j => oGrid.row evalE j)
    (a := 60) o_row_60 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 61) o_row_61
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 62) o_row_62 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 63) o_row_63 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 64)
    o_row_64 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 65) o_row_65 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 66) o_row_66 (allFrom_cons (f := fun j => oGrid.row evalE j)
    (a := 67) o_row_67 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 68) o_row_68
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 69) o_row_69 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 70) o_row_70 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 71)
    o_row_71 (allFrom_zero (fun j => oGrid.row evalE j) 72)))))))))))))))))))))))))

theorem n_blk_48 : allFrom (fun j => nGrid.row evalE j) 48 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 48) n_row_48 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 49) n_row_49 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 50)
    n_row_50 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 51) n_row_51 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 52) n_row_52 (allFrom_cons (f := fun j => nGrid.row evalE j)
    (a := 53) n_row_53 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 54) n_row_54
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 55) n_row_55 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 56) n_row_56 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 57)
    n_row_57 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 58) n_row_58 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 59) n_row_59 (allFrom_cons (f := fun j => nGrid.row evalE j)
    (a := 60) n_row_60 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 61) n_row_61
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 62) n_row_62 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 63) n_row_63 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 64)
    n_row_64 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 65) n_row_65 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 66) n_row_66 (allFrom_cons (f := fun j => nGrid.row evalE j)
    (a := 67) n_row_67 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 68) n_row_68
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 69) n_row_69 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 70) n_row_70 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 71)
    n_row_71 (allFrom_zero (fun j => nGrid.row evalE j) 72)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
