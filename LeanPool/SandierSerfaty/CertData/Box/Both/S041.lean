/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S041.Rows984To995
public import LeanPool.SandierSerfaty.CertData.Box.Both.S041.Rows996To1007

/-!
# Outer and negative-part certificate block for rows 984–1007

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_984 : allFrom (fun j => oGrid.row evalE j) 984 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 984) o_row_984 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 985) o_row_985 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    986) o_row_986 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 987) o_row_987
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 988) o_row_988 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 989) o_row_989 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    990) o_row_990 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 991) o_row_991
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 992) o_row_992 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 993) o_row_993 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    994) o_row_994 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 995) o_row_995
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 996) o_row_996 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 997) o_row_997 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    998) o_row_998 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 999) o_row_999
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1000) o_row_1000 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1001) o_row_1001 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1002) o_row_1002 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1003) o_row_1003
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1004) o_row_1004 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1005) o_row_1005 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1006) o_row_1006 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1007) o_row_1007
    (allFrom_zero (fun j => oGrid.row evalE j) 1008)))))))))))))))))))))))))

theorem n_blk_984 : allFrom (fun j => nGrid.row evalE j) 984 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 984) n_row_984 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 985) n_row_985 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    986) n_row_986 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 987) n_row_987
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 988) n_row_988 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 989) n_row_989 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    990) n_row_990 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 991) n_row_991
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 992) n_row_992 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 993) n_row_993 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    994) n_row_994 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 995) n_row_995
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 996) n_row_996 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 997) n_row_997 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    998) n_row_998 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 999) n_row_999
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1000) n_row_1000 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1001) n_row_1001 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1002) n_row_1002 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1003) n_row_1003
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1004) n_row_1004 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1005) n_row_1005 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1006) n_row_1006 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1007) n_row_1007
    (allFrom_zero (fun j => nGrid.row evalE j) 1008)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
