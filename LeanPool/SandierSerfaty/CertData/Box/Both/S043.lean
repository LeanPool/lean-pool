/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S043.Rows1032To1043
public import LeanPool.SandierSerfaty.CertData.Box.Both.S043.Rows1044To1055

/-!
# Outer and negative-part certificate block for rows 1032–1055

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1032 : allFrom (fun j => oGrid.row evalE j) 1032 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1032) o_row_1032 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1033) o_row_1033 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1034) o_row_1034 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1035) o_row_1035
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1036) o_row_1036 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1037) o_row_1037 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1038) o_row_1038 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1039) o_row_1039
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1040) o_row_1040 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1041) o_row_1041 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1042) o_row_1042 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1043) o_row_1043
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1044) o_row_1044 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1045) o_row_1045 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1046) o_row_1046 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1047) o_row_1047
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1048) o_row_1048 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1049) o_row_1049 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1050) o_row_1050 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1051) o_row_1051
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1052) o_row_1052 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1053) o_row_1053 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1054) o_row_1054 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1055) o_row_1055
    (allFrom_zero (fun j => oGrid.row evalE j) 1056)))))))))))))))))))))))))

theorem n_blk_1032 : allFrom (fun j => nGrid.row evalE j) 1032 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1032) n_row_1032 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1033) n_row_1033 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1034) n_row_1034 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1035) n_row_1035
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1036) n_row_1036 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1037) n_row_1037 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1038) n_row_1038 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1039) n_row_1039
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1040) n_row_1040 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1041) n_row_1041 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1042) n_row_1042 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1043) n_row_1043
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1044) n_row_1044 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1045) n_row_1045 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1046) n_row_1046 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1047) n_row_1047
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1048) n_row_1048 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1049) n_row_1049 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1050) n_row_1050 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1051) n_row_1051
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1052) n_row_1052 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1053) n_row_1053 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1054) n_row_1054 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1055) n_row_1055
    (allFrom_zero (fun j => nGrid.row evalE j) 1056)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
