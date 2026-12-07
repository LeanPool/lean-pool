/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S044.Rows1056To1067
public import LeanPool.SandierSerfaty.CertData.Box.Both.S044.Rows1068To1079

/-!
# Outer and negative-part certificate block for rows 1056–1079

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1056 : allFrom (fun j => oGrid.row evalE j) 1056 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1056) o_row_1056 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1057) o_row_1057 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1058) o_row_1058 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1059) o_row_1059
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1060) o_row_1060 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1061) o_row_1061 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1062) o_row_1062 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1063) o_row_1063
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1064) o_row_1064 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1065) o_row_1065 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1066) o_row_1066 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1067) o_row_1067
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1068) o_row_1068 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1069) o_row_1069 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1070) o_row_1070 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1071) o_row_1071
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1072) o_row_1072 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1073) o_row_1073 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1074) o_row_1074 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1075) o_row_1075
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1076) o_row_1076 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1077) o_row_1077 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1078) o_row_1078 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1079) o_row_1079
    (allFrom_zero (fun j => oGrid.row evalE j) 1080)))))))))))))))))))))))))

theorem n_blk_1056 : allFrom (fun j => nGrid.row evalE j) 1056 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1056) n_row_1056 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1057) n_row_1057 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1058) n_row_1058 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1059) n_row_1059
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1060) n_row_1060 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1061) n_row_1061 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1062) n_row_1062 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1063) n_row_1063
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1064) n_row_1064 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1065) n_row_1065 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1066) n_row_1066 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1067) n_row_1067
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1068) n_row_1068 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1069) n_row_1069 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1070) n_row_1070 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1071) n_row_1071
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1072) n_row_1072 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1073) n_row_1073 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1074) n_row_1074 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1075) n_row_1075
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1076) n_row_1076 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1077) n_row_1077 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1078) n_row_1078 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1079) n_row_1079
    (allFrom_zero (fun j => nGrid.row evalE j) 1080)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
