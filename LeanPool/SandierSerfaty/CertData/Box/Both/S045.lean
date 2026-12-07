/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S045.Rows1080To1091
public import LeanPool.SandierSerfaty.CertData.Box.Both.S045.Rows1092To1103

/-!
# Outer and negative-part certificate block for rows 1080–1103

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1080 : allFrom (fun j => oGrid.row evalE j) 1080 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1080) o_row_1080 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1081) o_row_1081 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1082) o_row_1082 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1083) o_row_1083
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1084) o_row_1084 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1085) o_row_1085 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1086) o_row_1086 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1087) o_row_1087
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1088) o_row_1088 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1089) o_row_1089 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1090) o_row_1090 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1091) o_row_1091
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1092) o_row_1092 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1093) o_row_1093 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1094) o_row_1094 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1095) o_row_1095
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1096) o_row_1096 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1097) o_row_1097 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1098) o_row_1098 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1099) o_row_1099
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1100) o_row_1100 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1101) o_row_1101 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1102) o_row_1102 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1103) o_row_1103
    (allFrom_zero (fun j => oGrid.row evalE j) 1104)))))))))))))))))))))))))

theorem n_blk_1080 : allFrom (fun j => nGrid.row evalE j) 1080 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1080) n_row_1080 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1081) n_row_1081 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1082) n_row_1082 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1083) n_row_1083
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1084) n_row_1084 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1085) n_row_1085 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1086) n_row_1086 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1087) n_row_1087
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1088) n_row_1088 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1089) n_row_1089 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1090) n_row_1090 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1091) n_row_1091
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1092) n_row_1092 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1093) n_row_1093 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1094) n_row_1094 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1095) n_row_1095
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1096) n_row_1096 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1097) n_row_1097 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1098) n_row_1098 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1099) n_row_1099
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1100) n_row_1100 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1101) n_row_1101 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1102) n_row_1102 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1103) n_row_1103
    (allFrom_zero (fun j => nGrid.row evalE j) 1104)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
