/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S046.Rows1104To1115
public import LeanPool.SandierSerfaty.CertData.Box.Both.S046.Rows1116To1127

/-!
# Outer and negative-part certificate block for rows 1104–1127

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1104 : allFrom (fun j => oGrid.row evalE j) 1104 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1104) o_row_1104 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1105) o_row_1105 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1106) o_row_1106 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1107) o_row_1107
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1108) o_row_1108 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1109) o_row_1109 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1110) o_row_1110 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1111) o_row_1111
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1112) o_row_1112 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1113) o_row_1113 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1114) o_row_1114 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1115) o_row_1115
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1116) o_row_1116 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1117) o_row_1117 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1118) o_row_1118 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1119) o_row_1119
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1120) o_row_1120 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1121) o_row_1121 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1122) o_row_1122 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1123) o_row_1123
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1124) o_row_1124 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1125) o_row_1125 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1126) o_row_1126 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1127) o_row_1127
    (allFrom_zero (fun j => oGrid.row evalE j) 1128)))))))))))))))))))))))))

theorem n_blk_1104 : allFrom (fun j => nGrid.row evalE j) 1104 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1104) n_row_1104 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1105) n_row_1105 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1106) n_row_1106 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1107) n_row_1107
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1108) n_row_1108 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1109) n_row_1109 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1110) n_row_1110 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1111) n_row_1111
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1112) n_row_1112 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1113) n_row_1113 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1114) n_row_1114 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1115) n_row_1115
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1116) n_row_1116 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1117) n_row_1117 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1118) n_row_1118 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1119) n_row_1119
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1120) n_row_1120 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1121) n_row_1121 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1122) n_row_1122 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1123) n_row_1123
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1124) n_row_1124 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1125) n_row_1125 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1126) n_row_1126 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1127) n_row_1127
    (allFrom_zero (fun j => nGrid.row evalE j) 1128)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
