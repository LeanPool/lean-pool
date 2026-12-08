/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S048.Rows1152To1163
public import LeanPool.SandierSerfaty.CertData.Box.Both.S048.Rows1164To1175

/-!
# Outer and negative-part certificate block for rows 1152–1175

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1152 : allFrom (fun j => oGrid.row evalE j) 1152 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1152) o_row_1152 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1153) o_row_1153 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1154) o_row_1154 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1155) o_row_1155
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1156) o_row_1156 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1157) o_row_1157 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1158) o_row_1158 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1159) o_row_1159
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1160) o_row_1160 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1161) o_row_1161 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1162) o_row_1162 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1163) o_row_1163
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1164) o_row_1164 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1165) o_row_1165 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1166) o_row_1166 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1167) o_row_1167
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1168) o_row_1168 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1169) o_row_1169 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1170) o_row_1170 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1171) o_row_1171
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1172) o_row_1172 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1173) o_row_1173 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1174) o_row_1174 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1175) o_row_1175
    (allFrom_zero (fun j => oGrid.row evalE j) 1176)))))))))))))))))))))))))

theorem n_blk_1152 : allFrom (fun j => nGrid.row evalE j) 1152 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1152) n_row_1152 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1153) n_row_1153 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1154) n_row_1154 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1155) n_row_1155
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1156) n_row_1156 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1157) n_row_1157 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1158) n_row_1158 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1159) n_row_1159
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1160) n_row_1160 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1161) n_row_1161 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1162) n_row_1162 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1163) n_row_1163
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1164) n_row_1164 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1165) n_row_1165 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1166) n_row_1166 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1167) n_row_1167
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1168) n_row_1168 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1169) n_row_1169 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1170) n_row_1170 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1171) n_row_1171
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1172) n_row_1172 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1173) n_row_1173 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1174) n_row_1174 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1175) n_row_1175
    (allFrom_zero (fun j => nGrid.row evalE j) 1176)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
