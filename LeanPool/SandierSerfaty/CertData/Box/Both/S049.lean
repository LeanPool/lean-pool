/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S049.Rows1176To1187
public import LeanPool.SandierSerfaty.CertData.Box.Both.S049.Rows1188To1199

/-!
# Outer and negative-part certificate block for rows 1176–1199

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1176 : allFrom (fun j => oGrid.row evalE j) 1176 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1176) o_row_1176 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1177) o_row_1177 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1178) o_row_1178 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1179) o_row_1179
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1180) o_row_1180 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1181) o_row_1181 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1182) o_row_1182 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1183) o_row_1183
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1184) o_row_1184 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1185) o_row_1185 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1186) o_row_1186 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1187) o_row_1187
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1188) o_row_1188 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1189) o_row_1189 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1190) o_row_1190 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1191) o_row_1191
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1192) o_row_1192 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1193) o_row_1193 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1194) o_row_1194 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1195) o_row_1195
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1196) o_row_1196 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1197) o_row_1197 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1198) o_row_1198 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1199) o_row_1199
    (allFrom_zero (fun j => oGrid.row evalE j) 1200)))))))))))))))))))))))))

theorem n_blk_1176 : allFrom (fun j => nGrid.row evalE j) 1176 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1176) n_row_1176 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1177) n_row_1177 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1178) n_row_1178 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1179) n_row_1179
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1180) n_row_1180 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1181) n_row_1181 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1182) n_row_1182 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1183) n_row_1183
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1184) n_row_1184 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1185) n_row_1185 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1186) n_row_1186 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1187) n_row_1187
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1188) n_row_1188 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1189) n_row_1189 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1190) n_row_1190 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1191) n_row_1191
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1192) n_row_1192 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1193) n_row_1193 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1194) n_row_1194 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1195) n_row_1195
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1196) n_row_1196 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1197) n_row_1197 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1198) n_row_1198 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1199) n_row_1199
    (allFrom_zero (fun j => nGrid.row evalE j) 1200)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
