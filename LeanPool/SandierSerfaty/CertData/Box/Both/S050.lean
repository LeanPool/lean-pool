/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S050.Rows1200To1211
public import LeanPool.SandierSerfaty.CertData.Box.Both.S050.Rows1212To1223

/-!
# Outer and negative-part certificate block for rows 1200–1223

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1200 : allFrom (fun j => oGrid.row evalE j) 1200 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1200) o_row_1200 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1201) o_row_1201 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1202) o_row_1202 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1203) o_row_1203
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1204) o_row_1204 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1205) o_row_1205 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1206) o_row_1206 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1207) o_row_1207
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1208) o_row_1208 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1209) o_row_1209 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1210) o_row_1210 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1211) o_row_1211
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1212) o_row_1212 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1213) o_row_1213 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1214) o_row_1214 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1215) o_row_1215
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1216) o_row_1216 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1217) o_row_1217 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1218) o_row_1218 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1219) o_row_1219
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1220) o_row_1220 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1221) o_row_1221 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1222) o_row_1222 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1223) o_row_1223
    (allFrom_zero (fun j => oGrid.row evalE j) 1224)))))))))))))))))))))))))

theorem n_blk_1200 : allFrom (fun j => nGrid.row evalE j) 1200 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1200) n_row_1200 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1201) n_row_1201 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1202) n_row_1202 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1203) n_row_1203
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1204) n_row_1204 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1205) n_row_1205 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1206) n_row_1206 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1207) n_row_1207
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1208) n_row_1208 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1209) n_row_1209 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1210) n_row_1210 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1211) n_row_1211
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1212) n_row_1212 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1213) n_row_1213 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1214) n_row_1214 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1215) n_row_1215
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1216) n_row_1216 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1217) n_row_1217 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1218) n_row_1218 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1219) n_row_1219
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1220) n_row_1220 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1221) n_row_1221 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1222) n_row_1222 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1223) n_row_1223
    (allFrom_zero (fun j => nGrid.row evalE j) 1224)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
