/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S054.Rows1296To1307
public import LeanPool.SandierSerfaty.CertData.Box.Both.S054.Rows1308To1319

/-!
# Outer and negative-part certificate block for rows 1296–1319

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1296 : allFrom (fun j => oGrid.row evalE j) 1296 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1296) o_row_1296 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1297) o_row_1297 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1298) o_row_1298 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1299) o_row_1299
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1300) o_row_1300 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1301) o_row_1301 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1302) o_row_1302 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1303) o_row_1303
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1304) o_row_1304 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1305) o_row_1305 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1306) o_row_1306 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1307) o_row_1307
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1308) o_row_1308 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1309) o_row_1309 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1310) o_row_1310 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1311) o_row_1311
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1312) o_row_1312 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1313) o_row_1313 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1314) o_row_1314 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1315) o_row_1315
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1316) o_row_1316 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1317) o_row_1317 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1318) o_row_1318 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1319) o_row_1319
    (allFrom_zero (fun j => oGrid.row evalE j) 1320)))))))))))))))))))))))))

theorem n_blk_1296 : allFrom (fun j => nGrid.row evalE j) 1296 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1296) n_row_1296 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1297) n_row_1297 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1298) n_row_1298 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1299) n_row_1299
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1300) n_row_1300 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1301) n_row_1301 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1302) n_row_1302 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1303) n_row_1303
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1304) n_row_1304 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1305) n_row_1305 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1306) n_row_1306 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1307) n_row_1307
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1308) n_row_1308 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1309) n_row_1309 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1310) n_row_1310 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1311) n_row_1311
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1312) n_row_1312 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1313) n_row_1313 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1314) n_row_1314 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1315) n_row_1315
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1316) n_row_1316 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1317) n_row_1317 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1318) n_row_1318 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1319) n_row_1319
    (allFrom_zero (fun j => nGrid.row evalE j) 1320)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
