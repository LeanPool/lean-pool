/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S056.Rows1344To1355
public import LeanPool.SandierSerfaty.CertData.Box.Both.S056.Rows1356To1367

/-!
# Outer and negative-part certificate block for rows 1344–1367

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1344 : allFrom (fun j => oGrid.row evalE j) 1344 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1344) o_row_1344 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1345) o_row_1345 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1346) o_row_1346 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1347) o_row_1347
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1348) o_row_1348 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1349) o_row_1349 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1350) o_row_1350 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1351) o_row_1351
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1352) o_row_1352 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1353) o_row_1353 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1354) o_row_1354 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1355) o_row_1355
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1356) o_row_1356 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1357) o_row_1357 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1358) o_row_1358 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1359) o_row_1359
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1360) o_row_1360 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1361) o_row_1361 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1362) o_row_1362 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1363) o_row_1363
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1364) o_row_1364 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1365) o_row_1365 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1366) o_row_1366 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1367) o_row_1367
    (allFrom_zero (fun j => oGrid.row evalE j) 1368)))))))))))))))))))))))))

theorem n_blk_1344 : allFrom (fun j => nGrid.row evalE j) 1344 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1344) n_row_1344 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1345) n_row_1345 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1346) n_row_1346 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1347) n_row_1347
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1348) n_row_1348 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1349) n_row_1349 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1350) n_row_1350 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1351) n_row_1351
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1352) n_row_1352 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1353) n_row_1353 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1354) n_row_1354 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1355) n_row_1355
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1356) n_row_1356 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1357) n_row_1357 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1358) n_row_1358 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1359) n_row_1359
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1360) n_row_1360 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1361) n_row_1361 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1362) n_row_1362 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1363) n_row_1363
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1364) n_row_1364 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1365) n_row_1365 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1366) n_row_1366 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1367) n_row_1367
    (allFrom_zero (fun j => nGrid.row evalE j) 1368)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
