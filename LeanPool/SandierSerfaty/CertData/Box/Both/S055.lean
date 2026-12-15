/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S055.Rows1320To1331
public import LeanPool.SandierSerfaty.CertData.Box.Both.S055.Rows1332To1343

/-!
# Outer and negative-part certificate block for rows 1320–1343

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1320 : allFrom (fun j => oGrid.row evalE j) 1320 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1320) o_row_1320 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1321) o_row_1321 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1322) o_row_1322 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1323) o_row_1323
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1324) o_row_1324 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1325) o_row_1325 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1326) o_row_1326 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1327) o_row_1327
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1328) o_row_1328 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1329) o_row_1329 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1330) o_row_1330 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1331) o_row_1331
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1332) o_row_1332 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1333) o_row_1333 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1334) o_row_1334 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1335) o_row_1335
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1336) o_row_1336 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1337) o_row_1337 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1338) o_row_1338 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1339) o_row_1339
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1340) o_row_1340 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1341) o_row_1341 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1342) o_row_1342 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1343) o_row_1343
    (allFrom_zero (fun j => oGrid.row evalE j) 1344)))))))))))))))))))))))))

theorem n_blk_1320 : allFrom (fun j => nGrid.row evalE j) 1320 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1320) n_row_1320 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1321) n_row_1321 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1322) n_row_1322 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1323) n_row_1323
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1324) n_row_1324 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1325) n_row_1325 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1326) n_row_1326 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1327) n_row_1327
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1328) n_row_1328 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1329) n_row_1329 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1330) n_row_1330 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1331) n_row_1331
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1332) n_row_1332 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1333) n_row_1333 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1334) n_row_1334 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1335) n_row_1335
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1336) n_row_1336 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1337) n_row_1337 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1338) n_row_1338 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1339) n_row_1339
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1340) n_row_1340 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1341) n_row_1341 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1342) n_row_1342 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1343) n_row_1343
    (allFrom_zero (fun j => nGrid.row evalE j) 1344)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
