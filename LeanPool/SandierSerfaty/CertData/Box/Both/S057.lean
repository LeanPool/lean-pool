/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S057.Rows1368To1379
public import LeanPool.SandierSerfaty.CertData.Box.Both.S057.Rows1380To1391

/-!
# Outer and negative-part certificate block for rows 1368–1391

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1368 : allFrom (fun j => oGrid.row evalE j) 1368 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1368) o_row_1368 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1369) o_row_1369 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1370) o_row_1370 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1371) o_row_1371
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1372) o_row_1372 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1373) o_row_1373 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1374) o_row_1374 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1375) o_row_1375
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1376) o_row_1376 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1377) o_row_1377 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1378) o_row_1378 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1379) o_row_1379
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1380) o_row_1380 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1381) o_row_1381 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1382) o_row_1382 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1383) o_row_1383
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1384) o_row_1384 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1385) o_row_1385 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1386) o_row_1386 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1387) o_row_1387
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1388) o_row_1388 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1389) o_row_1389 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1390) o_row_1390 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1391) o_row_1391
    (allFrom_zero (fun j => oGrid.row evalE j) 1392)))))))))))))))))))))))))

theorem n_blk_1368 : allFrom (fun j => nGrid.row evalE j) 1368 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1368) n_row_1368 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1369) n_row_1369 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1370) n_row_1370 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1371) n_row_1371
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1372) n_row_1372 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1373) n_row_1373 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1374) n_row_1374 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1375) n_row_1375
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1376) n_row_1376 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1377) n_row_1377 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1378) n_row_1378 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1379) n_row_1379
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1380) n_row_1380 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1381) n_row_1381 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1382) n_row_1382 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1383) n_row_1383
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1384) n_row_1384 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1385) n_row_1385 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1386) n_row_1386 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1387) n_row_1387
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1388) n_row_1388 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1389) n_row_1389 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1390) n_row_1390 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1391) n_row_1391
    (allFrom_zero (fun j => nGrid.row evalE j) 1392)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
