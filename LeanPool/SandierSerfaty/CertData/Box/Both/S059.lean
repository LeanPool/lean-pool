/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S059.Rows1416To1427
public import LeanPool.SandierSerfaty.CertData.Box.Both.S059.Rows1428To1439

/-!
# Outer and negative-part certificate block for rows 1416–1439

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1416 : allFrom (fun j => oGrid.row evalE j) 1416 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1416) o_row_1416 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1417) o_row_1417 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1418) o_row_1418 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1419) o_row_1419
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1420) o_row_1420 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1421) o_row_1421 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1422) o_row_1422 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1423) o_row_1423
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1424) o_row_1424 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1425) o_row_1425 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1426) o_row_1426 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1427) o_row_1427
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1428) o_row_1428 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1429) o_row_1429 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1430) o_row_1430 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1431) o_row_1431
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1432) o_row_1432 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1433) o_row_1433 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1434) o_row_1434 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1435) o_row_1435
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1436) o_row_1436 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1437) o_row_1437 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1438) o_row_1438 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1439) o_row_1439
    (allFrom_zero (fun j => oGrid.row evalE j) 1440)))))))))))))))))))))))))

theorem n_blk_1416 : allFrom (fun j => nGrid.row evalE j) 1416 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1416) n_row_1416 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1417) n_row_1417 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1418) n_row_1418 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1419) n_row_1419
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1420) n_row_1420 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1421) n_row_1421 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1422) n_row_1422 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1423) n_row_1423
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1424) n_row_1424 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1425) n_row_1425 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1426) n_row_1426 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1427) n_row_1427
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1428) n_row_1428 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1429) n_row_1429 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1430) n_row_1430 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1431) n_row_1431
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1432) n_row_1432 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1433) n_row_1433 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1434) n_row_1434 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1435) n_row_1435
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1436) n_row_1436 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1437) n_row_1437 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1438) n_row_1438 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1439) n_row_1439
    (allFrom_zero (fun j => nGrid.row evalE j) 1440)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
