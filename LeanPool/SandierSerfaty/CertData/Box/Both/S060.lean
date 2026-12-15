/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S060.Rows1440To1451
public import LeanPool.SandierSerfaty.CertData.Box.Both.S060.Rows1452To1463

/-!
# Outer and negative-part certificate block for rows 1440–1463

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1440 : allFrom (fun j => oGrid.row evalE j) 1440 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1440) o_row_1440 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1441) o_row_1441 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1442) o_row_1442 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1443) o_row_1443
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1444) o_row_1444 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1445) o_row_1445 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1446) o_row_1446 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1447) o_row_1447
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1448) o_row_1448 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1449) o_row_1449 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1450) o_row_1450 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1451) o_row_1451
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1452) o_row_1452 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1453) o_row_1453 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1454) o_row_1454 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1455) o_row_1455
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1456) o_row_1456 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1457) o_row_1457 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1458) o_row_1458 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1459) o_row_1459
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1460) o_row_1460 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1461) o_row_1461 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1462) o_row_1462 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1463) o_row_1463
    (allFrom_zero (fun j => oGrid.row evalE j) 1464)))))))))))))))))))))))))

theorem n_blk_1440 : allFrom (fun j => nGrid.row evalE j) 1440 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1440) n_row_1440 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1441) n_row_1441 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1442) n_row_1442 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1443) n_row_1443
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1444) n_row_1444 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1445) n_row_1445 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1446) n_row_1446 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1447) n_row_1447
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1448) n_row_1448 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1449) n_row_1449 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1450) n_row_1450 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1451) n_row_1451
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1452) n_row_1452 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1453) n_row_1453 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1454) n_row_1454 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1455) n_row_1455
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1456) n_row_1456 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1457) n_row_1457 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1458) n_row_1458 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1459) n_row_1459
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1460) n_row_1460 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1461) n_row_1461 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1462) n_row_1462 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1463) n_row_1463
    (allFrom_zero (fun j => nGrid.row evalE j) 1464)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
