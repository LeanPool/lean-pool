/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S061.Rows1464To1475
public import LeanPool.SandierSerfaty.CertData.Box.Both.S061.Rows1476To1487

/-!
# Outer and negative-part certificate block for rows 1464–1487

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1464 : allFrom (fun j => oGrid.row evalE j) 1464 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1464) o_row_1464 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1465) o_row_1465 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1466) o_row_1466 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1467) o_row_1467
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1468) o_row_1468 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1469) o_row_1469 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1470) o_row_1470 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1471) o_row_1471
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1472) o_row_1472 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1473) o_row_1473 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1474) o_row_1474 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1475) o_row_1475
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1476) o_row_1476 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1477) o_row_1477 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1478) o_row_1478 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1479) o_row_1479
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1480) o_row_1480 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1481) o_row_1481 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1482) o_row_1482 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1483) o_row_1483
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1484) o_row_1484 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1485) o_row_1485 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1486) o_row_1486 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1487) o_row_1487
    (allFrom_zero (fun j => oGrid.row evalE j) 1488)))))))))))))))))))))))))

theorem n_blk_1464 : allFrom (fun j => nGrid.row evalE j) 1464 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1464) n_row_1464 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1465) n_row_1465 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1466) n_row_1466 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1467) n_row_1467
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1468) n_row_1468 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1469) n_row_1469 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1470) n_row_1470 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1471) n_row_1471
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1472) n_row_1472 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1473) n_row_1473 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1474) n_row_1474 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1475) n_row_1475
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1476) n_row_1476 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1477) n_row_1477 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1478) n_row_1478 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1479) n_row_1479
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1480) n_row_1480 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1481) n_row_1481 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1482) n_row_1482 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1483) n_row_1483
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1484) n_row_1484 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1485) n_row_1485 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1486) n_row_1486 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1487) n_row_1487
    (allFrom_zero (fun j => nGrid.row evalE j) 1488)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
