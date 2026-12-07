/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S062.Rows1488To1499
public import LeanPool.SandierSerfaty.CertData.Box.Both.S062.Rows1500To1511

/-!
# Outer and negative-part certificate block for rows 1488–1511

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1488 : allFrom (fun j => oGrid.row evalE j) 1488 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1488) o_row_1488 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1489) o_row_1489 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1490) o_row_1490 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1491) o_row_1491
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1492) o_row_1492 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1493) o_row_1493 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1494) o_row_1494 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1495) o_row_1495
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1496) o_row_1496 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1497) o_row_1497 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1498) o_row_1498 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1499) o_row_1499
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1500) o_row_1500 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1501) o_row_1501 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1502) o_row_1502 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1503) o_row_1503
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1504) o_row_1504 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1505) o_row_1505 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1506) o_row_1506 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1507) o_row_1507
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1508) o_row_1508 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1509) o_row_1509 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1510) o_row_1510 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1511) o_row_1511
    (allFrom_zero (fun j => oGrid.row evalE j) 1512)))))))))))))))))))))))))

theorem n_blk_1488 : allFrom (fun j => nGrid.row evalE j) 1488 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1488) n_row_1488 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1489) n_row_1489 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1490) n_row_1490 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1491) n_row_1491
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1492) n_row_1492 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1493) n_row_1493 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1494) n_row_1494 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1495) n_row_1495
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1496) n_row_1496 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1497) n_row_1497 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1498) n_row_1498 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1499) n_row_1499
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1500) n_row_1500 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1501) n_row_1501 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1502) n_row_1502 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1503) n_row_1503
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1504) n_row_1504 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1505) n_row_1505 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1506) n_row_1506 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1507) n_row_1507
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1508) n_row_1508 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1509) n_row_1509 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1510) n_row_1510 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1511) n_row_1511
    (allFrom_zero (fun j => nGrid.row evalE j) 1512)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
