/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S064.Rows1536To1547
public import LeanPool.SandierSerfaty.CertData.Box.Both.S064.Rows1548To1559

/-!
# Outer and negative-part certificate block for rows 1536–1559

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1536 : allFrom (fun j => oGrid.row evalE j) 1536 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1536) o_row_1536 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1537) o_row_1537 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1538) o_row_1538 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1539) o_row_1539
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1540) o_row_1540 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1541) o_row_1541 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1542) o_row_1542 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1543) o_row_1543
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1544) o_row_1544 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1545) o_row_1545 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1546) o_row_1546 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1547) o_row_1547
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1548) o_row_1548 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1549) o_row_1549 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1550) o_row_1550 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1551) o_row_1551
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1552) o_row_1552 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1553) o_row_1553 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1554) o_row_1554 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1555) o_row_1555
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1556) o_row_1556 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1557) o_row_1557 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1558) o_row_1558 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1559) o_row_1559
    (allFrom_zero (fun j => oGrid.row evalE j) 1560)))))))))))))))))))))))))

theorem n_blk_1536 : allFrom (fun j => nGrid.row evalE j) 1536 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1536) n_row_1536 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1537) n_row_1537 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1538) n_row_1538 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1539) n_row_1539
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1540) n_row_1540 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1541) n_row_1541 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1542) n_row_1542 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1543) n_row_1543
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1544) n_row_1544 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1545) n_row_1545 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1546) n_row_1546 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1547) n_row_1547
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1548) n_row_1548 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1549) n_row_1549 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1550) n_row_1550 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1551) n_row_1551
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1552) n_row_1552 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1553) n_row_1553 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1554) n_row_1554 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1555) n_row_1555
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1556) n_row_1556 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1557) n_row_1557 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1558) n_row_1558 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1559) n_row_1559
    (allFrom_zero (fun j => nGrid.row evalE j) 1560)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
