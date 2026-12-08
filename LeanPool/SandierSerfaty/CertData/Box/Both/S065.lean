/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S065.Rows1560To1571
public import LeanPool.SandierSerfaty.CertData.Box.Both.S065.Rows1572To1583

/-!
# Outer and negative-part certificate block for rows 1560–1583

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1560 : allFrom (fun j => oGrid.row evalE j) 1560 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1560) o_row_1560 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1561) o_row_1561 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1562) o_row_1562 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1563) o_row_1563
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1564) o_row_1564 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1565) o_row_1565 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1566) o_row_1566 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1567) o_row_1567
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1568) o_row_1568 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1569) o_row_1569 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1570) o_row_1570 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1571) o_row_1571
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1572) o_row_1572 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1573) o_row_1573 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1574) o_row_1574 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1575) o_row_1575
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1576) o_row_1576 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1577) o_row_1577 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1578) o_row_1578 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1579) o_row_1579
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1580) o_row_1580 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1581) o_row_1581 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1582) o_row_1582 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1583) o_row_1583
    (allFrom_zero (fun j => oGrid.row evalE j) 1584)))))))))))))))))))))))))

theorem n_blk_1560 : allFrom (fun j => nGrid.row evalE j) 1560 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1560) n_row_1560 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1561) n_row_1561 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1562) n_row_1562 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1563) n_row_1563
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1564) n_row_1564 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1565) n_row_1565 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1566) n_row_1566 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1567) n_row_1567
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1568) n_row_1568 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1569) n_row_1569 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1570) n_row_1570 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1571) n_row_1571
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1572) n_row_1572 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1573) n_row_1573 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1574) n_row_1574 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1575) n_row_1575
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1576) n_row_1576 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1577) n_row_1577 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1578) n_row_1578 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1579) n_row_1579
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1580) n_row_1580 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1581) n_row_1581 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1582) n_row_1582 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1583) n_row_1583
    (allFrom_zero (fun j => nGrid.row evalE j) 1584)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
