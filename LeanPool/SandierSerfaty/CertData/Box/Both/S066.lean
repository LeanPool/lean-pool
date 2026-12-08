/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S066.Rows1584To1595
public import LeanPool.SandierSerfaty.CertData.Box.Both.S066.Rows1596To1607

/-!
# Outer and negative-part certificate block for rows 1584–1607

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1584 : allFrom (fun j => oGrid.row evalE j) 1584 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1584) o_row_1584 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1585) o_row_1585 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1586) o_row_1586 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1587) o_row_1587
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1588) o_row_1588 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1589) o_row_1589 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1590) o_row_1590 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1591) o_row_1591
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1592) o_row_1592 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1593) o_row_1593 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1594) o_row_1594 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1595) o_row_1595
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1596) o_row_1596 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1597) o_row_1597 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1598) o_row_1598 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1599) o_row_1599
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1600) o_row_1600 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1601) o_row_1601 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1602) o_row_1602 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1603) o_row_1603
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1604) o_row_1604 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1605) o_row_1605 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1606) o_row_1606 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1607) o_row_1607
    (allFrom_zero (fun j => oGrid.row evalE j) 1608)))))))))))))))))))))))))

theorem n_blk_1584 : allFrom (fun j => nGrid.row evalE j) 1584 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1584) n_row_1584 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1585) n_row_1585 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1586) n_row_1586 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1587) n_row_1587
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1588) n_row_1588 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1589) n_row_1589 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1590) n_row_1590 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1591) n_row_1591
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1592) n_row_1592 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1593) n_row_1593 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1594) n_row_1594 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1595) n_row_1595
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1596) n_row_1596 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1597) n_row_1597 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1598) n_row_1598 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1599) n_row_1599
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1600) n_row_1600 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1601) n_row_1601 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1602) n_row_1602 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1603) n_row_1603
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1604) n_row_1604 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1605) n_row_1605 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1606) n_row_1606 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1607) n_row_1607
    (allFrom_zero (fun j => nGrid.row evalE j) 1608)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
