/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S068.Rows1632To1643
public import LeanPool.SandierSerfaty.CertData.Box.Both.S068.Rows1644To1655

/-!
# Outer and negative-part certificate block for rows 1632–1655

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1632 : allFrom (fun j => oGrid.row evalE j) 1632 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1632) o_row_1632 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1633) o_row_1633 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1634) o_row_1634 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1635) o_row_1635
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1636) o_row_1636 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1637) o_row_1637 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1638) o_row_1638 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1639) o_row_1639
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1640) o_row_1640 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1641) o_row_1641 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1642) o_row_1642 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1643) o_row_1643
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1644) o_row_1644 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1645) o_row_1645 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1646) o_row_1646 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1647) o_row_1647
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1648) o_row_1648 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1649) o_row_1649 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1650) o_row_1650 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1651) o_row_1651
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1652) o_row_1652 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1653) o_row_1653 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1654) o_row_1654 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1655) o_row_1655
    (allFrom_zero (fun j => oGrid.row evalE j) 1656)))))))))))))))))))))))))

theorem n_blk_1632 : allFrom (fun j => nGrid.row evalE j) 1632 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1632) n_row_1632 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1633) n_row_1633 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1634) n_row_1634 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1635) n_row_1635
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1636) n_row_1636 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1637) n_row_1637 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1638) n_row_1638 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1639) n_row_1639
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1640) n_row_1640 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1641) n_row_1641 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1642) n_row_1642 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1643) n_row_1643
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1644) n_row_1644 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1645) n_row_1645 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1646) n_row_1646 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1647) n_row_1647
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1648) n_row_1648 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1649) n_row_1649 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1650) n_row_1650 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1651) n_row_1651
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1652) n_row_1652 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1653) n_row_1653 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1654) n_row_1654 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1655) n_row_1655
    (allFrom_zero (fun j => nGrid.row evalE j) 1656)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
