/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S069.Rows1656To1667
public import LeanPool.SandierSerfaty.CertData.Box.Both.S069.Rows1668To1679

/-!
# Outer and negative-part certificate block for rows 1656–1679

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1656 : allFrom (fun j => oGrid.row evalE j) 1656 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1656) o_row_1656 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1657) o_row_1657 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1658) o_row_1658 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1659) o_row_1659
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1660) o_row_1660 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1661) o_row_1661 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1662) o_row_1662 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1663) o_row_1663
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1664) o_row_1664 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1665) o_row_1665 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1666) o_row_1666 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1667) o_row_1667
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1668) o_row_1668 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1669) o_row_1669 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1670) o_row_1670 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1671) o_row_1671
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1672) o_row_1672 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1673) o_row_1673 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1674) o_row_1674 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1675) o_row_1675
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1676) o_row_1676 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1677) o_row_1677 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1678) o_row_1678 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1679) o_row_1679
    (allFrom_zero (fun j => oGrid.row evalE j) 1680)))))))))))))))))))))))))

theorem n_blk_1656 : allFrom (fun j => nGrid.row evalE j) 1656 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1656) n_row_1656 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1657) n_row_1657 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1658) n_row_1658 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1659) n_row_1659
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1660) n_row_1660 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1661) n_row_1661 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1662) n_row_1662 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1663) n_row_1663
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1664) n_row_1664 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1665) n_row_1665 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1666) n_row_1666 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1667) n_row_1667
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1668) n_row_1668 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1669) n_row_1669 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1670) n_row_1670 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1671) n_row_1671
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1672) n_row_1672 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1673) n_row_1673 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1674) n_row_1674 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1675) n_row_1675
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1676) n_row_1676 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1677) n_row_1677 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1678) n_row_1678 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1679) n_row_1679
    (allFrom_zero (fun j => nGrid.row evalE j) 1680)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
