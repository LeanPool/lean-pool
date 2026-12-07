/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S067.Rows1608To1619
public import LeanPool.SandierSerfaty.CertData.Box.Both.S067.Rows1620To1631

/-!
# Outer and negative-part certificate block for rows 1608–1631

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1608 : allFrom (fun j => oGrid.row evalE j) 1608 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1608) o_row_1608 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1609) o_row_1609 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1610) o_row_1610 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1611) o_row_1611
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1612) o_row_1612 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1613) o_row_1613 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1614) o_row_1614 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1615) o_row_1615
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1616) o_row_1616 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1617) o_row_1617 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1618) o_row_1618 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1619) o_row_1619
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1620) o_row_1620 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1621) o_row_1621 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1622) o_row_1622 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1623) o_row_1623
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1624) o_row_1624 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1625) o_row_1625 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1626) o_row_1626 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1627) o_row_1627
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1628) o_row_1628 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1629) o_row_1629 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1630) o_row_1630 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1631) o_row_1631
    (allFrom_zero (fun j => oGrid.row evalE j) 1632)))))))))))))))))))))))))

theorem n_blk_1608 : allFrom (fun j => nGrid.row evalE j) 1608 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1608) n_row_1608 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1609) n_row_1609 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1610) n_row_1610 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1611) n_row_1611
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1612) n_row_1612 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1613) n_row_1613 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1614) n_row_1614 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1615) n_row_1615
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1616) n_row_1616 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1617) n_row_1617 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1618) n_row_1618 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1619) n_row_1619
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1620) n_row_1620 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1621) n_row_1621 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1622) n_row_1622 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1623) n_row_1623
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1624) n_row_1624 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1625) n_row_1625 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1626) n_row_1626 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1627) n_row_1627
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1628) n_row_1628 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1629) n_row_1629 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1630) n_row_1630 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1631) n_row_1631
    (allFrom_zero (fun j => nGrid.row evalE j) 1632)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
