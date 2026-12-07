/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S063.Rows1512To1523
public import LeanPool.SandierSerfaty.CertData.Box.Both.S063.Rows1524To1535

/-!
# Outer and negative-part certificate block for rows 1512–1535

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1512 : allFrom (fun j => oGrid.row evalE j) 1512 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1512) o_row_1512 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1513) o_row_1513 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1514) o_row_1514 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1515) o_row_1515
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1516) o_row_1516 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1517) o_row_1517 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1518) o_row_1518 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1519) o_row_1519
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1520) o_row_1520 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1521) o_row_1521 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1522) o_row_1522 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1523) o_row_1523
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1524) o_row_1524 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1525) o_row_1525 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1526) o_row_1526 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1527) o_row_1527
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1528) o_row_1528 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1529) o_row_1529 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1530) o_row_1530 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1531) o_row_1531
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1532) o_row_1532 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1533) o_row_1533 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1534) o_row_1534 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1535) o_row_1535
    (allFrom_zero (fun j => oGrid.row evalE j) 1536)))))))))))))))))))))))))

theorem n_blk_1512 : allFrom (fun j => nGrid.row evalE j) 1512 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1512) n_row_1512 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1513) n_row_1513 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1514) n_row_1514 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1515) n_row_1515
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1516) n_row_1516 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1517) n_row_1517 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1518) n_row_1518 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1519) n_row_1519
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1520) n_row_1520 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1521) n_row_1521 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1522) n_row_1522 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1523) n_row_1523
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1524) n_row_1524 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1525) n_row_1525 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1526) n_row_1526 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1527) n_row_1527
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1528) n_row_1528 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1529) n_row_1529 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1530) n_row_1530 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1531) n_row_1531
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1532) n_row_1532 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1533) n_row_1533 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1534) n_row_1534 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1535) n_row_1535
    (allFrom_zero (fun j => nGrid.row evalE j) 1536)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
