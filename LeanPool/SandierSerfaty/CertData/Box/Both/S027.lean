/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S027.Rows648To659
public import LeanPool.SandierSerfaty.CertData.Box.Both.S027.Rows660To671

/-!
# Outer and negative-part certificate block for rows 648–671

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_648 : allFrom (fun j => oGrid.row evalE j) 648 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 648) o_row_648 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 649) o_row_649 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    650) o_row_650 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 651) o_row_651
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 652) o_row_652 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 653) o_row_653 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    654) o_row_654 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 655) o_row_655
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 656) o_row_656 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 657) o_row_657 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    658) o_row_658 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 659) o_row_659
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 660) o_row_660 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 661) o_row_661 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    662) o_row_662 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 663) o_row_663
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 664) o_row_664 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 665) o_row_665 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    666) o_row_666 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 667) o_row_667
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 668) o_row_668 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 669) o_row_669 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    670) o_row_670 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 671) o_row_671
    (allFrom_zero (fun j => oGrid.row evalE j) 672)))))))))))))))))))))))))

theorem n_blk_648 : allFrom (fun j => nGrid.row evalE j) 648 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 648) n_row_648 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 649) n_row_649 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    650) n_row_650 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 651) n_row_651
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 652) n_row_652 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 653) n_row_653 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    654) n_row_654 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 655) n_row_655
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 656) n_row_656 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 657) n_row_657 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    658) n_row_658 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 659) n_row_659
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 660) n_row_660 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 661) n_row_661 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    662) n_row_662 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 663) n_row_663
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 664) n_row_664 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 665) n_row_665 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    666) n_row_666 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 667) n_row_667
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 668) n_row_668 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 669) n_row_669 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    670) n_row_670 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 671) n_row_671
    (allFrom_zero (fun j => nGrid.row evalE j) 672)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
