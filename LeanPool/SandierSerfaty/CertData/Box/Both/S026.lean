/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S026.Rows624To635
public import LeanPool.SandierSerfaty.CertData.Box.Both.S026.Rows636To647

/-!
# Outer and negative-part certificate block for rows 624–647

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_624 : allFrom (fun j => oGrid.row evalE j) 624 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 624) o_row_624 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 625) o_row_625 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    626) o_row_626 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 627) o_row_627
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 628) o_row_628 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 629) o_row_629 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    630) o_row_630 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 631) o_row_631
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 632) o_row_632 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 633) o_row_633 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    634) o_row_634 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 635) o_row_635
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 636) o_row_636 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 637) o_row_637 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    638) o_row_638 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 639) o_row_639
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 640) o_row_640 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 641) o_row_641 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    642) o_row_642 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 643) o_row_643
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 644) o_row_644 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 645) o_row_645 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    646) o_row_646 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 647) o_row_647
    (allFrom_zero (fun j => oGrid.row evalE j) 648)))))))))))))))))))))))))

theorem n_blk_624 : allFrom (fun j => nGrid.row evalE j) 624 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 624) n_row_624 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 625) n_row_625 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    626) n_row_626 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 627) n_row_627
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 628) n_row_628 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 629) n_row_629 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    630) n_row_630 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 631) n_row_631
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 632) n_row_632 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 633) n_row_633 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    634) n_row_634 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 635) n_row_635
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 636) n_row_636 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 637) n_row_637 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    638) n_row_638 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 639) n_row_639
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 640) n_row_640 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 641) n_row_641 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    642) n_row_642 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 643) n_row_643
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 644) n_row_644 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 645) n_row_645 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    646) n_row_646 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 647) n_row_647
    (allFrom_zero (fun j => nGrid.row evalE j) 648)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
