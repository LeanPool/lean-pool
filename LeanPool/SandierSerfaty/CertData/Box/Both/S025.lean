/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S025.Rows600To611
public import LeanPool.SandierSerfaty.CertData.Box.Both.S025.Rows612To623

/-!
# Outer and negative-part certificate block for rows 600–623

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_600 : allFrom (fun j => oGrid.row evalE j) 600 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 600) o_row_600 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 601) o_row_601 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    602) o_row_602 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 603) o_row_603
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 604) o_row_604 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 605) o_row_605 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    606) o_row_606 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 607) o_row_607
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 608) o_row_608 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 609) o_row_609 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    610) o_row_610 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 611) o_row_611
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 612) o_row_612 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 613) o_row_613 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    614) o_row_614 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 615) o_row_615
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 616) o_row_616 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 617) o_row_617 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    618) o_row_618 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 619) o_row_619
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 620) o_row_620 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 621) o_row_621 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    622) o_row_622 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 623) o_row_623
    (allFrom_zero (fun j => oGrid.row evalE j) 624)))))))))))))))))))))))))

theorem n_blk_600 : allFrom (fun j => nGrid.row evalE j) 600 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 600) n_row_600 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 601) n_row_601 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    602) n_row_602 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 603) n_row_603
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 604) n_row_604 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 605) n_row_605 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    606) n_row_606 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 607) n_row_607
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 608) n_row_608 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 609) n_row_609 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    610) n_row_610 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 611) n_row_611
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 612) n_row_612 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 613) n_row_613 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    614) n_row_614 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 615) n_row_615
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 616) n_row_616 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 617) n_row_617 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    618) n_row_618 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 619) n_row_619
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 620) n_row_620 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 621) n_row_621 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    622) n_row_622 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 623) n_row_623
    (allFrom_zero (fun j => nGrid.row evalE j) 624)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
