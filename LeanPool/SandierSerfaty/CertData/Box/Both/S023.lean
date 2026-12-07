/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S023.Rows552To563
public import LeanPool.SandierSerfaty.CertData.Box.Both.S023.Rows564To575

/-!
# Outer and negative-part certificate block for rows 552–575

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_552 : allFrom (fun j => oGrid.row evalE j) 552 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 552) o_row_552 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 553) o_row_553 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    554) o_row_554 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 555) o_row_555
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 556) o_row_556 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 557) o_row_557 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    558) o_row_558 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 559) o_row_559
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 560) o_row_560 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 561) o_row_561 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    562) o_row_562 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 563) o_row_563
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 564) o_row_564 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 565) o_row_565 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    566) o_row_566 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 567) o_row_567
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 568) o_row_568 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 569) o_row_569 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    570) o_row_570 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 571) o_row_571
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 572) o_row_572 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 573) o_row_573 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    574) o_row_574 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 575) o_row_575
    (allFrom_zero (fun j => oGrid.row evalE j) 576)))))))))))))))))))))))))

theorem n_blk_552 : allFrom (fun j => nGrid.row evalE j) 552 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 552) n_row_552 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 553) n_row_553 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    554) n_row_554 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 555) n_row_555
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 556) n_row_556 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 557) n_row_557 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    558) n_row_558 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 559) n_row_559
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 560) n_row_560 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 561) n_row_561 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    562) n_row_562 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 563) n_row_563
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 564) n_row_564 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 565) n_row_565 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    566) n_row_566 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 567) n_row_567
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 568) n_row_568 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 569) n_row_569 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    570) n_row_570 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 571) n_row_571
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 572) n_row_572 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 573) n_row_573 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    574) n_row_574 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 575) n_row_575
    (allFrom_zero (fun j => nGrid.row evalE j) 576)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
