/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S022.Rows528To539
public import LeanPool.SandierSerfaty.CertData.Box.Both.S022.Rows540To551

/-!
# Outer and negative-part certificate block for rows 528–551

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_528 : allFrom (fun j => oGrid.row evalE j) 528 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 528) o_row_528 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 529) o_row_529 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    530) o_row_530 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 531) o_row_531
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 532) o_row_532 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 533) o_row_533 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    534) o_row_534 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 535) o_row_535
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 536) o_row_536 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 537) o_row_537 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    538) o_row_538 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 539) o_row_539
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 540) o_row_540 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 541) o_row_541 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    542) o_row_542 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 543) o_row_543
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 544) o_row_544 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 545) o_row_545 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    546) o_row_546 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 547) o_row_547
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 548) o_row_548 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 549) o_row_549 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    550) o_row_550 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 551) o_row_551
    (allFrom_zero (fun j => oGrid.row evalE j) 552)))))))))))))))))))))))))

theorem n_blk_528 : allFrom (fun j => nGrid.row evalE j) 528 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 528) n_row_528 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 529) n_row_529 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    530) n_row_530 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 531) n_row_531
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 532) n_row_532 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 533) n_row_533 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    534) n_row_534 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 535) n_row_535
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 536) n_row_536 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 537) n_row_537 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    538) n_row_538 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 539) n_row_539
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 540) n_row_540 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 541) n_row_541 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    542) n_row_542 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 543) n_row_543
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 544) n_row_544 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 545) n_row_545 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    546) n_row_546 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 547) n_row_547
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 548) n_row_548 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 549) n_row_549 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    550) n_row_550 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 551) n_row_551
    (allFrom_zero (fun j => nGrid.row evalE j) 552)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
