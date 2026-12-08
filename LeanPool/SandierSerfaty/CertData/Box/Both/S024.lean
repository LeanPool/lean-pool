/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S024.Rows576To587
public import LeanPool.SandierSerfaty.CertData.Box.Both.S024.Rows588To599

/-!
# Outer and negative-part certificate block for rows 576–599

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_576 : allFrom (fun j => oGrid.row evalE j) 576 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 576) o_row_576 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 577) o_row_577 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    578) o_row_578 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 579) o_row_579
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 580) o_row_580 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 581) o_row_581 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    582) o_row_582 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 583) o_row_583
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 584) o_row_584 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 585) o_row_585 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    586) o_row_586 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 587) o_row_587
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 588) o_row_588 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 589) o_row_589 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    590) o_row_590 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 591) o_row_591
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 592) o_row_592 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 593) o_row_593 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    594) o_row_594 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 595) o_row_595
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 596) o_row_596 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 597) o_row_597 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    598) o_row_598 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 599) o_row_599
    (allFrom_zero (fun j => oGrid.row evalE j) 600)))))))))))))))))))))))))

theorem n_blk_576 : allFrom (fun j => nGrid.row evalE j) 576 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 576) n_row_576 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 577) n_row_577 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    578) n_row_578 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 579) n_row_579
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 580) n_row_580 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 581) n_row_581 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    582) n_row_582 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 583) n_row_583
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 584) n_row_584 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 585) n_row_585 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    586) n_row_586 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 587) n_row_587
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 588) n_row_588 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 589) n_row_589 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    590) n_row_590 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 591) n_row_591
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 592) n_row_592 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 593) n_row_593 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    594) n_row_594 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 595) n_row_595
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 596) n_row_596 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 597) n_row_597 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    598) n_row_598 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 599) n_row_599
    (allFrom_zero (fun j => nGrid.row evalE j) 600)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
