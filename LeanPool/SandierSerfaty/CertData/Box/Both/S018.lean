/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S018.Rows432To443
public import LeanPool.SandierSerfaty.CertData.Box.Both.S018.Rows444To455

/-!
# Outer and negative-part certificate block for rows 432–455

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_432 : allFrom (fun j => oGrid.row evalE j) 432 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 432) o_row_432 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 433) o_row_433 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    434) o_row_434 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 435) o_row_435
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 436) o_row_436 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 437) o_row_437 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    438) o_row_438 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 439) o_row_439
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 440) o_row_440 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 441) o_row_441 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    442) o_row_442 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 443) o_row_443
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 444) o_row_444 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 445) o_row_445 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    446) o_row_446 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 447) o_row_447
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 448) o_row_448 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 449) o_row_449 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    450) o_row_450 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 451) o_row_451
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 452) o_row_452 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 453) o_row_453 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    454) o_row_454 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 455) o_row_455
    (allFrom_zero (fun j => oGrid.row evalE j) 456)))))))))))))))))))))))))

theorem n_blk_432 : allFrom (fun j => nGrid.row evalE j) 432 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 432) n_row_432 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 433) n_row_433 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    434) n_row_434 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 435) n_row_435
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 436) n_row_436 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 437) n_row_437 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    438) n_row_438 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 439) n_row_439
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 440) n_row_440 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 441) n_row_441 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    442) n_row_442 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 443) n_row_443
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 444) n_row_444 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 445) n_row_445 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    446) n_row_446 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 447) n_row_447
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 448) n_row_448 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 449) n_row_449 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    450) n_row_450 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 451) n_row_451
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 452) n_row_452 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 453) n_row_453 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    454) n_row_454 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 455) n_row_455
    (allFrom_zero (fun j => nGrid.row evalE j) 456)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
