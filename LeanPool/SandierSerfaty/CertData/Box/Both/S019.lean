/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S019.Rows456To467
public import LeanPool.SandierSerfaty.CertData.Box.Both.S019.Rows468To479

/-!
# Outer and negative-part certificate block for rows 456–479

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_456 : allFrom (fun j => oGrid.row evalE j) 456 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 456) o_row_456 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 457) o_row_457 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    458) o_row_458 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 459) o_row_459
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 460) o_row_460 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 461) o_row_461 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    462) o_row_462 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 463) o_row_463
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 464) o_row_464 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 465) o_row_465 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    466) o_row_466 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 467) o_row_467
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 468) o_row_468 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 469) o_row_469 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    470) o_row_470 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 471) o_row_471
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 472) o_row_472 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 473) o_row_473 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    474) o_row_474 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 475) o_row_475
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 476) o_row_476 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 477) o_row_477 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    478) o_row_478 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 479) o_row_479
    (allFrom_zero (fun j => oGrid.row evalE j) 480)))))))))))))))))))))))))

theorem n_blk_456 : allFrom (fun j => nGrid.row evalE j) 456 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 456) n_row_456 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 457) n_row_457 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    458) n_row_458 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 459) n_row_459
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 460) n_row_460 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 461) n_row_461 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    462) n_row_462 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 463) n_row_463
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 464) n_row_464 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 465) n_row_465 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    466) n_row_466 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 467) n_row_467
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 468) n_row_468 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 469) n_row_469 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    470) n_row_470 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 471) n_row_471
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 472) n_row_472 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 473) n_row_473 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    474) n_row_474 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 475) n_row_475
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 476) n_row_476 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 477) n_row_477 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    478) n_row_478 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 479) n_row_479
    (allFrom_zero (fun j => nGrid.row evalE j) 480)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
