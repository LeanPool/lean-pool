/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S020.Rows480To491
public import LeanPool.SandierSerfaty.CertData.Box.Both.S020.Rows492To503

/-!
# Outer and negative-part certificate block for rows 480–503

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_480 : allFrom (fun j => oGrid.row evalE j) 480 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 480) o_row_480 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 481) o_row_481 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    482) o_row_482 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 483) o_row_483
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 484) o_row_484 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 485) o_row_485 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    486) o_row_486 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 487) o_row_487
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 488) o_row_488 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 489) o_row_489 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    490) o_row_490 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 491) o_row_491
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 492) o_row_492 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 493) o_row_493 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    494) o_row_494 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 495) o_row_495
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 496) o_row_496 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 497) o_row_497 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    498) o_row_498 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 499) o_row_499
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 500) o_row_500 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 501) o_row_501 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    502) o_row_502 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 503) o_row_503
    (allFrom_zero (fun j => oGrid.row evalE j) 504)))))))))))))))))))))))))

theorem n_blk_480 : allFrom (fun j => nGrid.row evalE j) 480 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 480) n_row_480 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 481) n_row_481 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    482) n_row_482 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 483) n_row_483
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 484) n_row_484 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 485) n_row_485 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    486) n_row_486 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 487) n_row_487
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 488) n_row_488 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 489) n_row_489 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    490) n_row_490 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 491) n_row_491
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 492) n_row_492 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 493) n_row_493 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    494) n_row_494 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 495) n_row_495
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 496) n_row_496 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 497) n_row_497 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    498) n_row_498 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 499) n_row_499
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 500) n_row_500 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 501) n_row_501 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    502) n_row_502 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 503) n_row_503
    (allFrom_zero (fun j => nGrid.row evalE j) 504)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
