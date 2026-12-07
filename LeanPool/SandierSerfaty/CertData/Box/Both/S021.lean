/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S021.Rows504To515
public import LeanPool.SandierSerfaty.CertData.Box.Both.S021.Rows516To527

/-!
# Outer and negative-part certificate block for rows 504–527

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_504 : allFrom (fun j => oGrid.row evalE j) 504 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 504) o_row_504 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 505) o_row_505 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    506) o_row_506 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 507) o_row_507
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 508) o_row_508 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 509) o_row_509 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    510) o_row_510 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 511) o_row_511
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 512) o_row_512 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 513) o_row_513 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    514) o_row_514 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 515) o_row_515
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 516) o_row_516 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 517) o_row_517 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    518) o_row_518 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 519) o_row_519
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 520) o_row_520 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 521) o_row_521 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    522) o_row_522 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 523) o_row_523
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 524) o_row_524 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 525) o_row_525 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    526) o_row_526 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 527) o_row_527
    (allFrom_zero (fun j => oGrid.row evalE j) 528)))))))))))))))))))))))))

theorem n_blk_504 : allFrom (fun j => nGrid.row evalE j) 504 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 504) n_row_504 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 505) n_row_505 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    506) n_row_506 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 507) n_row_507
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 508) n_row_508 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 509) n_row_509 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    510) n_row_510 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 511) n_row_511
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 512) n_row_512 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 513) n_row_513 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    514) n_row_514 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 515) n_row_515
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 516) n_row_516 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 517) n_row_517 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    518) n_row_518 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 519) n_row_519
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 520) n_row_520 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 521) n_row_521 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    522) n_row_522 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 523) n_row_523
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 524) n_row_524 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 525) n_row_525 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    526) n_row_526 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 527) n_row_527
    (allFrom_zero (fun j => nGrid.row evalE j) 528)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
