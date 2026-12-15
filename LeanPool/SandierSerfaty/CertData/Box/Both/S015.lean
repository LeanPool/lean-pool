/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S015.Rows360To371
public import LeanPool.SandierSerfaty.CertData.Box.Both.S015.Rows372To383

/-!
# Outer and negative-part certificate block for rows 360–383

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_360 : allFrom (fun j => oGrid.row evalE j) 360 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 360) o_row_360 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 361) o_row_361 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    362) o_row_362 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 363) o_row_363
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 364) o_row_364 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 365) o_row_365 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    366) o_row_366 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 367) o_row_367
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 368) o_row_368 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 369) o_row_369 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    370) o_row_370 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 371) o_row_371
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 372) o_row_372 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 373) o_row_373 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    374) o_row_374 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 375) o_row_375
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 376) o_row_376 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 377) o_row_377 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    378) o_row_378 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 379) o_row_379
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 380) o_row_380 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 381) o_row_381 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    382) o_row_382 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 383) o_row_383
    (allFrom_zero (fun j => oGrid.row evalE j) 384)))))))))))))))))))))))))

theorem n_blk_360 : allFrom (fun j => nGrid.row evalE j) 360 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 360) n_row_360 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 361) n_row_361 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    362) n_row_362 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 363) n_row_363
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 364) n_row_364 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 365) n_row_365 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    366) n_row_366 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 367) n_row_367
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 368) n_row_368 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 369) n_row_369 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    370) n_row_370 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 371) n_row_371
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 372) n_row_372 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 373) n_row_373 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    374) n_row_374 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 375) n_row_375
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 376) n_row_376 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 377) n_row_377 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    378) n_row_378 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 379) n_row_379
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 380) n_row_380 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 381) n_row_381 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    382) n_row_382 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 383) n_row_383
    (allFrom_zero (fun j => nGrid.row evalE j) 384)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
