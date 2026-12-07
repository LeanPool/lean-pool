/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S014.Rows336To347
public import LeanPool.SandierSerfaty.CertData.Box.Both.S014.Rows348To359

/-!
# Outer and negative-part certificate block for rows 336–359

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_336 : allFrom (fun j => oGrid.row evalE j) 336 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 336) o_row_336 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 337) o_row_337 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    338) o_row_338 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 339) o_row_339
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 340) o_row_340 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 341) o_row_341 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    342) o_row_342 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 343) o_row_343
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 344) o_row_344 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 345) o_row_345 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    346) o_row_346 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 347) o_row_347
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 348) o_row_348 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 349) o_row_349 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    350) o_row_350 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 351) o_row_351
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 352) o_row_352 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 353) o_row_353 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    354) o_row_354 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 355) o_row_355
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 356) o_row_356 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 357) o_row_357 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    358) o_row_358 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 359) o_row_359
    (allFrom_zero (fun j => oGrid.row evalE j) 360)))))))))))))))))))))))))

theorem n_blk_336 : allFrom (fun j => nGrid.row evalE j) 336 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 336) n_row_336 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 337) n_row_337 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    338) n_row_338 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 339) n_row_339
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 340) n_row_340 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 341) n_row_341 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    342) n_row_342 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 343) n_row_343
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 344) n_row_344 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 345) n_row_345 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    346) n_row_346 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 347) n_row_347
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 348) n_row_348 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 349) n_row_349 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    350) n_row_350 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 351) n_row_351
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 352) n_row_352 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 353) n_row_353 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    354) n_row_354 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 355) n_row_355
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 356) n_row_356 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 357) n_row_357 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    358) n_row_358 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 359) n_row_359
    (allFrom_zero (fun j => nGrid.row evalE j) 360)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
