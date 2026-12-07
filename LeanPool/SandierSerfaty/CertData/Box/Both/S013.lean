/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S013.Rows312To323
public import LeanPool.SandierSerfaty.CertData.Box.Both.S013.Rows324To335

/-!
# Outer and negative-part certificate block for rows 312–335

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_312 : allFrom (fun j => oGrid.row evalE j) 312 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 312) o_row_312 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 313) o_row_313 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    314) o_row_314 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 315) o_row_315
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 316) o_row_316 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 317) o_row_317 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    318) o_row_318 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 319) o_row_319
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 320) o_row_320 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 321) o_row_321 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    322) o_row_322 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 323) o_row_323
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 324) o_row_324 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 325) o_row_325 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    326) o_row_326 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 327) o_row_327
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 328) o_row_328 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 329) o_row_329 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    330) o_row_330 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 331) o_row_331
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 332) o_row_332 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 333) o_row_333 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    334) o_row_334 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 335) o_row_335
    (allFrom_zero (fun j => oGrid.row evalE j) 336)))))))))))))))))))))))))

theorem n_blk_312 : allFrom (fun j => nGrid.row evalE j) 312 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 312) n_row_312 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 313) n_row_313 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    314) n_row_314 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 315) n_row_315
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 316) n_row_316 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 317) n_row_317 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    318) n_row_318 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 319) n_row_319
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 320) n_row_320 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 321) n_row_321 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    322) n_row_322 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 323) n_row_323
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 324) n_row_324 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 325) n_row_325 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    326) n_row_326 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 327) n_row_327
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 328) n_row_328 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 329) n_row_329 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    330) n_row_330 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 331) n_row_331
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 332) n_row_332 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 333) n_row_333 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    334) n_row_334 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 335) n_row_335
    (allFrom_zero (fun j => nGrid.row evalE j) 336)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
