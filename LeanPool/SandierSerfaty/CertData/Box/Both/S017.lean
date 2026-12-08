/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S017.Rows408To419
public import LeanPool.SandierSerfaty.CertData.Box.Both.S017.Rows420To431

/-!
# Outer and negative-part certificate block for rows 408–431

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_408 : allFrom (fun j => oGrid.row evalE j) 408 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 408) o_row_408 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 409) o_row_409 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    410) o_row_410 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 411) o_row_411
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 412) o_row_412 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 413) o_row_413 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    414) o_row_414 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 415) o_row_415
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 416) o_row_416 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 417) o_row_417 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    418) o_row_418 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 419) o_row_419
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 420) o_row_420 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 421) o_row_421 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    422) o_row_422 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 423) o_row_423
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 424) o_row_424 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 425) o_row_425 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    426) o_row_426 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 427) o_row_427
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 428) o_row_428 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 429) o_row_429 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    430) o_row_430 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 431) o_row_431
    (allFrom_zero (fun j => oGrid.row evalE j) 432)))))))))))))))))))))))))

theorem n_blk_408 : allFrom (fun j => nGrid.row evalE j) 408 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 408) n_row_408 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 409) n_row_409 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    410) n_row_410 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 411) n_row_411
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 412) n_row_412 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 413) n_row_413 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    414) n_row_414 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 415) n_row_415
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 416) n_row_416 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 417) n_row_417 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    418) n_row_418 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 419) n_row_419
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 420) n_row_420 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 421) n_row_421 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    422) n_row_422 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 423) n_row_423
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 424) n_row_424 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 425) n_row_425 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    426) n_row_426 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 427) n_row_427
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 428) n_row_428 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 429) n_row_429 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    430) n_row_430 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 431) n_row_431
    (allFrom_zero (fun j => nGrid.row evalE j) 432)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
