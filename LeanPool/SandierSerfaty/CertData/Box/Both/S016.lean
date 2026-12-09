/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S016.Rows384To395
public import LeanPool.SandierSerfaty.CertData.Box.Both.S016.Rows396To407

/-!
# Outer and negative-part certificate block for rows 384–407

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_384 : allFrom (fun j => oGrid.row evalE j) 384 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 384) o_row_384 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 385) o_row_385 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    386) o_row_386 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 387) o_row_387
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 388) o_row_388 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 389) o_row_389 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    390) o_row_390 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 391) o_row_391
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 392) o_row_392 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 393) o_row_393 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    394) o_row_394 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 395) o_row_395
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 396) o_row_396 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 397) o_row_397 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    398) o_row_398 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 399) o_row_399
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 400) o_row_400 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 401) o_row_401 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    402) o_row_402 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 403) o_row_403
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 404) o_row_404 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 405) o_row_405 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    406) o_row_406 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 407) o_row_407
    (allFrom_zero (fun j => oGrid.row evalE j) 408)))))))))))))))))))))))))

theorem n_blk_384 : allFrom (fun j => nGrid.row evalE j) 384 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 384) n_row_384 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 385) n_row_385 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    386) n_row_386 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 387) n_row_387
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 388) n_row_388 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 389) n_row_389 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    390) n_row_390 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 391) n_row_391
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 392) n_row_392 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 393) n_row_393 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    394) n_row_394 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 395) n_row_395
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 396) n_row_396 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 397) n_row_397 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    398) n_row_398 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 399) n_row_399
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 400) n_row_400 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 401) n_row_401 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    402) n_row_402 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 403) n_row_403
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 404) n_row_404 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 405) n_row_405 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    406) n_row_406 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 407) n_row_407
    (allFrom_zero (fun j => nGrid.row evalE j) 408)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
