/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S011.Rows264To275
public import LeanPool.SandierSerfaty.CertData.Box.Both.S011.Rows276To287

/-!
# Outer and negative-part certificate block for rows 264–287

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_264 : allFrom (fun j => oGrid.row evalE j) 264 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 264) o_row_264 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 265) o_row_265 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    266) o_row_266 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 267) o_row_267
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 268) o_row_268 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 269) o_row_269 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    270) o_row_270 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 271) o_row_271
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 272) o_row_272 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 273) o_row_273 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    274) o_row_274 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 275) o_row_275
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 276) o_row_276 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 277) o_row_277 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    278) o_row_278 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 279) o_row_279
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 280) o_row_280 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 281) o_row_281 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    282) o_row_282 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 283) o_row_283
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 284) o_row_284 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 285) o_row_285 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    286) o_row_286 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 287) o_row_287
    (allFrom_zero (fun j => oGrid.row evalE j) 288)))))))))))))))))))))))))

theorem n_blk_264 : allFrom (fun j => nGrid.row evalE j) 264 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 264) n_row_264 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 265) n_row_265 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    266) n_row_266 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 267) n_row_267
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 268) n_row_268 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 269) n_row_269 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    270) n_row_270 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 271) n_row_271
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 272) n_row_272 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 273) n_row_273 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    274) n_row_274 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 275) n_row_275
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 276) n_row_276 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 277) n_row_277 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    278) n_row_278 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 279) n_row_279
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 280) n_row_280 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 281) n_row_281 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    282) n_row_282 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 283) n_row_283
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 284) n_row_284 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 285) n_row_285 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    286) n_row_286 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 287) n_row_287
    (allFrom_zero (fun j => nGrid.row evalE j) 288)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
