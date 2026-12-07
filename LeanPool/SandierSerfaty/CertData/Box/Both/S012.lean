/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S012.Rows288To299
public import LeanPool.SandierSerfaty.CertData.Box.Both.S012.Rows300To311

/-!
# Outer and negative-part certificate block for rows 288–311

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_288 : allFrom (fun j => oGrid.row evalE j) 288 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 288) o_row_288 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 289) o_row_289 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    290) o_row_290 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 291) o_row_291
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 292) o_row_292 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 293) o_row_293 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    294) o_row_294 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 295) o_row_295
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 296) o_row_296 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 297) o_row_297 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    298) o_row_298 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 299) o_row_299
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 300) o_row_300 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 301) o_row_301 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    302) o_row_302 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 303) o_row_303
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 304) o_row_304 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 305) o_row_305 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    306) o_row_306 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 307) o_row_307
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 308) o_row_308 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 309) o_row_309 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    310) o_row_310 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 311) o_row_311
    (allFrom_zero (fun j => oGrid.row evalE j) 312)))))))))))))))))))))))))

theorem n_blk_288 : allFrom (fun j => nGrid.row evalE j) 288 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 288) n_row_288 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 289) n_row_289 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    290) n_row_290 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 291) n_row_291
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 292) n_row_292 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 293) n_row_293 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    294) n_row_294 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 295) n_row_295
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 296) n_row_296 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 297) n_row_297 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    298) n_row_298 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 299) n_row_299
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 300) n_row_300 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 301) n_row_301 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    302) n_row_302 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 303) n_row_303
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 304) n_row_304 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 305) n_row_305 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    306) n_row_306 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 307) n_row_307
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 308) n_row_308 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 309) n_row_309 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    310) n_row_310 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 311) n_row_311
    (allFrom_zero (fun j => nGrid.row evalE j) 312)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
