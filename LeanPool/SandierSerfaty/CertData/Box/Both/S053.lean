/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S053.Rows1272To1283
public import LeanPool.SandierSerfaty.CertData.Box.Both.S053.Rows1284To1295

/-!
# Outer and negative-part certificate block for rows 1272–1295

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1272 : allFrom (fun j => oGrid.row evalE j) 1272 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1272) o_row_1272 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1273) o_row_1273 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1274) o_row_1274 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1275) o_row_1275
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1276) o_row_1276 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1277) o_row_1277 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1278) o_row_1278 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1279) o_row_1279
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1280) o_row_1280 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1281) o_row_1281 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1282) o_row_1282 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1283) o_row_1283
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1284) o_row_1284 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1285) o_row_1285 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1286) o_row_1286 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1287) o_row_1287
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1288) o_row_1288 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1289) o_row_1289 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1290) o_row_1290 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1291) o_row_1291
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1292) o_row_1292 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1293) o_row_1293 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1294) o_row_1294 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1295) o_row_1295
    (allFrom_zero (fun j => oGrid.row evalE j) 1296)))))))))))))))))))))))))

theorem n_blk_1272 : allFrom (fun j => nGrid.row evalE j) 1272 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1272) n_row_1272 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1273) n_row_1273 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1274) n_row_1274 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1275) n_row_1275
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1276) n_row_1276 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1277) n_row_1277 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1278) n_row_1278 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1279) n_row_1279
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1280) n_row_1280 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1281) n_row_1281 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1282) n_row_1282 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1283) n_row_1283
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1284) n_row_1284 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1285) n_row_1285 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1286) n_row_1286 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1287) n_row_1287
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1288) n_row_1288 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1289) n_row_1289 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1290) n_row_1290 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1291) n_row_1291
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1292) n_row_1292 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1293) n_row_1293 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1294) n_row_1294 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1295) n_row_1295
    (allFrom_zero (fun j => nGrid.row evalE j) 1296)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
