/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S052.Rows1248To1259
public import LeanPool.SandierSerfaty.CertData.Box.Both.S052.Rows1260To1271

/-!
# Outer and negative-part certificate block for rows 1248–1271

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1248 : allFrom (fun j => oGrid.row evalE j) 1248 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1248) o_row_1248 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1249) o_row_1249 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1250) o_row_1250 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1251) o_row_1251
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1252) o_row_1252 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1253) o_row_1253 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1254) o_row_1254 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1255) o_row_1255
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1256) o_row_1256 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1257) o_row_1257 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1258) o_row_1258 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1259) o_row_1259
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1260) o_row_1260 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1261) o_row_1261 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1262) o_row_1262 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1263) o_row_1263
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1264) o_row_1264 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1265) o_row_1265 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1266) o_row_1266 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1267) o_row_1267
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1268) o_row_1268 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1269) o_row_1269 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1270) o_row_1270 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1271) o_row_1271
    (allFrom_zero (fun j => oGrid.row evalE j) 1272)))))))))))))))))))))))))

theorem n_blk_1248 : allFrom (fun j => nGrid.row evalE j) 1248 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1248) n_row_1248 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1249) n_row_1249 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1250) n_row_1250 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1251) n_row_1251
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1252) n_row_1252 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1253) n_row_1253 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1254) n_row_1254 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1255) n_row_1255
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1256) n_row_1256 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1257) n_row_1257 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1258) n_row_1258 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1259) n_row_1259
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1260) n_row_1260 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1261) n_row_1261 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1262) n_row_1262 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1263) n_row_1263
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1264) n_row_1264 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1265) n_row_1265 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1266) n_row_1266 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1267) n_row_1267
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1268) n_row_1268 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1269) n_row_1269 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1270) n_row_1270 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1271) n_row_1271
    (allFrom_zero (fun j => nGrid.row evalE j) 1272)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
