/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S051.Rows1224To1235
public import LeanPool.SandierSerfaty.CertData.Box.Both.S051.Rows1236To1247

/-!
# Outer and negative-part certificate block for rows 1224–1247

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1224 : allFrom (fun j => oGrid.row evalE j) 1224 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1224) o_row_1224 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1225) o_row_1225 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1226) o_row_1226 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1227) o_row_1227
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1228) o_row_1228 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1229) o_row_1229 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1230) o_row_1230 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1231) o_row_1231
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1232) o_row_1232 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1233) o_row_1233 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1234) o_row_1234 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1235) o_row_1235
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1236) o_row_1236 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1237) o_row_1237 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1238) o_row_1238 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1239) o_row_1239
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1240) o_row_1240 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1241) o_row_1241 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1242) o_row_1242 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1243) o_row_1243
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1244) o_row_1244 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1245) o_row_1245 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1246) o_row_1246 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1247) o_row_1247
    (allFrom_zero (fun j => oGrid.row evalE j) 1248)))))))))))))))))))))))))

theorem n_blk_1224 : allFrom (fun j => nGrid.row evalE j) 1224 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1224) n_row_1224 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1225) n_row_1225 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1226) n_row_1226 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1227) n_row_1227
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1228) n_row_1228 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1229) n_row_1229 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1230) n_row_1230 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1231) n_row_1231
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1232) n_row_1232 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1233) n_row_1233 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1234) n_row_1234 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1235) n_row_1235
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1236) n_row_1236 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1237) n_row_1237 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1238) n_row_1238 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1239) n_row_1239
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1240) n_row_1240 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1241) n_row_1241 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1242) n_row_1242 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1243) n_row_1243
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1244) n_row_1244 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1245) n_row_1245 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1246) n_row_1246 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1247) n_row_1247
    (allFrom_zero (fun j => nGrid.row evalE j) 1248)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
