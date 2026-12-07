/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S009.Rows216To227
public import LeanPool.SandierSerfaty.CertData.Box.Both.S009.Rows228To239

/-!
# Outer and negative-part certificate block for rows 216–239

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_216 : allFrom (fun j => oGrid.row evalE j) 216 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 216) o_row_216 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 217) o_row_217 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    218) o_row_218 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 219) o_row_219
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 220) o_row_220 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 221) o_row_221 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    222) o_row_222 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 223) o_row_223
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 224) o_row_224 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 225) o_row_225 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    226) o_row_226 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 227) o_row_227
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 228) o_row_228 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 229) o_row_229 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    230) o_row_230 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 231) o_row_231
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 232) o_row_232 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 233) o_row_233 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    234) o_row_234 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 235) o_row_235
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 236) o_row_236 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 237) o_row_237 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    238) o_row_238 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 239) o_row_239
    (allFrom_zero (fun j => oGrid.row evalE j) 240)))))))))))))))))))))))))

theorem n_blk_216 : allFrom (fun j => nGrid.row evalE j) 216 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 216) n_row_216 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 217) n_row_217 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    218) n_row_218 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 219) n_row_219
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 220) n_row_220 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 221) n_row_221 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    222) n_row_222 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 223) n_row_223
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 224) n_row_224 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 225) n_row_225 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    226) n_row_226 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 227) n_row_227
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 228) n_row_228 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 229) n_row_229 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    230) n_row_230 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 231) n_row_231
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 232) n_row_232 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 233) n_row_233 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    234) n_row_234 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 235) n_row_235
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 236) n_row_236 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 237) n_row_237 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    238) n_row_238 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 239) n_row_239
    (allFrom_zero (fun j => nGrid.row evalE j) 240)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
