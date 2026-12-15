/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S010.Rows240To251
public import LeanPool.SandierSerfaty.CertData.Box.Both.S010.Rows252To263

/-!
# Outer and negative-part certificate block for rows 240–263

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_240 : allFrom (fun j => oGrid.row evalE j) 240 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 240) o_row_240 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 241) o_row_241 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    242) o_row_242 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 243) o_row_243
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 244) o_row_244 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 245) o_row_245 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    246) o_row_246 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 247) o_row_247
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 248) o_row_248 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 249) o_row_249 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    250) o_row_250 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 251) o_row_251
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 252) o_row_252 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 253) o_row_253 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    254) o_row_254 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 255) o_row_255
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 256) o_row_256 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 257) o_row_257 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    258) o_row_258 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 259) o_row_259
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 260) o_row_260 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 261) o_row_261 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    262) o_row_262 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 263) o_row_263
    (allFrom_zero (fun j => oGrid.row evalE j) 264)))))))))))))))))))))))))

theorem n_blk_240 : allFrom (fun j => nGrid.row evalE j) 240 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 240) n_row_240 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 241) n_row_241 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    242) n_row_242 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 243) n_row_243
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 244) n_row_244 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 245) n_row_245 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    246) n_row_246 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 247) n_row_247
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 248) n_row_248 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 249) n_row_249 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    250) n_row_250 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 251) n_row_251
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 252) n_row_252 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 253) n_row_253 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    254) n_row_254 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 255) n_row_255
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 256) n_row_256 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 257) n_row_257 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    258) n_row_258 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 259) n_row_259
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 260) n_row_260 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 261) n_row_261 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    262) n_row_262 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 263) n_row_263
    (allFrom_zero (fun j => nGrid.row evalE j) 264)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
