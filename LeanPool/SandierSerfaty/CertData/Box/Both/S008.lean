/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S008.Rows192To203
public import LeanPool.SandierSerfaty.CertData.Box.Both.S008.Rows204To215

/-!
# Outer and negative-part certificate block for rows 192–215

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_192 : allFrom (fun j => oGrid.row evalE j) 192 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 192) o_row_192 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 193) o_row_193 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    194) o_row_194 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 195) o_row_195
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 196) o_row_196 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 197) o_row_197 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    198) o_row_198 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 199) o_row_199
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 200) o_row_200 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 201) o_row_201 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    202) o_row_202 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 203) o_row_203
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 204) o_row_204 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 205) o_row_205 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    206) o_row_206 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 207) o_row_207
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 208) o_row_208 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 209) o_row_209 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    210) o_row_210 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 211) o_row_211
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 212) o_row_212 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 213) o_row_213 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    214) o_row_214 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 215) o_row_215
    (allFrom_zero (fun j => oGrid.row evalE j) 216)))))))))))))))))))))))))

theorem n_blk_192 : allFrom (fun j => nGrid.row evalE j) 192 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 192) n_row_192 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 193) n_row_193 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    194) n_row_194 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 195) n_row_195
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 196) n_row_196 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 197) n_row_197 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    198) n_row_198 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 199) n_row_199
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 200) n_row_200 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 201) n_row_201 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    202) n_row_202 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 203) n_row_203
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 204) n_row_204 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 205) n_row_205 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    206) n_row_206 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 207) n_row_207
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 208) n_row_208 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 209) n_row_209 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    210) n_row_210 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 211) n_row_211
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 212) n_row_212 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 213) n_row_213 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    214) n_row_214 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 215) n_row_215
    (allFrom_zero (fun j => nGrid.row evalE j) 216)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
