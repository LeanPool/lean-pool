/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S007.Rows168To179
public import LeanPool.SandierSerfaty.CertData.Box.Both.S007.Rows180To191

/-!
# Outer and negative-part certificate block for rows 168–191

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_168 : allFrom (fun j => oGrid.row evalE j) 168 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 168) o_row_168 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 169) o_row_169 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    170) o_row_170 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 171) o_row_171
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 172) o_row_172 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 173) o_row_173 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    174) o_row_174 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 175) o_row_175
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 176) o_row_176 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 177) o_row_177 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    178) o_row_178 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 179) o_row_179
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 180) o_row_180 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 181) o_row_181 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    182) o_row_182 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 183) o_row_183
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 184) o_row_184 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 185) o_row_185 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    186) o_row_186 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 187) o_row_187
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 188) o_row_188 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 189) o_row_189 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    190) o_row_190 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 191) o_row_191
    (allFrom_zero (fun j => oGrid.row evalE j) 192)))))))))))))))))))))))))

theorem n_blk_168 : allFrom (fun j => nGrid.row evalE j) 168 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 168) n_row_168 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 169) n_row_169 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    170) n_row_170 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 171) n_row_171
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 172) n_row_172 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 173) n_row_173 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    174) n_row_174 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 175) n_row_175
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 176) n_row_176 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 177) n_row_177 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    178) n_row_178 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 179) n_row_179
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 180) n_row_180 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 181) n_row_181 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    182) n_row_182 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 183) n_row_183
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 184) n_row_184 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 185) n_row_185 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    186) n_row_186 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 187) n_row_187
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 188) n_row_188 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 189) n_row_189 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    190) n_row_190 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 191) n_row_191
    (allFrom_zero (fun j => nGrid.row evalE j) 192)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
