/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S006.Rows144To155
public import LeanPool.SandierSerfaty.CertData.Box.Both.S006.Rows156To167

/-!
# Outer and negative-part certificate block for rows 144–167

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_144 : allFrom (fun j => oGrid.row evalE j) 144 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 144) o_row_144 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 145) o_row_145 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    146) o_row_146 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 147) o_row_147
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 148) o_row_148 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 149) o_row_149 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    150) o_row_150 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 151) o_row_151
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 152) o_row_152 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 153) o_row_153 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    154) o_row_154 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 155) o_row_155
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 156) o_row_156 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 157) o_row_157 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    158) o_row_158 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 159) o_row_159
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 160) o_row_160 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 161) o_row_161 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    162) o_row_162 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 163) o_row_163
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 164) o_row_164 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 165) o_row_165 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    166) o_row_166 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 167) o_row_167
    (allFrom_zero (fun j => oGrid.row evalE j) 168)))))))))))))))))))))))))

theorem n_blk_144 : allFrom (fun j => nGrid.row evalE j) 144 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 144) n_row_144 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 145) n_row_145 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    146) n_row_146 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 147) n_row_147
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 148) n_row_148 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 149) n_row_149 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    150) n_row_150 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 151) n_row_151
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 152) n_row_152 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 153) n_row_153 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    154) n_row_154 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 155) n_row_155
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 156) n_row_156 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 157) n_row_157 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    158) n_row_158 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 159) n_row_159
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 160) n_row_160 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 161) n_row_161 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    162) n_row_162 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 163) n_row_163
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 164) n_row_164 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 165) n_row_165 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    166) n_row_166 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 167) n_row_167
    (allFrom_zero (fun j => nGrid.row evalE j) 168)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
