/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S005.Rows120To131
public import LeanPool.SandierSerfaty.CertData.Box.Both.S005.Rows132To143

/-!
# Outer and negative-part certificate block for rows 120–143

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_120 : allFrom (fun j => oGrid.row evalE j) 120 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 120) o_row_120 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 121) o_row_121 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    122) o_row_122 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 123) o_row_123
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 124) o_row_124 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 125) o_row_125 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    126) o_row_126 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 127) o_row_127
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 128) o_row_128 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 129) o_row_129 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    130) o_row_130 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 131) o_row_131
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 132) o_row_132 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 133) o_row_133 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    134) o_row_134 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 135) o_row_135
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 136) o_row_136 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 137) o_row_137 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    138) o_row_138 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 139) o_row_139
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 140) o_row_140 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 141) o_row_141 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    142) o_row_142 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 143) o_row_143
    (allFrom_zero (fun j => oGrid.row evalE j) 144)))))))))))))))))))))))))

theorem n_blk_120 : allFrom (fun j => nGrid.row evalE j) 120 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 120) n_row_120 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 121) n_row_121 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    122) n_row_122 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 123) n_row_123
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 124) n_row_124 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 125) n_row_125 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    126) n_row_126 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 127) n_row_127
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 128) n_row_128 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 129) n_row_129 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    130) n_row_130 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 131) n_row_131
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 132) n_row_132 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 133) n_row_133 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    134) n_row_134 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 135) n_row_135
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 136) n_row_136 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 137) n_row_137 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    138) n_row_138 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 139) n_row_139
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 140) n_row_140 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 141) n_row_141 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    142) n_row_142 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 143) n_row_143
    (allFrom_zero (fun j => nGrid.row evalE j) 144)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
