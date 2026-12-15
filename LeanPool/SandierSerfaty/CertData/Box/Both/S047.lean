/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S047.Rows1128To1139
public import LeanPool.SandierSerfaty.CertData.Box.Both.S047.Rows1140To1151

/-!
# Outer and negative-part certificate block for rows 1128–1151

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1128 : allFrom (fun j => oGrid.row evalE j) 1128 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1128) o_row_1128 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1129) o_row_1129 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1130) o_row_1130 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1131) o_row_1131
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1132) o_row_1132 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1133) o_row_1133 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1134) o_row_1134 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1135) o_row_1135
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1136) o_row_1136 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1137) o_row_1137 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1138) o_row_1138 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1139) o_row_1139
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1140) o_row_1140 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1141) o_row_1141 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1142) o_row_1142 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1143) o_row_1143
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1144) o_row_1144 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1145) o_row_1145 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1146) o_row_1146 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1147) o_row_1147
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1148) o_row_1148 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1149) o_row_1149 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1150) o_row_1150 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1151) o_row_1151
    (allFrom_zero (fun j => oGrid.row evalE j) 1152)))))))))))))))))))))))))

theorem n_blk_1128 : allFrom (fun j => nGrid.row evalE j) 1128 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1128) n_row_1128 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1129) n_row_1129 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1130) n_row_1130 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1131) n_row_1131
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1132) n_row_1132 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1133) n_row_1133 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1134) n_row_1134 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1135) n_row_1135
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1136) n_row_1136 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1137) n_row_1137 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1138) n_row_1138 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1139) n_row_1139
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1140) n_row_1140 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1141) n_row_1141 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1142) n_row_1142 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1143) n_row_1143
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1144) n_row_1144 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1145) n_row_1145 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1146) n_row_1146 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1147) n_row_1147
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1148) n_row_1148 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1149) n_row_1149 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1150) n_row_1150 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1151) n_row_1151
    (allFrom_zero (fun j => nGrid.row evalE j) 1152)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
