/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S004.Rows96To107
public import LeanPool.SandierSerfaty.CertData.Box.Both.S004.Rows108To119

/-!
# Outer and negative-part certificate block for rows 96–119

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_96 : allFrom (fun j => oGrid.row evalE j) 96 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 96) o_row_96 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 97) o_row_97 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 98)
    o_row_98 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 99) o_row_99 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 100) o_row_100 (allFrom_cons (f := fun j => oGrid.row evalE j)
    (a := 101) o_row_101 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 102) o_row_102
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 103) o_row_103 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 104) o_row_104 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    105) o_row_105 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 106) o_row_106
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 107) o_row_107 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 108) o_row_108 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    109) o_row_109 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 110) o_row_110
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 111) o_row_111 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 112) o_row_112 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    113) o_row_113 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 114) o_row_114
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 115) o_row_115 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 116) o_row_116 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    117) o_row_117 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 118) o_row_118
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 119) o_row_119 (allFrom_zero (fun j =>
    oGrid.row evalE j) 120)))))))))))))))))))))))))

theorem n_blk_96 : allFrom (fun j => nGrid.row evalE j) 96 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 96) n_row_96 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 97) n_row_97 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 98)
    n_row_98 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 99) n_row_99 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 100) n_row_100 (allFrom_cons (f := fun j => nGrid.row evalE j)
    (a := 101) n_row_101 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 102) n_row_102
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 103) n_row_103 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 104) n_row_104 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    105) n_row_105 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 106) n_row_106
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 107) n_row_107 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 108) n_row_108 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    109) n_row_109 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 110) n_row_110
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 111) n_row_111 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 112) n_row_112 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    113) n_row_113 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 114) n_row_114
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 115) n_row_115 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 116) n_row_116 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    117) n_row_117 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 118) n_row_118
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 119) n_row_119 (allFrom_zero (fun j =>
    nGrid.row evalE j) 120)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
