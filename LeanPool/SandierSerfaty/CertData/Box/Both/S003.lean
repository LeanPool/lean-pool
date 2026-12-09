/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S003.Rows72To83
public import LeanPool.SandierSerfaty.CertData.Box.Both.S003.Rows84To95

/-!
# Outer and negative-part certificate block for rows 72–95

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_72 : allFrom (fun j => oGrid.row evalE j) 72 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 72) o_row_72 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 73) o_row_73 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 74)
    o_row_74 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 75) o_row_75 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 76) o_row_76 (allFrom_cons (f := fun j => oGrid.row evalE j)
    (a := 77) o_row_77 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 78) o_row_78
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 79) o_row_79 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 80) o_row_80 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 81)
    o_row_81 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 82) o_row_82 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 83) o_row_83 (allFrom_cons (f := fun j => oGrid.row evalE j)
    (a := 84) o_row_84 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 85) o_row_85
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 86) o_row_86 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 87) o_row_87 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 88)
    o_row_88 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 89) o_row_89 (allFrom_cons (f :=
    fun j => oGrid.row evalE j) (a := 90) o_row_90 (allFrom_cons (f := fun j => oGrid.row evalE j)
    (a := 91) o_row_91 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 92) o_row_92
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 93) o_row_93 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 94) o_row_94 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 95)
    o_row_95 (allFrom_zero (fun j => oGrid.row evalE j) 96)))))))))))))))))))))))))

theorem n_blk_72 : allFrom (fun j => nGrid.row evalE j) 72 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 72) n_row_72 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 73) n_row_73 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 74)
    n_row_74 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 75) n_row_75 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 76) n_row_76 (allFrom_cons (f := fun j => nGrid.row evalE j)
    (a := 77) n_row_77 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 78) n_row_78
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 79) n_row_79 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 80) n_row_80 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 81)
    n_row_81 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 82) n_row_82 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 83) n_row_83 (allFrom_cons (f := fun j => nGrid.row evalE j)
    (a := 84) n_row_84 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 85) n_row_85
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 86) n_row_86 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 87) n_row_87 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 88)
    n_row_88 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 89) n_row_89 (allFrom_cons (f :=
    fun j => nGrid.row evalE j) (a := 90) n_row_90 (allFrom_cons (f := fun j => nGrid.row evalE j)
    (a := 91) n_row_91 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 92) n_row_92
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 93) n_row_93 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 94) n_row_94 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 95)
    n_row_95 (allFrom_zero (fun j => nGrid.row evalE j) 96)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
