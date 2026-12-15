/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S042.Rows1008To1019
public import LeanPool.SandierSerfaty.CertData.Box.Both.S042.Rows1020To1031

/-!
# Outer and negative-part certificate block for rows 1008–1031

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1008 : allFrom (fun j => oGrid.row evalE j) 1008 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1008) o_row_1008 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1009) o_row_1009 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1010) o_row_1010 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1011) o_row_1011
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1012) o_row_1012 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1013) o_row_1013 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1014) o_row_1014 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1015) o_row_1015
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1016) o_row_1016 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1017) o_row_1017 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1018) o_row_1018 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1019) o_row_1019
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1020) o_row_1020 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1021) o_row_1021 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1022) o_row_1022 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1023) o_row_1023
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1024) o_row_1024 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1025) o_row_1025 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1026) o_row_1026 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1027) o_row_1027
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1028) o_row_1028 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1029) o_row_1029 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1030) o_row_1030 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1031) o_row_1031
    (allFrom_zero (fun j => oGrid.row evalE j) 1032)))))))))))))))))))))))))

theorem n_blk_1008 : allFrom (fun j => nGrid.row evalE j) 1008 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1008) n_row_1008 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1009) n_row_1009 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1010) n_row_1010 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1011) n_row_1011
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1012) n_row_1012 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1013) n_row_1013 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1014) n_row_1014 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1015) n_row_1015
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1016) n_row_1016 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1017) n_row_1017 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1018) n_row_1018 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1019) n_row_1019
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1020) n_row_1020 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1021) n_row_1021 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1022) n_row_1022 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1023) n_row_1023
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1024) n_row_1024 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1025) n_row_1025 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1026) n_row_1026 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1027) n_row_1027
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1028) n_row_1028 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1029) n_row_1029 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1030) n_row_1030 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1031) n_row_1031
    (allFrom_zero (fun j => nGrid.row evalE j) 1032)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
