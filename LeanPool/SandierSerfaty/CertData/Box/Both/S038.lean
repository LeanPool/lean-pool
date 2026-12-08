/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S038.Rows912To923
public import LeanPool.SandierSerfaty.CertData.Box.Both.S038.Rows924To935

/-!
# Outer and negative-part certificate block for rows 912–935

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_912 : allFrom (fun j => oGrid.row evalE j) 912 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 912) o_row_912 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 913) o_row_913 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    914) o_row_914 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 915) o_row_915
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 916) o_row_916 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 917) o_row_917 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    918) o_row_918 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 919) o_row_919
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 920) o_row_920 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 921) o_row_921 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    922) o_row_922 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 923) o_row_923
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 924) o_row_924 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 925) o_row_925 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    926) o_row_926 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 927) o_row_927
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 928) o_row_928 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 929) o_row_929 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    930) o_row_930 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 931) o_row_931
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 932) o_row_932 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 933) o_row_933 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    934) o_row_934 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 935) o_row_935
    (allFrom_zero (fun j => oGrid.row evalE j) 936)))))))))))))))))))))))))

theorem n_blk_912 : allFrom (fun j => nGrid.row evalE j) 912 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 912) n_row_912 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 913) n_row_913 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    914) n_row_914 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 915) n_row_915
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 916) n_row_916 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 917) n_row_917 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    918) n_row_918 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 919) n_row_919
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 920) n_row_920 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 921) n_row_921 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    922) n_row_922 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 923) n_row_923
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 924) n_row_924 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 925) n_row_925 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    926) n_row_926 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 927) n_row_927
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 928) n_row_928 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 929) n_row_929 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    930) n_row_930 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 931) n_row_931
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 932) n_row_932 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 933) n_row_933 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    934) n_row_934 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 935) n_row_935
    (allFrom_zero (fun j => nGrid.row evalE j) 936)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
