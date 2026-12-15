/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S037.Rows888To899
public import LeanPool.SandierSerfaty.CertData.Box.Both.S037.Rows900To911

/-!
# Outer and negative-part certificate block for rows 888–911

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_888 : allFrom (fun j => oGrid.row evalE j) 888 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 888) o_row_888 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 889) o_row_889 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    890) o_row_890 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 891) o_row_891
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 892) o_row_892 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 893) o_row_893 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    894) o_row_894 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 895) o_row_895
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 896) o_row_896 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 897) o_row_897 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    898) o_row_898 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 899) o_row_899
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 900) o_row_900 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 901) o_row_901 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    902) o_row_902 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 903) o_row_903
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 904) o_row_904 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 905) o_row_905 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    906) o_row_906 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 907) o_row_907
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 908) o_row_908 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 909) o_row_909 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    910) o_row_910 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 911) o_row_911
    (allFrom_zero (fun j => oGrid.row evalE j) 912)))))))))))))))))))))))))

theorem n_blk_888 : allFrom (fun j => nGrid.row evalE j) 888 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 888) n_row_888 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 889) n_row_889 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    890) n_row_890 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 891) n_row_891
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 892) n_row_892 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 893) n_row_893 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    894) n_row_894 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 895) n_row_895
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 896) n_row_896 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 897) n_row_897 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    898) n_row_898 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 899) n_row_899
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 900) n_row_900 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 901) n_row_901 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    902) n_row_902 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 903) n_row_903
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 904) n_row_904 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 905) n_row_905 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    906) n_row_906 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 907) n_row_907
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 908) n_row_908 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 909) n_row_909 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    910) n_row_910 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 911) n_row_911
    (allFrom_zero (fun j => nGrid.row evalE j) 912)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
