/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S039.Rows936To947
public import LeanPool.SandierSerfaty.CertData.Box.Both.S039.Rows948To959

/-!
# Outer and negative-part certificate block for rows 936–959

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_936 : allFrom (fun j => oGrid.row evalE j) 936 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 936) o_row_936 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 937) o_row_937 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    938) o_row_938 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 939) o_row_939
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 940) o_row_940 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 941) o_row_941 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    942) o_row_942 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 943) o_row_943
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 944) o_row_944 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 945) o_row_945 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    946) o_row_946 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 947) o_row_947
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 948) o_row_948 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 949) o_row_949 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    950) o_row_950 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 951) o_row_951
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 952) o_row_952 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 953) o_row_953 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    954) o_row_954 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 955) o_row_955
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 956) o_row_956 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 957) o_row_957 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    958) o_row_958 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 959) o_row_959
    (allFrom_zero (fun j => oGrid.row evalE j) 960)))))))))))))))))))))))))

theorem n_blk_936 : allFrom (fun j => nGrid.row evalE j) 936 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 936) n_row_936 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 937) n_row_937 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    938) n_row_938 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 939) n_row_939
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 940) n_row_940 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 941) n_row_941 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    942) n_row_942 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 943) n_row_943
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 944) n_row_944 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 945) n_row_945 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    946) n_row_946 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 947) n_row_947
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 948) n_row_948 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 949) n_row_949 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    950) n_row_950 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 951) n_row_951
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 952) n_row_952 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 953) n_row_953 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    954) n_row_954 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 955) n_row_955
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 956) n_row_956 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 957) n_row_957 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    958) n_row_958 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 959) n_row_959
    (allFrom_zero (fun j => nGrid.row evalE j) 960)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
