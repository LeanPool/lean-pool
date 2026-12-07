/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S040.Rows960To971
public import LeanPool.SandierSerfaty.CertData.Box.Both.S040.Rows972To983

/-!
# Outer and negative-part certificate block for rows 960–983

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_960 : allFrom (fun j => oGrid.row evalE j) 960 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 960) o_row_960 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 961) o_row_961 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    962) o_row_962 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 963) o_row_963
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 964) o_row_964 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 965) o_row_965 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    966) o_row_966 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 967) o_row_967
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 968) o_row_968 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 969) o_row_969 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    970) o_row_970 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 971) o_row_971
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 972) o_row_972 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 973) o_row_973 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    974) o_row_974 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 975) o_row_975
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 976) o_row_976 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 977) o_row_977 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    978) o_row_978 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 979) o_row_979
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 980) o_row_980 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 981) o_row_981 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    982) o_row_982 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 983) o_row_983
    (allFrom_zero (fun j => oGrid.row evalE j) 984)))))))))))))))))))))))))

theorem n_blk_960 : allFrom (fun j => nGrid.row evalE j) 960 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 960) n_row_960 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 961) n_row_961 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    962) n_row_962 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 963) n_row_963
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 964) n_row_964 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 965) n_row_965 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    966) n_row_966 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 967) n_row_967
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 968) n_row_968 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 969) n_row_969 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    970) n_row_970 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 971) n_row_971
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 972) n_row_972 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 973) n_row_973 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    974) n_row_974 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 975) n_row_975
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 976) n_row_976 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 977) n_row_977 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    978) n_row_978 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 979) n_row_979
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 980) n_row_980 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 981) n_row_981 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    982) n_row_982 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 983) n_row_983
    (allFrom_zero (fun j => nGrid.row evalE j) 984)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
