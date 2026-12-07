/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S034.Rows816To827
public import LeanPool.SandierSerfaty.CertData.Box.Both.S034.Rows828To839

/-!
# Outer and negative-part certificate block for rows 816–839

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_816 : allFrom (fun j => oGrid.row evalE j) 816 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 816) o_row_816 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 817) o_row_817 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    818) o_row_818 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 819) o_row_819
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 820) o_row_820 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 821) o_row_821 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    822) o_row_822 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 823) o_row_823
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 824) o_row_824 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 825) o_row_825 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    826) o_row_826 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 827) o_row_827
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 828) o_row_828 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 829) o_row_829 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    830) o_row_830 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 831) o_row_831
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 832) o_row_832 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 833) o_row_833 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    834) o_row_834 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 835) o_row_835
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 836) o_row_836 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 837) o_row_837 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    838) o_row_838 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 839) o_row_839
    (allFrom_zero (fun j => oGrid.row evalE j) 840)))))))))))))))))))))))))

theorem n_blk_816 : allFrom (fun j => nGrid.row evalE j) 816 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 816) n_row_816 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 817) n_row_817 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    818) n_row_818 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 819) n_row_819
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 820) n_row_820 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 821) n_row_821 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    822) n_row_822 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 823) n_row_823
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 824) n_row_824 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 825) n_row_825 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    826) n_row_826 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 827) n_row_827
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 828) n_row_828 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 829) n_row_829 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    830) n_row_830 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 831) n_row_831
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 832) n_row_832 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 833) n_row_833 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    834) n_row_834 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 835) n_row_835
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 836) n_row_836 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 837) n_row_837 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    838) n_row_838 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 839) n_row_839
    (allFrom_zero (fun j => nGrid.row evalE j) 840)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
