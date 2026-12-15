/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S033.Rows792To803
public import LeanPool.SandierSerfaty.CertData.Box.Both.S033.Rows804To815

/-!
# Outer and negative-part certificate block for rows 792–815

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_792 : allFrom (fun j => oGrid.row evalE j) 792 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 792) o_row_792 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 793) o_row_793 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    794) o_row_794 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 795) o_row_795
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 796) o_row_796 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 797) o_row_797 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    798) o_row_798 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 799) o_row_799
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 800) o_row_800 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 801) o_row_801 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    802) o_row_802 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 803) o_row_803
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 804) o_row_804 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 805) o_row_805 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    806) o_row_806 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 807) o_row_807
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 808) o_row_808 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 809) o_row_809 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    810) o_row_810 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 811) o_row_811
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 812) o_row_812 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 813) o_row_813 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    814) o_row_814 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 815) o_row_815
    (allFrom_zero (fun j => oGrid.row evalE j) 816)))))))))))))))))))))))))

theorem n_blk_792 : allFrom (fun j => nGrid.row evalE j) 792 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 792) n_row_792 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 793) n_row_793 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    794) n_row_794 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 795) n_row_795
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 796) n_row_796 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 797) n_row_797 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    798) n_row_798 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 799) n_row_799
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 800) n_row_800 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 801) n_row_801 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    802) n_row_802 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 803) n_row_803
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 804) n_row_804 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 805) n_row_805 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    806) n_row_806 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 807) n_row_807
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 808) n_row_808 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 809) n_row_809 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    810) n_row_810 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 811) n_row_811
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 812) n_row_812 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 813) n_row_813 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    814) n_row_814 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 815) n_row_815
    (allFrom_zero (fun j => nGrid.row evalE j) 816)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
