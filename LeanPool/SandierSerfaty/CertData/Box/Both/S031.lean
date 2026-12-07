/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S031.Rows744To755
public import LeanPool.SandierSerfaty.CertData.Box.Both.S031.Rows756To767

/-!
# Outer and negative-part certificate block for rows 744–767

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_744 : allFrom (fun j => oGrid.row evalE j) 744 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 744) o_row_744 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 745) o_row_745 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    746) o_row_746 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 747) o_row_747
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 748) o_row_748 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 749) o_row_749 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    750) o_row_750 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 751) o_row_751
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 752) o_row_752 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 753) o_row_753 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    754) o_row_754 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 755) o_row_755
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 756) o_row_756 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 757) o_row_757 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    758) o_row_758 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 759) o_row_759
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 760) o_row_760 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 761) o_row_761 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    762) o_row_762 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 763) o_row_763
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 764) o_row_764 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 765) o_row_765 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    766) o_row_766 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 767) o_row_767
    (allFrom_zero (fun j => oGrid.row evalE j) 768)))))))))))))))))))))))))

theorem n_blk_744 : allFrom (fun j => nGrid.row evalE j) 744 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 744) n_row_744 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 745) n_row_745 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    746) n_row_746 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 747) n_row_747
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 748) n_row_748 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 749) n_row_749 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    750) n_row_750 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 751) n_row_751
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 752) n_row_752 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 753) n_row_753 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    754) n_row_754 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 755) n_row_755
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 756) n_row_756 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 757) n_row_757 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    758) n_row_758 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 759) n_row_759
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 760) n_row_760 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 761) n_row_761 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    762) n_row_762 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 763) n_row_763
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 764) n_row_764 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 765) n_row_765 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    766) n_row_766 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 767) n_row_767
    (allFrom_zero (fun j => nGrid.row evalE j) 768)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
