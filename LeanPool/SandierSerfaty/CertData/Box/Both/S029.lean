/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S029.Rows696To707
public import LeanPool.SandierSerfaty.CertData.Box.Both.S029.Rows708To719

/-!
# Outer and negative-part certificate block for rows 696–719

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_696 : allFrom (fun j => oGrid.row evalE j) 696 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 696) o_row_696 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 697) o_row_697 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    698) o_row_698 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 699) o_row_699
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 700) o_row_700 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 701) o_row_701 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    702) o_row_702 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 703) o_row_703
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 704) o_row_704 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 705) o_row_705 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    706) o_row_706 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 707) o_row_707
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 708) o_row_708 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 709) o_row_709 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    710) o_row_710 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 711) o_row_711
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 712) o_row_712 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 713) o_row_713 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    714) o_row_714 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 715) o_row_715
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 716) o_row_716 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 717) o_row_717 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    718) o_row_718 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 719) o_row_719
    (allFrom_zero (fun j => oGrid.row evalE j) 720)))))))))))))))))))))))))

theorem n_blk_696 : allFrom (fun j => nGrid.row evalE j) 696 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 696) n_row_696 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 697) n_row_697 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    698) n_row_698 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 699) n_row_699
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 700) n_row_700 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 701) n_row_701 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    702) n_row_702 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 703) n_row_703
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 704) n_row_704 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 705) n_row_705 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    706) n_row_706 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 707) n_row_707
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 708) n_row_708 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 709) n_row_709 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    710) n_row_710 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 711) n_row_711
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 712) n_row_712 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 713) n_row_713 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    714) n_row_714 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 715) n_row_715
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 716) n_row_716 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 717) n_row_717 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    718) n_row_718 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 719) n_row_719
    (allFrom_zero (fun j => nGrid.row evalE j) 720)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
