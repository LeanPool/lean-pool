/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S030.Rows720To731
public import LeanPool.SandierSerfaty.CertData.Box.Both.S030.Rows732To743

/-!
# Outer and negative-part certificate block for rows 720–743

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_720 : allFrom (fun j => oGrid.row evalE j) 720 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 720) o_row_720 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 721) o_row_721 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    722) o_row_722 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 723) o_row_723
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 724) o_row_724 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 725) o_row_725 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    726) o_row_726 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 727) o_row_727
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 728) o_row_728 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 729) o_row_729 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    730) o_row_730 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 731) o_row_731
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 732) o_row_732 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 733) o_row_733 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    734) o_row_734 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 735) o_row_735
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 736) o_row_736 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 737) o_row_737 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    738) o_row_738 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 739) o_row_739
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 740) o_row_740 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 741) o_row_741 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    742) o_row_742 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 743) o_row_743
    (allFrom_zero (fun j => oGrid.row evalE j) 744)))))))))))))))))))))))))

theorem n_blk_720 : allFrom (fun j => nGrid.row evalE j) 720 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 720) n_row_720 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 721) n_row_721 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    722) n_row_722 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 723) n_row_723
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 724) n_row_724 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 725) n_row_725 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    726) n_row_726 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 727) n_row_727
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 728) n_row_728 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 729) n_row_729 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    730) n_row_730 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 731) n_row_731
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 732) n_row_732 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 733) n_row_733 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    734) n_row_734 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 735) n_row_735
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 736) n_row_736 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 737) n_row_737 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    738) n_row_738 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 739) n_row_739
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 740) n_row_740 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 741) n_row_741 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    742) n_row_742 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 743) n_row_743
    (allFrom_zero (fun j => nGrid.row evalE j) 744)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
