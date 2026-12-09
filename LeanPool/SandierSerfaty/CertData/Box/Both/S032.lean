/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S032.Rows768To779
public import LeanPool.SandierSerfaty.CertData.Box.Both.S032.Rows780To791

/-!
# Outer and negative-part certificate block for rows 768–791

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_768 : allFrom (fun j => oGrid.row evalE j) 768 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 768) o_row_768 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 769) o_row_769 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    770) o_row_770 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 771) o_row_771
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 772) o_row_772 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 773) o_row_773 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    774) o_row_774 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 775) o_row_775
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 776) o_row_776 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 777) o_row_777 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    778) o_row_778 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 779) o_row_779
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 780) o_row_780 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 781) o_row_781 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    782) o_row_782 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 783) o_row_783
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 784) o_row_784 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 785) o_row_785 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    786) o_row_786 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 787) o_row_787
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 788) o_row_788 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 789) o_row_789 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    790) o_row_790 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 791) o_row_791
    (allFrom_zero (fun j => oGrid.row evalE j) 792)))))))))))))))))))))))))

theorem n_blk_768 : allFrom (fun j => nGrid.row evalE j) 768 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 768) n_row_768 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 769) n_row_769 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    770) n_row_770 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 771) n_row_771
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 772) n_row_772 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 773) n_row_773 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    774) n_row_774 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 775) n_row_775
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 776) n_row_776 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 777) n_row_777 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    778) n_row_778 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 779) n_row_779
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 780) n_row_780 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 781) n_row_781 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    782) n_row_782 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 783) n_row_783
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 784) n_row_784 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 785) n_row_785 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    786) n_row_786 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 787) n_row_787
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 788) n_row_788 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 789) n_row_789 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    790) n_row_790 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 791) n_row_791
    (allFrom_zero (fun j => nGrid.row evalE j) 792)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
