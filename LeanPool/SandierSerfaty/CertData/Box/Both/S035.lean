/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S035.Rows840To851
public import LeanPool.SandierSerfaty.CertData.Box.Both.S035.Rows852To863

/-!
# Outer and negative-part certificate block for rows 840–863

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_840 : allFrom (fun j => oGrid.row evalE j) 840 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 840) o_row_840 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 841) o_row_841 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    842) o_row_842 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 843) o_row_843
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 844) o_row_844 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 845) o_row_845 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    846) o_row_846 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 847) o_row_847
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 848) o_row_848 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 849) o_row_849 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    850) o_row_850 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 851) o_row_851
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 852) o_row_852 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 853) o_row_853 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    854) o_row_854 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 855) o_row_855
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 856) o_row_856 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 857) o_row_857 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    858) o_row_858 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 859) o_row_859
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 860) o_row_860 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 861) o_row_861 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    862) o_row_862 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 863) o_row_863
    (allFrom_zero (fun j => oGrid.row evalE j) 864)))))))))))))))))))))))))

theorem n_blk_840 : allFrom (fun j => nGrid.row evalE j) 840 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 840) n_row_840 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 841) n_row_841 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    842) n_row_842 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 843) n_row_843
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 844) n_row_844 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 845) n_row_845 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    846) n_row_846 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 847) n_row_847
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 848) n_row_848 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 849) n_row_849 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    850) n_row_850 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 851) n_row_851
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 852) n_row_852 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 853) n_row_853 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    854) n_row_854 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 855) n_row_855
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 856) n_row_856 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 857) n_row_857 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    858) n_row_858 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 859) n_row_859
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 860) n_row_860 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 861) n_row_861 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    862) n_row_862 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 863) n_row_863
    (allFrom_zero (fun j => nGrid.row evalE j) 864)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
