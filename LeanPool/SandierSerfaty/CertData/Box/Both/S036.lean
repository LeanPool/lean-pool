/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S036.Rows864To875
public import LeanPool.SandierSerfaty.CertData.Box.Both.S036.Rows876To887

/-!
# Outer and negative-part certificate block for rows 864–887

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_864 : allFrom (fun j => oGrid.row evalE j) 864 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 864) o_row_864 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 865) o_row_865 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    866) o_row_866 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 867) o_row_867
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 868) o_row_868 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 869) o_row_869 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    870) o_row_870 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 871) o_row_871
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 872) o_row_872 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 873) o_row_873 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    874) o_row_874 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 875) o_row_875
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 876) o_row_876 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 877) o_row_877 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    878) o_row_878 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 879) o_row_879
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 880) o_row_880 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 881) o_row_881 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    882) o_row_882 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 883) o_row_883
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 884) o_row_884 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 885) o_row_885 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    886) o_row_886 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 887) o_row_887
    (allFrom_zero (fun j => oGrid.row evalE j) 888)))))))))))))))))))))))))

theorem n_blk_864 : allFrom (fun j => nGrid.row evalE j) 864 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 864) n_row_864 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 865) n_row_865 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    866) n_row_866 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 867) n_row_867
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 868) n_row_868 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 869) n_row_869 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    870) n_row_870 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 871) n_row_871
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 872) n_row_872 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 873) n_row_873 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    874) n_row_874 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 875) n_row_875
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 876) n_row_876 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 877) n_row_877 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    878) n_row_878 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 879) n_row_879
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 880) n_row_880 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 881) n_row_881 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    882) n_row_882 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 883) n_row_883
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 884) n_row_884 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 885) n_row_885 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    886) n_row_886 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 887) n_row_887
    (allFrom_zero (fun j => nGrid.row evalE j) 888)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
