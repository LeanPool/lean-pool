/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S028.Rows672To683
public import LeanPool.SandierSerfaty.CertData.Box.Both.S028.Rows684To695

/-!
# Outer and negative-part certificate block for rows 672–695

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_672 : allFrom (fun j => oGrid.row evalE j) 672 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 672) o_row_672 (allFrom_cons (f := fun j =>
    oGrid.row evalE j) (a := 673) o_row_673 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    674) o_row_674 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 675) o_row_675
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 676) o_row_676 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 677) o_row_677 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    678) o_row_678 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 679) o_row_679
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 680) o_row_680 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 681) o_row_681 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    682) o_row_682 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 683) o_row_683
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 684) o_row_684 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 685) o_row_685 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    686) o_row_686 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 687) o_row_687
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 688) o_row_688 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 689) o_row_689 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    690) o_row_690 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 691) o_row_691
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 692) o_row_692 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 693) o_row_693 (allFrom_cons (f := fun j => oGrid.row evalE j) (a :=
    694) o_row_694 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 695) o_row_695
    (allFrom_zero (fun j => oGrid.row evalE j) 696)))))))))))))))))))))))))

theorem n_blk_672 : allFrom (fun j => nGrid.row evalE j) 672 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 672) n_row_672 (allFrom_cons (f := fun j =>
    nGrid.row evalE j) (a := 673) n_row_673 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    674) n_row_674 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 675) n_row_675
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 676) n_row_676 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 677) n_row_677 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    678) n_row_678 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 679) n_row_679
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 680) n_row_680 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 681) n_row_681 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    682) n_row_682 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 683) n_row_683
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 684) n_row_684 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 685) n_row_685 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    686) n_row_686 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 687) n_row_687
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 688) n_row_688 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 689) n_row_689 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    690) n_row_690 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 691) n_row_691
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 692) n_row_692 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 693) n_row_693 (allFrom_cons (f := fun j => nGrid.row evalE j) (a :=
    694) n_row_694 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 695) n_row_695
    (allFrom_zero (fun j => nGrid.row evalE j) 696)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
