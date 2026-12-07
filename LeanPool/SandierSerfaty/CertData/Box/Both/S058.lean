/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Box.Both.S058.Rows1392To1403
public import LeanPool.SandierSerfaty.CertData.Box.Both.S058.Rows1404To1415

/-!
# Outer and negative-part certificate block for rows 1392–1415

Combines the separately checked rows into the two block bounds.
-/

public section

namespace SandierSerfaty.CertData.Box

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Box

theorem o_blk_1392 : allFrom (fun j => oGrid.row evalE j) 1392 24 = true :=
  (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1392) o_row_1392 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1393) o_row_1393 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1394) o_row_1394 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1395) o_row_1395
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1396) o_row_1396 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1397) o_row_1397 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1398) o_row_1398 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1399) o_row_1399
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1400) o_row_1400 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1401) o_row_1401 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1402) o_row_1402 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1403) o_row_1403
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1404) o_row_1404 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1405) o_row_1405 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1406) o_row_1406 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1407) o_row_1407
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1408) o_row_1408 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1409) o_row_1409 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1410) o_row_1410 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1411) o_row_1411
    (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1412) o_row_1412 (allFrom_cons (f := fun j
    => oGrid.row evalE j) (a := 1413) o_row_1413 (allFrom_cons (f := fun j => oGrid.row evalE j) (a
    := 1414) o_row_1414 (allFrom_cons (f := fun j => oGrid.row evalE j) (a := 1415) o_row_1415
    (allFrom_zero (fun j => oGrid.row evalE j) 1416)))))))))))))))))))))))))

theorem n_blk_1392 : allFrom (fun j => nGrid.row evalE j) 1392 24 = true :=
  (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1392) n_row_1392 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1393) n_row_1393 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1394) n_row_1394 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1395) n_row_1395
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1396) n_row_1396 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1397) n_row_1397 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1398) n_row_1398 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1399) n_row_1399
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1400) n_row_1400 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1401) n_row_1401 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1402) n_row_1402 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1403) n_row_1403
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1404) n_row_1404 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1405) n_row_1405 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1406) n_row_1406 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1407) n_row_1407
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1408) n_row_1408 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1409) n_row_1409 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1410) n_row_1410 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1411) n_row_1411
    (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1412) n_row_1412 (allFrom_cons (f := fun j
    => nGrid.row evalE j) (a := 1413) n_row_1413 (allFrom_cons (f := fun j => nGrid.row evalE j) (a
    := 1414) n_row_1414 (allFrom_cons (f := fun j => nGrid.row evalE j) (a := 1415) n_row_1415
    (allFrom_zero (fun j => nGrid.row evalE j) 1416)))))))))))))))))))))))))

end SandierSerfaty.CertData.Box
