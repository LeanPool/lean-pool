/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Rows
public import LeanPool.FactorComparisons.Vertices
public import LeanPool.FactorComparisons.Systems

/-!
# Block certificates for base 4

The regular blocks index rows of Base4.rows. For the final two levels each row carries a
partition at width 4 followed by one at width one. The kernel checks coverage and distinct
labels.
-/

@[expose] public section

namespace MarkerExact.Cases4
open Data Bitmap

/-- Transfer row 0 starts from this block of 1 node. -/
def b0 : Block := [v69]

/-- Transfer row 1 starts from this block of 37 nodes. -/
def b1 : Block :=
  [v6, v10, v11, v12, v13, v14, v17, v22, v24, v32, v33, v35, v36, v37, v38, v39, v40, v41,
    v42, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61]

/-- Transfer row 2 starts from this block of 2 nodes. -/
def b2 : Block := [v23, v25]

/-- Transfer row 3 starts from this block of 1 node. -/
def b3 : Block := [v21]

/-- Transfer row 4 starts from this block of 1 node. -/
def b4 : Block := [v20]

/-- Transfer row 5 starts from this block of 2 nodes. -/
def b5 : Block := [v18, v19]

/-- Transfer row 6 starts from this block of 1 node. -/
def b6 : Block := [v8]

/-- Transfer row 7 starts from this block of 1 node. -/
def b7 : Block := [v4]

/-- Transfer row 8 starts from this block of 2 nodes. -/
def b8 : Block := [v3, v7]

/-- Transfer row 9 starts from this block of 2 nodes. -/
def b9 : Block := [v15, v16]

/-- Transfer row 10 starts from this block of 9 nodes. -/
def b10 : Block := [v28, v29, v62, v63, v64, v65, v66, v67, v68]

/-- Transfer row 11 starts from this block of 1 node. -/
def b11 : Block := [v31]

/-- Transfer row 12 starts from this block of 1 node. -/
def b12 : Block := [v30]

/-- Transfer row 13 starts from this block of 1 node. -/
def b13 : Block := [v27]

/-- Transfer row 14 starts from this block of 1 node. -/
def b14 : Block := [v1]

/-- Transfer row 15 starts from this block of 1 node. -/
def b15 : Block := [v5]

/-- Transfer row 16 starts from this block of 1 node. -/
def b16 : Block := [v26]

/-- Transfer row 17 starts from this block of 41 nodes. -/
def b17 : Block :=
  [v2, v6, v9, v10, v11, v12, v13, v14, v17, v22, v24, v32, v33, v34, v35, v36, v37, v38, v39,
    v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57,
    v58, v59, v60, v61]

/-- Transfer row 18 starts from this block of 1 node. -/
def b18 : Block := [v0]

/-- Transfer row 19 starts from this block of 1 node. -/
def b19 : Block := [v23]

/-- Transfer row 20 starts from this block of 1 node. -/
def b20 : Block := [v18]

/-- Transfer row 21 starts from this block of 35 nodes. -/
def b21 : Block :=
  [v2, v6, v9, v10, v11, v12, v13, v14, v17, v22, v24, v32, v33, v34, v35, v36, v37, v38, v39,
    v41, v43, v44, v45, v46, v47, v48, v49, v51, v52, v54, v55, v56, v57, v58, v60]

/-- Transfer row 22 starts from this block of 1 node. -/
def b22 : Block := [v3]

/-- Transfer row 23 starts from this block of 1 node. -/
def b23 : Block := [v15]

/-- Transfer row 24 starts from this block of 2 nodes. -/
def b24 : Block := [v0, v26]

/-- Additional block of 49 nodes in the terminal partitions. -/
def b25 : Block :=
  [v2, v4, v6, v8, v9, v10, v11, v12, v13, v14, v17, v18, v19, v20, v21, v22, v23, v24, v25,
    v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49,
    v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61]

/-- Additional block of 7 nodes in the terminal partitions. -/
def b26 : Block := [v0, v1, v3, v5, v7, v15, v16]

/-- Additional block of 2 nodes in the terminal partitions. -/
def b27 : Block := [v20, v23]

/-- Additional block of 4 nodes in the terminal partitions. -/
def b28 : Block := [v0, v3, v5, v7]

/-- Additional block of 2 nodes in the terminal partitions. -/
def b29 : Block := [v20, v21]

/-- Additional block of 2 nodes in the terminal partitions. -/
def b30 : Block := [v0, v1]

/-- Additional block of 2 nodes in the terminal partitions. -/
def b31 : Block := [v4, v18]

/-- Additional block of 4 nodes in the terminal partitions. -/
def b32 : Block := [v0, v1, v15, v16]

/-- Additional block of 2 nodes in the terminal partitions. -/
def b33 : Block := [v4, v8]

/-- Additional block of 2 nodes in the terminal partitions. -/
def b34 : Block := [v0, v5]

/-- Additional block of 41 nodes in the terminal partitions. -/
def b35 : Block :=
  [v2, v4, v6, v8, v9, v10, v11, v12, v13, v14, v17, v18, v20, v21, v22, v23, v24, v32, v33,
    v34, v35, v36, v37, v38, v39, v41, v43, v44, v45, v46, v47, v48, v49, v51, v52, v54, v55,
    v56, v57, v58, v60]

/-- Additional block of 18 nodes in the terminal partitions. -/
def b36 : Block :=
  [v0, v1, v3, v5, v15, v26, v27, v28, v29, v30, v31, v62, v63, v64, v65, v66, v67, v68]

/-- Additional block of 4 nodes in the terminal partitions. -/
def b37 : Block := [v4, v8, v20, v21]

/-- Additional block of 6 nodes in the terminal partitions. -/
def b38 : Block := [v0, v1, v5, v26, v27, v30]

/-- Additional block of 2 nodes in the terminal partitions. -/
def b39 : Block := [v4, v20]

/-- Additional block of 3 nodes in the terminal partitions. -/
def b40 : Block := [v0, v26, v30]

/-- Additional block of 5 nodes in the terminal partitions. -/
def b41 : Block := [v0, v1, v5, v26, v27]

/-- Additional block of 2 nodes in the terminal partitions. -/
def b42 : Block := [v0, v3]

/-- Additional block of 2 nodes in the terminal partitions. -/
def b43 : Block := [v0, v15]

/-- Additional block of 5 nodes in the terminal partitions. -/
def b44 : Block := [v0, v1, v3, v5, v15]

/-- Regular blocks in the order of the transfer rows. -/
def states : List Block :=
  [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20, b21, b22, b23, b24]

theorem head : states[0]?.getD [] = [initial] := by decide +kernel

private theorem row0 :
    rowOK edges4 states b0 [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1),
      (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1)] := by
  decide +kernel
private def end0 : Ending :=
  [(b1, [b25, b26]), (b2, [b27, b28]), (b3, [b29, b30]), (b4, [b4, b18]), (b5, [b31, b32]),
    (b6, [b33, b34]), (b7, [b7, b18]), (b8, [b28]), (b9, [b32]), (b10, [b35, b36]),
    (b11, [b37, b38]), (b12, [b39, b40]), (b13, [b41]), (b14, [b30]), (b15, [b34]), (b16, [b24])]
private theorem tail0 : lastOK edges4 4 b0 26 end0 := by
  decide +kernel

private theorem row1 :
    rowOK edges4 states b1 [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1),
      (14, 1), (15, 1), (17, 1), (18, 1)] := by
  decide +kernel
private def end1 : Ending :=
  [(b17, [b25, b26]), (b2, [b27, b28]), (b3, [b29, b30]), (b4, [b4, b18]), (b5, [b31, b32]),
    (b6, [b33, b34]), (b7, [b7, b18]), (b8, [b28]), (b9, [b32]), (b14, [b30]), (b15, [b34]),
    (b18, [b18])]
private theorem tail1 : lastOK edges4 4 b1 19 end1 := by
  decide +kernel

private theorem row2 : rowOK edges4 states b2 [(4, 1), (8, 1), (15, 1), (18, 1), (19, 1)] := by
  decide +kernel
private def end2 : Ending :=
  [(b19, [b27, b42]), (b4, [b4, b18]), (b8, [b28]), (b15, [b34]), (b18, [b18])]
private theorem tail2 : lastOK edges4 4 b2 7 end2 := by
  decide +kernel

private theorem row3 : rowOK edges4 states b3 [(3, 1), (4, 1), (14, 1), (18, 1)] := by
  decide +kernel
private def end3 : Ending := [(b3, [b29, b30]), (b4, [b4, b18]), (b14, [b30]), (b18, [b18])]
private theorem tail3 : lastOK edges4 4 b3 6 end3 := by
  decide +kernel

private theorem row4 : rowOK edges4 states b4 [(4, 1), (18, 1)] := by
  decide +kernel
private def end4 : Ending := [(b4, [b4, b18]), (b18, [b18])]
private theorem tail4 : lastOK edges4 4 b4 3 end4 := by
  decide +kernel

private theorem row5 : rowOK edges4 states b5 [(7, 1), (9, 1), (14, 1), (18, 1), (20, 1)] := by
  decide +kernel
private def end5 : Ending :=
  [(b20, [b31, b43]), (b7, [b7, b18]), (b9, [b32]), (b14, [b30]), (b18, [b18])]
private theorem tail5 : lastOK edges4 4 b5 7 end5 := by
  decide +kernel

private theorem row6 : rowOK edges4 states b6 [(6, 1), (7, 1), (15, 1), (18, 1)] := by
  decide +kernel
private def end6 : Ending := [(b6, [b33, b34]), (b7, [b7, b18]), (b15, [b34]), (b18, [b18])]
private theorem tail6 : lastOK edges4 4 b6 6 end6 := by
  decide +kernel

private theorem row7 : rowOK edges4 states b7 [(7, 1), (18, 1)] := by
  decide +kernel
private def end7 : Ending := [(b7, [b7, b18]), (b18, [b18])]
private theorem tail7 : lastOK edges4 4 b7 3 end7 := by
  decide +kernel

private theorem row8 : rowOK edges4 states b8 [(8, 1), (15, 1), (18, 1)] := by
  decide +kernel
private def end8 : Ending := [(b8, [b28]), (b15, [b34]), (b18, [b18])]
private theorem tail8 : lastOK edges4 4 b8 3 end8 := by
  decide +kernel

private theorem row9 : rowOK edges4 states b9 [(9, 1), (14, 1), (18, 1)] := by
  decide +kernel
private def end9 : Ending := [(b9, [b32]), (b14, [b30]), (b18, [b18])]
private theorem tail9 : lastOK edges4 4 b9 3 end9 := by
  decide +kernel

private theorem row10 :
    rowOK edges4 states b10 [(3, 1), (4, 1), (6, 1), (7, 1), (10, 1), (11, 1), (12, 1),
      (13, 1), (14, 1), (15, 1), (19, 1), (20, 1), (21, 1), (22, 1), (23, 1), (24, 1)] := by
  decide +kernel
private def end10 : Ending :=
  [(b21, [b35, b44]), (b19, [b27, b42]), (b3, [b29, b30]), (b4, [b4, b18]), (b20, [b31, b43]),
    (b6, [b33, b34]), (b7, [b7, b18]), (b22, [b42]), (b23, [b43]), (b10, [b35, b36]),
    (b11, [b37, b38]), (b12, [b39, b40]), (b13, [b41]), (b14, [b30]), (b15, [b34]), (b24, [b24])]
private theorem tail10 : lastOK edges4 4 b10 26 end10 := by
  decide +kernel

private theorem row11 :
    rowOK edges4 states b11 [(3, 1), (4, 1), (6, 1), (7, 1), (12, 1), (13, 1), (14, 1),
      (15, 1), (24, 1)] := by
  decide +kernel
private def end11 : Ending :=
  [(b3, [b29, b30]), (b4, [b4, b18]), (b6, [b33, b34]), (b7, [b7, b18]), (b12, [b39, b40]),
    (b13, [b41]), (b14, [b30]), (b15, [b34]), (b24, [b24])]
private theorem tail11 : lastOK edges4 4 b11 14 end11 := by
  decide +kernel

private theorem row12 : rowOK edges4 states b12 [(4, 1), (7, 1), (12, 1), (24, 1)] := by
  decide +kernel
private def end12 : Ending := [(b4, [b4, b18]), (b7, [b7, b18]), (b12, [b39, b40]), (b24, [b24])]
private theorem tail12 : lastOK edges4 4 b12 7 end12 := by
  decide +kernel

private theorem row13 : rowOK edges4 states b13 [(13, 1), (14, 1), (15, 1), (24, 1)] := by
  decide +kernel
private def end13 : Ending := [(b13, [b41]), (b14, [b30]), (b15, [b34]), (b24, [b24])]
private theorem tail13 : lastOK edges4 4 b13 4 end13 := by
  decide +kernel

private theorem row14 : rowOK edges4 states b14 [(14, 1), (18, 1)] := by
  decide +kernel
private def end14 : Ending := [(b14, [b30]), (b18, [b18])]
private theorem tail14 : lastOK edges4 4 b14 2 end14 := by
  decide +kernel

private theorem row15 : rowOK edges4 states b15 [(15, 1), (18, 1)] := by
  decide +kernel
private def end15 : Ending := [(b15, [b34]), (b18, [b18])]
private theorem tail15 : lastOK edges4 4 b15 2 end15 := by
  decide +kernel

private theorem row16 : rowOK edges4 states b16 [(24, 1)] := by
  decide +kernel
private def end16 : Ending := [(b24, [b24])]
private theorem tail16 : lastOK edges4 4 b16 1 end16 := by
  decide +kernel

private theorem row17 :
    rowOK edges4 states b17 [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1),
      (14, 1), (15, 1), (17, 1), (18, 1)] := by
  decide +kernel
private def end17 : Ending :=
  [(b17, [b25, b26]), (b2, [b27, b28]), (b3, [b29, b30]), (b4, [b4, b18]), (b5, [b31, b32]),
    (b6, [b33, b34]), (b7, [b7, b18]), (b8, [b28]), (b9, [b32]), (b14, [b30]), (b15, [b34]),
    (b18, [b18])]
private theorem tail17 : lastOK edges4 4 b17 19 end17 := by
  decide +kernel

private theorem row18 : rowOK edges4 states b18 [(18, 1)] := by
  decide +kernel
private def end18 : Ending := [(b18, [b18])]
private theorem tail18 : lastOK edges4 4 b18 1 end18 := by
  decide +kernel

private theorem row19 : rowOK edges4 states b19 [(4, 1), (18, 1), (19, 1), (22, 1)] := by
  decide +kernel
private def end19 : Ending := [(b19, [b27, b42]), (b4, [b4, b18]), (b22, [b42]), (b18, [b18])]
private theorem tail19 : lastOK edges4 4 b19 6 end19 := by
  decide +kernel

private theorem row20 : rowOK edges4 states b20 [(7, 1), (18, 1), (20, 1), (23, 1)] := by
  decide +kernel
private def end20 : Ending := [(b20, [b31, b43]), (b7, [b7, b18]), (b23, [b43]), (b18, [b18])]
private theorem tail20 : lastOK edges4 4 b20 6 end20 := by
  decide +kernel

private theorem row21 :
    rowOK edges4 states b21 [(3, 1), (4, 1), (6, 1), (7, 1), (14, 1), (15, 1), (18, 1),
      (19, 1), (20, 1), (21, 1), (22, 1), (23, 1)] := by
  decide +kernel
private def end21 : Ending :=
  [(b21, [b35, b44]), (b19, [b27, b42]), (b3, [b29, b30]), (b4, [b4, b18]), (b20, [b31, b43]),
    (b6, [b33, b34]), (b7, [b7, b18]), (b22, [b42]), (b23, [b43]), (b14, [b30]), (b15, [b34]),
    (b18, [b18])]
private theorem tail21 : lastOK edges4 4 b21 19 end21 := by
  decide +kernel

private theorem row22 : rowOK edges4 states b22 [(18, 1), (22, 1)] := by
  decide +kernel
private def end22 : Ending := [(b22, [b42]), (b18, [b18])]
private theorem tail22 : lastOK edges4 4 b22 2 end22 := by
  decide +kernel

private theorem row23 : rowOK edges4 states b23 [(18, 1), (23, 1)] := by
  decide +kernel
private def end23 : Ending := [(b23, [b43]), (b18, [b18])]
private theorem tail23 : lastOK edges4 4 b23 2 end23 := by
  decide +kernel

private theorem row24 : rowOK edges4 states b24 [(24, 1)] := by
  decide +kernel
private def end24 : Ending := [(b24, [b24])]
private theorem tail24 : lastOK edges4 4 b24 1 end24 := by
  decide +kernel

theorem regular : RowsOK edges4 states Base4.rows :=
  List.Forall₂.cons row0 (
  List.Forall₂.cons row1 (
  List.Forall₂.cons row2 (
  List.Forall₂.cons row3 (
  List.Forall₂.cons row4 (
  List.Forall₂.cons row5 (
  List.Forall₂.cons row6 (
  List.Forall₂.cons row7 (
  List.Forall₂.cons row8 (
  List.Forall₂.cons row9 (
  List.Forall₂.cons row10 (
  List.Forall₂.cons row11 (
  List.Forall₂.cons row12 (
  List.Forall₂.cons row13 (
  List.Forall₂.cons row14 (
  List.Forall₂.cons row15 (
  List.Forall₂.cons row16 (
  List.Forall₂.cons row17 (
  List.Forall₂.cons row18 (
  List.Forall₂.cons row19 (
  List.Forall₂.cons row20 (
  List.Forall₂.cons row21 (
  List.Forall₂.cons row22 (
  List.Forall₂.cons row23 (
  List.Forall₂.cons row24 (
  List.Forall₂.nil)))))))))))))))))))))))))

theorem final : TailsOK edges4 4 states Base4.beta :=
  List.Forall₂.cons ⟨end0, tail0⟩ (
  List.Forall₂.cons ⟨end1, tail1⟩ (
  List.Forall₂.cons ⟨end2, tail2⟩ (
  List.Forall₂.cons ⟨end3, tail3⟩ (
  List.Forall₂.cons ⟨end4, tail4⟩ (
  List.Forall₂.cons ⟨end5, tail5⟩ (
  List.Forall₂.cons ⟨end6, tail6⟩ (
  List.Forall₂.cons ⟨end7, tail7⟩ (
  List.Forall₂.cons ⟨end8, tail8⟩ (
  List.Forall₂.cons ⟨end9, tail9⟩ (
  List.Forall₂.cons ⟨end10, tail10⟩ (
  List.Forall₂.cons ⟨end11, tail11⟩ (
  List.Forall₂.cons ⟨end12, tail12⟩ (
  List.Forall₂.cons ⟨end13, tail13⟩ (
  List.Forall₂.cons ⟨end14, tail14⟩ (
  List.Forall₂.cons ⟨end15, tail15⟩ (
  List.Forall₂.cons ⟨end16, tail16⟩ (
  List.Forall₂.cons ⟨end17, tail17⟩ (
  List.Forall₂.cons ⟨end18, tail18⟩ (
  List.Forall₂.cons ⟨end19, tail19⟩ (
  List.Forall₂.cons ⟨end20, tail20⟩ (
  List.Forall₂.cons ⟨end21, tail21⟩ (
  List.Forall₂.cons ⟨end22, tail22⟩ (
  List.Forall₂.cons ⟨end23, tail23⟩ (
  List.Forall₂.cons ⟨end24, tail24⟩ (
  List.Forall₂.nil)))))))))))))))))))))))))

end MarkerExact.Cases4
