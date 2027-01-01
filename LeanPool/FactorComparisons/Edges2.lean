/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Vertices

/-!
# Checking all outgoing marker edges in base 2

Each local equality checks all digit triples and both choices of the future flag by kernel
reduction. Their conjunction certifies the table edges2 for radix 2.
-/

@[expose] public section

namespace MarkerExact.Data

private theorem out2_69 : Bitmap.outgoing 2 v69 = wideMask91 := by
  decide +kernel

private theorem out2_68 : Bitmap.outgoing 2 v68 = wideMask87 := by
  decide +kernel

private theorem out2_67 : Bitmap.outgoing 2 v67 = wideMask38 := by
  decide +kernel

private theorem out2_66 : Bitmap.outgoing 2 v66 = wideMask1 := by
  decide +kernel

private theorem out2_65 : Bitmap.outgoing 2 v65 = wideMask39 := by
  decide +kernel

private theorem out2_64 : Bitmap.outgoing 2 v64 = wideMask2 := by
  decide +kernel

private theorem out2_63 : Bitmap.outgoing 2 v63 = wideMask78 := by
  decide +kernel

private theorem out2_62 : Bitmap.outgoing 2 v62 = wideMask0 := by
  decide +kernel

private theorem out2_61 : Bitmap.outgoing 2 v61 = wideMask52 := by
  decide +kernel

private theorem out2_60 : Bitmap.outgoing 2 v60 = wideMask23 := by
  decide +kernel

private theorem out2_59 : Bitmap.outgoing 2 v59 = wideMask70 := by
  decide +kernel

private theorem out2_58 : Bitmap.outgoing 2 v58 = wideMask8 := by
  decide +kernel

private theorem out2_57 : Bitmap.outgoing 2 v57 = wideMask34 := by
  decide +kernel

private theorem out2_56 : Bitmap.outgoing 2 v56 = 278350976141327663113040428879186396971042 := by
  decide +kernel

private theorem out2_55 : Bitmap.outgoing 2 v55 = wideMask63 := by
  decide +kernel

private theorem out2_54 : Bitmap.outgoing 2 v54 = 277670411407485786186113679664322860548914 := by
  decide +kernel

private theorem out2_53 : Bitmap.outgoing 2 v53 = wideMask84 := by
  decide +kernel

private theorem out2_52 : Bitmap.outgoing 2 v52 = wideMask10 := by
  decide +kernel

private theorem out2_51 : Bitmap.outgoing 2 v51 = wideMask11 := by
  decide +kernel

private theorem out2_50 : Bitmap.outgoing 2 v50 = wideMask68 := by
  decide +kernel

private theorem out2_49 : Bitmap.outgoing 2 v49 = wideMask9 := by
  decide +kernel

private theorem out2_48 : Bitmap.outgoing 2 v48 = wideMask81 := by
  decide +kernel

private theorem out2_47 : Bitmap.outgoing 2 v47 = 261336857795280739954075691444354341143042 := by
  decide +kernel

private theorem out2_46 : Bitmap.outgoing 2 v46 = wideMask29 := by
  decide +kernel

private theorem out2_45 : Bitmap.outgoing 2 v45 = 262017422529122616866798447722461522821634 := by
  decide +kernel

private theorem out2_44 : Bitmap.outgoing 2 v44 = wideMask60 := by
  decide +kernel

private theorem out2_43 : Bitmap.outgoing 2 v43 = 261336857795280739939871698507597986398978 := by
  decide +kernel

private theorem out2_42 : Bitmap.outgoing 2 v42 = wideMask47 := by
  decide +kernel

private theorem out2_41 : Bitmap.outgoing 2 v41 = wideMask19 := by
  decide +kernel

private theorem out2_40 : Bitmap.outgoing 2 v40 = wideMask48 := by
  decide +kernel

private theorem out2_39 : Bitmap.outgoing 2 v39 = wideMask20 := by
  decide +kernel

private theorem out2_38 : Bitmap.outgoing 2 v38 = wideMask18 := by
  decide +kernel

private theorem out2_37 : Bitmap.outgoing 2 v37 = wideMask32 := by
  decide +kernel

private theorem out2_36 : Bitmap.outgoing 2 v36 = 262357704896043555344484262010723355328514 := by
  decide +kernel

private theorem out2_35 : Bitmap.outgoing 2 v35 = wideMask30 := by
  decide +kernel

private theorem out2_34 : Bitmap.outgoing 2 v34 = 262357704896043555330261822329893291032578 := by
  decide +kernel

private theorem out2_33 : Bitmap.outgoing 2 v33 = wideMask61 := by
  decide +kernel

private theorem out2_32 : Bitmap.outgoing 2 v32 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out2_31 : Bitmap.outgoing 2 v31 = wideMask75 := by
  decide +kernel

private theorem out2_30 : Bitmap.outgoing 2 v30 = 1199038364791120855060 := by
  decide +kernel

private theorem out2_29 : Bitmap.outgoing 2 v29 = wideMask36 := by
  decide +kernel

private theorem out2_28 : Bitmap.outgoing 2 v28 = 348789426093961925049958972617562416742660 := by
  decide +kernel

private theorem out2_27 : Bitmap.outgoing 2 v27 = wideMask73 := by
  decide +kernel

private theorem out2_26 : Bitmap.outgoing 2 v26 = 5 := by
  decide +kernel

private theorem out2_25 : Bitmap.outgoing 2 v25 = wideMask45 := by
  decide +kernel

private theorem out2_24 : Bitmap.outgoing 2 v24 = wideMask16 := by
  decide +kernel

private theorem out2_23 : Bitmap.outgoing 2 v23 = wideMask27 := by
  decide +kernel

private theorem out2_22 : Bitmap.outgoing 2 v22 = 5784800237655953878877368326340059594769 := by
  decide +kernel

private theorem out2_21 : Bitmap.outgoing 2 v21 = wideMask56 := by
  decide +kernel

private theorem out2_20 : Bitmap.outgoing 2 v20 = 17 := by
  decide +kernel

private theorem out2_19 : Bitmap.outgoing 2 v19 = wideMask66 := by
  decide +kernel

private theorem out2_18 : Bitmap.outgoing 2 v18 = 309485028268089142451109889 := by
  decide +kernel

private theorem out2_17 : Bitmap.outgoing 2 v17 = wideMask7 := by
  decide +kernel

private theorem out2_16 : Bitmap.outgoing 2 v16 = wideMask65 := by
  decide +kernel

private theorem out2_15 : Bitmap.outgoing 2 v15 = 16777217 := by
  decide +kernel

private theorem out2_14 : Bitmap.outgoing 2 v14 = wideMask58 := by
  decide +kernel

private theorem out2_13 : Bitmap.outgoing 2 v13 = 4740813226943354765569 := by
  decide +kernel

private theorem out2_12 : Bitmap.outgoing 2 v12 = wideMask28 := by
  decide +kernel

private theorem out2_11 : Bitmap.outgoing 2 v11 = 87452568298681185110087274109964430344449 := by
  decide +kernel

private theorem out2_10 : Bitmap.outgoing 2 v10 = wideMask57 := by
  decide +kernel

private theorem out2_9 : Bitmap.outgoing 2 v9 = 257 := by
  decide +kernel

private theorem out2_8 : Bitmap.outgoing 2 v8 = 79228162532711081671548469249 := by
  decide +kernel

private theorem out2_7 : Bitmap.outgoing 2 v7 = wideMask44 := by
  decide +kernel

private theorem out2_6 : Bitmap.outgoing 2 v6 = wideMask15 := by
  decide +kernel

private theorem out2_5 : Bitmap.outgoing 2 v5 = 4294967297 := by
  decide +kernel

private theorem out2_4 : Bitmap.outgoing 2 v4 = 18446744073709551617 := by
  decide +kernel

private theorem out2_3 : Bitmap.outgoing 2 v3 = wideMask26 := by
  decide +kernel

private theorem out2_2 : Bitmap.outgoing 2 v2 = 340282366920938463463374607431768211457 := by
  decide +kernel

private theorem out2_1 : Bitmap.outgoing 2 v1 = wideMask55 := by
  decide +kernel

private theorem out2_0 : Bitmap.outgoing 2 v0 = 1 := by
  decide +kernel

theorem edges_ok_2 : Bitmap.Correct 2 edges2 :=
  Bitmap.cons_ok out2_0 (
  Bitmap.cons_ok out2_1 (
  Bitmap.cons_ok out2_2 (
  Bitmap.cons_ok out2_3 (
  Bitmap.cons_ok out2_4 (
  Bitmap.cons_ok out2_5 (
  Bitmap.cons_ok out2_6 (
  Bitmap.cons_ok out2_7 (
  Bitmap.cons_ok out2_8 (
  Bitmap.cons_ok out2_9 (
  Bitmap.cons_ok out2_10 (
  Bitmap.cons_ok out2_11 (
  Bitmap.cons_ok out2_12 (
  Bitmap.cons_ok out2_13 (
  Bitmap.cons_ok out2_14 (
  Bitmap.cons_ok out2_15 (
  Bitmap.cons_ok out2_16 (
  Bitmap.cons_ok out2_17 (
  Bitmap.cons_ok out2_18 (
  Bitmap.cons_ok out2_19 (
  Bitmap.cons_ok out2_20 (
  Bitmap.cons_ok out2_21 (
  Bitmap.cons_ok out2_22 (
  Bitmap.cons_ok out2_23 (
  Bitmap.cons_ok out2_24 (
  Bitmap.cons_ok out2_25 (
  Bitmap.cons_ok out2_26 (
  Bitmap.cons_ok out2_27 (
  Bitmap.cons_ok out2_28 (
  Bitmap.cons_ok out2_29 (
  Bitmap.cons_ok out2_30 (
  Bitmap.cons_ok out2_31 (
  Bitmap.cons_ok out2_32 (
  Bitmap.cons_ok out2_33 (
  Bitmap.cons_ok out2_34 (
  Bitmap.cons_ok out2_35 (
  Bitmap.cons_ok out2_36 (
  Bitmap.cons_ok out2_37 (
  Bitmap.cons_ok out2_38 (
  Bitmap.cons_ok out2_39 (
  Bitmap.cons_ok out2_40 (
  Bitmap.cons_ok out2_41 (
  Bitmap.cons_ok out2_42 (
  Bitmap.cons_ok out2_43 (
  Bitmap.cons_ok out2_44 (
  Bitmap.cons_ok out2_45 (
  Bitmap.cons_ok out2_46 (
  Bitmap.cons_ok out2_47 (
  Bitmap.cons_ok out2_48 (
  Bitmap.cons_ok out2_49 (
  Bitmap.cons_ok out2_50 (
  Bitmap.cons_ok out2_51 (
  Bitmap.cons_ok out2_52 (
  Bitmap.cons_ok out2_53 (
  Bitmap.cons_ok out2_54 (
  Bitmap.cons_ok out2_55 (
  Bitmap.cons_ok out2_56 (
  Bitmap.cons_ok out2_57 (
  Bitmap.cons_ok out2_58 (
  Bitmap.cons_ok out2_59 (
  Bitmap.cons_ok out2_60 (
  Bitmap.cons_ok out2_61 (
  Bitmap.cons_ok out2_62 (
  Bitmap.cons_ok out2_63 (
  Bitmap.cons_ok out2_64 (
  Bitmap.cons_ok out2_65 (
  Bitmap.cons_ok out2_66 (
  Bitmap.cons_ok out2_67 (
  Bitmap.cons_ok out2_68 (
  Bitmap.cons_ok out2_69 (
  Bitmap.nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end MarkerExact.Data
