/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Vertices

/-!
# Checking all outgoing marker edges in base 7

Each local equality checks all digit triples and both choices of the future flag by kernel
reduction. Their conjunction certifies the table edges5 for radix 7.
-/

@[expose] public section

namespace MarkerExact.Data

private theorem out7_69 : Bitmap.outgoing 7 v69 = wideMask94 := by
  decide +kernel

private theorem out7_68 : Bitmap.outgoing 7 v68 = wideMask90 := by
  decide +kernel

private theorem out7_67 : Bitmap.outgoing 7 v67 = wideMask43 := by
  decide +kernel

private theorem out7_66 : Bitmap.outgoing 7 v66 = wideMask6 := by
  decide +kernel

private theorem out7_65 : Bitmap.outgoing 7 v65 = wideMask41 := by
  decide +kernel

private theorem out7_64 : Bitmap.outgoing 7 v64 = wideMask4 := by
  decide +kernel

private theorem out7_63 : Bitmap.outgoing 7 v63 = wideMask80 := by
  decide +kernel

private theorem out7_62 : Bitmap.outgoing 7 v62 = wideMask4 := by
  decide +kernel

private theorem out7_61 : Bitmap.outgoing 7 v61 = wideMask54 := by
  decide +kernel

private theorem out7_60 : Bitmap.outgoing 7 v60 = wideMask25 := by
  decide +kernel

private theorem out7_59 : Bitmap.outgoing 7 v59 = wideMask72 := by
  decide +kernel

private theorem out7_58 : Bitmap.outgoing 7 v58 = wideMask14 := by
  decide +kernel

private theorem out7_57 : Bitmap.outgoing 7 v57 = wideMask35 := by
  decide +kernel

private theorem out7_56 : Bitmap.outgoing 7 v56 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out7_55 : Bitmap.outgoing 7 v55 = wideMask64 := by
  decide +kernel

private theorem out7_54 : Bitmap.outgoing 7 v54 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out7_53 : Bitmap.outgoing 7 v53 = wideMask86 := by
  decide +kernel

private theorem out7_52 : Bitmap.outgoing 7 v52 = wideMask13 := by
  decide +kernel

private theorem out7_51 : Bitmap.outgoing 7 v51 = wideMask12 := by
  decide +kernel

private theorem out7_50 : Bitmap.outgoing 7 v50 = wideMask69 := by
  decide +kernel

private theorem out7_49 : Bitmap.outgoing 7 v49 = wideMask12 := by
  decide +kernel

private theorem out7_48 : Bitmap.outgoing 7 v48 = wideMask83 := by
  decide +kernel

private theorem out7_47 : Bitmap.outgoing 7 v47 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out7_46 : Bitmap.outgoing 7 v46 = wideMask31 := by
  decide +kernel

private theorem out7_45 : Bitmap.outgoing 7 v45 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out7_44 : Bitmap.outgoing 7 v44 = wideMask62 := by
  decide +kernel

private theorem out7_43 : Bitmap.outgoing 7 v43 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out7_42 : Bitmap.outgoing 7 v42 = wideMask51 := by
  decide +kernel

private theorem out7_41 : Bitmap.outgoing 7 v41 = wideMask22 := by
  decide +kernel

private theorem out7_40 : Bitmap.outgoing 7 v40 = wideMask49 := by
  decide +kernel

private theorem out7_39 : Bitmap.outgoing 7 v39 = wideMask21 := by
  decide +kernel

private theorem out7_38 : Bitmap.outgoing 7 v38 = wideMask21 := by
  decide +kernel

private theorem out7_37 : Bitmap.outgoing 7 v37 = wideMask33 := by
  decide +kernel

private theorem out7_36 : Bitmap.outgoing 7 v36 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out7_35 : Bitmap.outgoing 7 v35 = wideMask31 := by
  decide +kernel

private theorem out7_34 : Bitmap.outgoing 7 v34 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out7_33 : Bitmap.outgoing 7 v33 = wideMask62 := by
  decide +kernel

private theorem out7_32 : Bitmap.outgoing 7 v32 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out7_31 : Bitmap.outgoing 7 v31 = wideMask77 := by
  decide +kernel

private theorem out7_30 : Bitmap.outgoing 7 v30 = 1199038364791120855061 := by
  decide +kernel

private theorem out7_29 : Bitmap.outgoing 7 v29 = wideMask37 := by
  decide +kernel

private theorem out7_28 : Bitmap.outgoing 7 v28 = 348789426093961925049958972617562416742661 := by
  decide +kernel

private theorem out7_27 : Bitmap.outgoing 7 v27 = wideMask74 := by
  decide +kernel

private theorem out7_26 : Bitmap.outgoing 7 v26 = 5 := by
  decide +kernel

private theorem out7_25 : Bitmap.outgoing 7 v25 = wideMask46 := by
  decide +kernel

private theorem out7_24 : Bitmap.outgoing 7 v24 = wideMask17 := by
  decide +kernel

private theorem out7_23 : Bitmap.outgoing 7 v23 = wideMask27 := by
  decide +kernel

private theorem out7_22 : Bitmap.outgoing 7 v22 = 5784800237655953878877368326340059594769 := by
  decide +kernel

private theorem out7_21 : Bitmap.outgoing 7 v21 = wideMask56 := by
  decide +kernel

private theorem out7_20 : Bitmap.outgoing 7 v20 = 17 := by
  decide +kernel

private theorem out7_19 : Bitmap.outgoing 7 v19 = wideMask67 := by
  decide +kernel

private theorem out7_18 : Bitmap.outgoing 7 v18 = 309485028268089142451109889 := by
  decide +kernel

private theorem out7_17 : Bitmap.outgoing 7 v17 = wideMask7 := by
  decide +kernel

private theorem out7_16 : Bitmap.outgoing 7 v16 = wideMask65 := by
  decide +kernel

private theorem out7_15 : Bitmap.outgoing 7 v15 = 16777217 := by
  decide +kernel

private theorem out7_14 : Bitmap.outgoing 7 v14 = wideMask59 := by
  decide +kernel

private theorem out7_13 : Bitmap.outgoing 7 v13 = 4740813226943354765569 := by
  decide +kernel

private theorem out7_12 : Bitmap.outgoing 7 v12 = wideMask28 := by
  decide +kernel

private theorem out7_11 : Bitmap.outgoing 7 v11 = 87452568298681185110087274109964430344449 := by
  decide +kernel

private theorem out7_10 : Bitmap.outgoing 7 v10 = wideMask57 := by
  decide +kernel

private theorem out7_9 : Bitmap.outgoing 7 v9 = 257 := by
  decide +kernel

private theorem out7_8 : Bitmap.outgoing 7 v8 = 79228162532711081671548469249 := by
  decide +kernel

private theorem out7_7 : Bitmap.outgoing 7 v7 = wideMask44 := by
  decide +kernel

private theorem out7_6 : Bitmap.outgoing 7 v6 = wideMask15 := by
  decide +kernel

private theorem out7_5 : Bitmap.outgoing 7 v5 = 4294967297 := by
  decide +kernel

private theorem out7_4 : Bitmap.outgoing 7 v4 = 18446744073709551617 := by
  decide +kernel

private theorem out7_3 : Bitmap.outgoing 7 v3 = wideMask26 := by
  decide +kernel

private theorem out7_2 : Bitmap.outgoing 7 v2 = 340282366920938463463374607431768211457 := by
  decide +kernel

private theorem out7_1 : Bitmap.outgoing 7 v1 = wideMask55 := by
  decide +kernel

private theorem out7_0 : Bitmap.outgoing 7 v0 = 1 := by
  decide +kernel

theorem edges_ok_7 : Bitmap.Correct 7 edges5 :=
  Bitmap.cons_ok out7_0 (
  Bitmap.cons_ok out7_1 (
  Bitmap.cons_ok out7_2 (
  Bitmap.cons_ok out7_3 (
  Bitmap.cons_ok out7_4 (
  Bitmap.cons_ok out7_5 (
  Bitmap.cons_ok out7_6 (
  Bitmap.cons_ok out7_7 (
  Bitmap.cons_ok out7_8 (
  Bitmap.cons_ok out7_9 (
  Bitmap.cons_ok out7_10 (
  Bitmap.cons_ok out7_11 (
  Bitmap.cons_ok out7_12 (
  Bitmap.cons_ok out7_13 (
  Bitmap.cons_ok out7_14 (
  Bitmap.cons_ok out7_15 (
  Bitmap.cons_ok out7_16 (
  Bitmap.cons_ok out7_17 (
  Bitmap.cons_ok out7_18 (
  Bitmap.cons_ok out7_19 (
  Bitmap.cons_ok out7_20 (
  Bitmap.cons_ok out7_21 (
  Bitmap.cons_ok out7_22 (
  Bitmap.cons_ok out7_23 (
  Bitmap.cons_ok out7_24 (
  Bitmap.cons_ok out7_25 (
  Bitmap.cons_ok out7_26 (
  Bitmap.cons_ok out7_27 (
  Bitmap.cons_ok out7_28 (
  Bitmap.cons_ok out7_29 (
  Bitmap.cons_ok out7_30 (
  Bitmap.cons_ok out7_31 (
  Bitmap.cons_ok out7_32 (
  Bitmap.cons_ok out7_33 (
  Bitmap.cons_ok out7_34 (
  Bitmap.cons_ok out7_35 (
  Bitmap.cons_ok out7_36 (
  Bitmap.cons_ok out7_37 (
  Bitmap.cons_ok out7_38 (
  Bitmap.cons_ok out7_39 (
  Bitmap.cons_ok out7_40 (
  Bitmap.cons_ok out7_41 (
  Bitmap.cons_ok out7_42 (
  Bitmap.cons_ok out7_43 (
  Bitmap.cons_ok out7_44 (
  Bitmap.cons_ok out7_45 (
  Bitmap.cons_ok out7_46 (
  Bitmap.cons_ok out7_47 (
  Bitmap.cons_ok out7_48 (
  Bitmap.cons_ok out7_49 (
  Bitmap.cons_ok out7_50 (
  Bitmap.cons_ok out7_51 (
  Bitmap.cons_ok out7_52 (
  Bitmap.cons_ok out7_53 (
  Bitmap.cons_ok out7_54 (
  Bitmap.cons_ok out7_55 (
  Bitmap.cons_ok out7_56 (
  Bitmap.cons_ok out7_57 (
  Bitmap.cons_ok out7_58 (
  Bitmap.cons_ok out7_59 (
  Bitmap.cons_ok out7_60 (
  Bitmap.cons_ok out7_61 (
  Bitmap.cons_ok out7_62 (
  Bitmap.cons_ok out7_63 (
  Bitmap.cons_ok out7_64 (
  Bitmap.cons_ok out7_65 (
  Bitmap.cons_ok out7_66 (
  Bitmap.cons_ok out7_67 (
  Bitmap.cons_ok out7_68 (
  Bitmap.cons_ok out7_69 (
  Bitmap.nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end MarkerExact.Data
