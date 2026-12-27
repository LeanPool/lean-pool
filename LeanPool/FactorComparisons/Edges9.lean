/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Vertices

/-!
# Checking all outgoing marker edges in base 9

Each local equality checks all digit triples and both choices of the future flag by kernel
reduction. Their conjunction certifies the table edges5 for radix 9.
-/

@[expose] public section

namespace MarkerExact.Data

private theorem out9_69 : Bitmap.outgoing 9 v69 = wideMask94 := by
  decide +kernel

private theorem out9_68 : Bitmap.outgoing 9 v68 = wideMask90 := by
  decide +kernel

private theorem out9_67 : Bitmap.outgoing 9 v67 = wideMask43 := by
  decide +kernel

private theorem out9_66 : Bitmap.outgoing 9 v66 = wideMask6 := by
  decide +kernel

private theorem out9_65 : Bitmap.outgoing 9 v65 = wideMask41 := by
  decide +kernel

private theorem out9_64 : Bitmap.outgoing 9 v64 = wideMask4 := by
  decide +kernel

private theorem out9_63 : Bitmap.outgoing 9 v63 = wideMask80 := by
  decide +kernel

private theorem out9_62 : Bitmap.outgoing 9 v62 = wideMask4 := by
  decide +kernel

private theorem out9_61 : Bitmap.outgoing 9 v61 = wideMask54 := by
  decide +kernel

private theorem out9_60 : Bitmap.outgoing 9 v60 = wideMask25 := by
  decide +kernel

private theorem out9_59 : Bitmap.outgoing 9 v59 = wideMask72 := by
  decide +kernel

private theorem out9_58 : Bitmap.outgoing 9 v58 = wideMask14 := by
  decide +kernel

private theorem out9_57 : Bitmap.outgoing 9 v57 = wideMask35 := by
  decide +kernel

private theorem out9_56 : Bitmap.outgoing 9 v56 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out9_55 : Bitmap.outgoing 9 v55 = wideMask64 := by
  decide +kernel

private theorem out9_54 : Bitmap.outgoing 9 v54 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out9_53 : Bitmap.outgoing 9 v53 = wideMask86 := by
  decide +kernel

private theorem out9_52 : Bitmap.outgoing 9 v52 = wideMask13 := by
  decide +kernel

private theorem out9_51 : Bitmap.outgoing 9 v51 = wideMask12 := by
  decide +kernel

private theorem out9_50 : Bitmap.outgoing 9 v50 = wideMask69 := by
  decide +kernel

private theorem out9_49 : Bitmap.outgoing 9 v49 = wideMask12 := by
  decide +kernel

private theorem out9_48 : Bitmap.outgoing 9 v48 = wideMask83 := by
  decide +kernel

private theorem out9_47 : Bitmap.outgoing 9 v47 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out9_46 : Bitmap.outgoing 9 v46 = wideMask31 := by
  decide +kernel

private theorem out9_45 : Bitmap.outgoing 9 v45 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out9_44 : Bitmap.outgoing 9 v44 = wideMask62 := by
  decide +kernel

private theorem out9_43 : Bitmap.outgoing 9 v43 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out9_42 : Bitmap.outgoing 9 v42 = wideMask51 := by
  decide +kernel

private theorem out9_41 : Bitmap.outgoing 9 v41 = wideMask22 := by
  decide +kernel

private theorem out9_40 : Bitmap.outgoing 9 v40 = wideMask49 := by
  decide +kernel

private theorem out9_39 : Bitmap.outgoing 9 v39 = wideMask21 := by
  decide +kernel

private theorem out9_38 : Bitmap.outgoing 9 v38 = wideMask21 := by
  decide +kernel

private theorem out9_37 : Bitmap.outgoing 9 v37 = wideMask33 := by
  decide +kernel

private theorem out9_36 : Bitmap.outgoing 9 v36 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out9_35 : Bitmap.outgoing 9 v35 = wideMask31 := by
  decide +kernel

private theorem out9_34 : Bitmap.outgoing 9 v34 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out9_33 : Bitmap.outgoing 9 v33 = wideMask62 := by
  decide +kernel

private theorem out9_32 : Bitmap.outgoing 9 v32 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out9_31 : Bitmap.outgoing 9 v31 = wideMask77 := by
  decide +kernel

private theorem out9_30 : Bitmap.outgoing 9 v30 = 1199038364791120855061 := by
  decide +kernel

private theorem out9_29 : Bitmap.outgoing 9 v29 = wideMask37 := by
  decide +kernel

private theorem out9_28 : Bitmap.outgoing 9 v28 = 348789426093961925049958972617562416742661 := by
  decide +kernel

private theorem out9_27 : Bitmap.outgoing 9 v27 = wideMask74 := by
  decide +kernel

private theorem out9_26 : Bitmap.outgoing 9 v26 = 5 := by
  decide +kernel

private theorem out9_25 : Bitmap.outgoing 9 v25 = wideMask46 := by
  decide +kernel

private theorem out9_24 : Bitmap.outgoing 9 v24 = wideMask17 := by
  decide +kernel

private theorem out9_23 : Bitmap.outgoing 9 v23 = wideMask27 := by
  decide +kernel

private theorem out9_22 : Bitmap.outgoing 9 v22 = 5784800237655953878877368326340059594769 := by
  decide +kernel

private theorem out9_21 : Bitmap.outgoing 9 v21 = wideMask56 := by
  decide +kernel

private theorem out9_20 : Bitmap.outgoing 9 v20 = 17 := by
  decide +kernel

private theorem out9_19 : Bitmap.outgoing 9 v19 = wideMask67 := by
  decide +kernel

private theorem out9_18 : Bitmap.outgoing 9 v18 = 309485028268089142451109889 := by
  decide +kernel

private theorem out9_17 : Bitmap.outgoing 9 v17 = wideMask7 := by
  decide +kernel

private theorem out9_16 : Bitmap.outgoing 9 v16 = wideMask65 := by
  decide +kernel

private theorem out9_15 : Bitmap.outgoing 9 v15 = 16777217 := by
  decide +kernel

private theorem out9_14 : Bitmap.outgoing 9 v14 = wideMask59 := by
  decide +kernel

private theorem out9_13 : Bitmap.outgoing 9 v13 = 4740813226943354765569 := by
  decide +kernel

private theorem out9_12 : Bitmap.outgoing 9 v12 = wideMask28 := by
  decide +kernel

private theorem out9_11 : Bitmap.outgoing 9 v11 = 87452568298681185110087274109964430344449 := by
  decide +kernel

private theorem out9_10 : Bitmap.outgoing 9 v10 = wideMask57 := by
  decide +kernel

private theorem out9_9 : Bitmap.outgoing 9 v9 = 257 := by
  decide +kernel

private theorem out9_8 : Bitmap.outgoing 9 v8 = 79228162532711081671548469249 := by
  decide +kernel

private theorem out9_7 : Bitmap.outgoing 9 v7 = wideMask44 := by
  decide +kernel

private theorem out9_6 : Bitmap.outgoing 9 v6 = wideMask15 := by
  decide +kernel

private theorem out9_5 : Bitmap.outgoing 9 v5 = 4294967297 := by
  decide +kernel

private theorem out9_4 : Bitmap.outgoing 9 v4 = 18446744073709551617 := by
  decide +kernel

private theorem out9_3 : Bitmap.outgoing 9 v3 = wideMask26 := by
  decide +kernel

private theorem out9_2 : Bitmap.outgoing 9 v2 = 340282366920938463463374607431768211457 := by
  decide +kernel

private theorem out9_1 : Bitmap.outgoing 9 v1 = wideMask55 := by
  decide +kernel

private theorem out9_0 : Bitmap.outgoing 9 v0 = 1 := by
  decide +kernel

theorem edges_ok_9 : Bitmap.Correct 9 edges5 :=
  Bitmap.cons_ok out9_0 (
  Bitmap.cons_ok out9_1 (
  Bitmap.cons_ok out9_2 (
  Bitmap.cons_ok out9_3 (
  Bitmap.cons_ok out9_4 (
  Bitmap.cons_ok out9_5 (
  Bitmap.cons_ok out9_6 (
  Bitmap.cons_ok out9_7 (
  Bitmap.cons_ok out9_8 (
  Bitmap.cons_ok out9_9 (
  Bitmap.cons_ok out9_10 (
  Bitmap.cons_ok out9_11 (
  Bitmap.cons_ok out9_12 (
  Bitmap.cons_ok out9_13 (
  Bitmap.cons_ok out9_14 (
  Bitmap.cons_ok out9_15 (
  Bitmap.cons_ok out9_16 (
  Bitmap.cons_ok out9_17 (
  Bitmap.cons_ok out9_18 (
  Bitmap.cons_ok out9_19 (
  Bitmap.cons_ok out9_20 (
  Bitmap.cons_ok out9_21 (
  Bitmap.cons_ok out9_22 (
  Bitmap.cons_ok out9_23 (
  Bitmap.cons_ok out9_24 (
  Bitmap.cons_ok out9_25 (
  Bitmap.cons_ok out9_26 (
  Bitmap.cons_ok out9_27 (
  Bitmap.cons_ok out9_28 (
  Bitmap.cons_ok out9_29 (
  Bitmap.cons_ok out9_30 (
  Bitmap.cons_ok out9_31 (
  Bitmap.cons_ok out9_32 (
  Bitmap.cons_ok out9_33 (
  Bitmap.cons_ok out9_34 (
  Bitmap.cons_ok out9_35 (
  Bitmap.cons_ok out9_36 (
  Bitmap.cons_ok out9_37 (
  Bitmap.cons_ok out9_38 (
  Bitmap.cons_ok out9_39 (
  Bitmap.cons_ok out9_40 (
  Bitmap.cons_ok out9_41 (
  Bitmap.cons_ok out9_42 (
  Bitmap.cons_ok out9_43 (
  Bitmap.cons_ok out9_44 (
  Bitmap.cons_ok out9_45 (
  Bitmap.cons_ok out9_46 (
  Bitmap.cons_ok out9_47 (
  Bitmap.cons_ok out9_48 (
  Bitmap.cons_ok out9_49 (
  Bitmap.cons_ok out9_50 (
  Bitmap.cons_ok out9_51 (
  Bitmap.cons_ok out9_52 (
  Bitmap.cons_ok out9_53 (
  Bitmap.cons_ok out9_54 (
  Bitmap.cons_ok out9_55 (
  Bitmap.cons_ok out9_56 (
  Bitmap.cons_ok out9_57 (
  Bitmap.cons_ok out9_58 (
  Bitmap.cons_ok out9_59 (
  Bitmap.cons_ok out9_60 (
  Bitmap.cons_ok out9_61 (
  Bitmap.cons_ok out9_62 (
  Bitmap.cons_ok out9_63 (
  Bitmap.cons_ok out9_64 (
  Bitmap.cons_ok out9_65 (
  Bitmap.cons_ok out9_66 (
  Bitmap.cons_ok out9_67 (
  Bitmap.cons_ok out9_68 (
  Bitmap.cons_ok out9_69 (
  Bitmap.nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end MarkerExact.Data
