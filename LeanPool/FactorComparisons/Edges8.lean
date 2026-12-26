/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Vertices

/-!
# Checking all outgoing marker edges in base 8

Each local equality checks all digit triples and both choices of the future flag by kernel
reduction. Their conjunction certifies the table edges5 for radix 8.
-/

@[expose] public section

namespace MarkerExact.Data

private theorem out8_69 : Bitmap.outgoing 8 v69 = wideMask94 := by
  decide +kernel

private theorem out8_68 : Bitmap.outgoing 8 v68 = wideMask90 := by
  decide +kernel

private theorem out8_67 : Bitmap.outgoing 8 v67 = wideMask43 := by
  decide +kernel

private theorem out8_66 : Bitmap.outgoing 8 v66 = wideMask6 := by
  decide +kernel

private theorem out8_65 : Bitmap.outgoing 8 v65 = wideMask41 := by
  decide +kernel

private theorem out8_64 : Bitmap.outgoing 8 v64 = wideMask4 := by
  decide +kernel

private theorem out8_63 : Bitmap.outgoing 8 v63 = wideMask80 := by
  decide +kernel

private theorem out8_62 : Bitmap.outgoing 8 v62 = wideMask4 := by
  decide +kernel

private theorem out8_61 : Bitmap.outgoing 8 v61 = wideMask54 := by
  decide +kernel

private theorem out8_60 : Bitmap.outgoing 8 v60 = wideMask25 := by
  decide +kernel

private theorem out8_59 : Bitmap.outgoing 8 v59 = wideMask72 := by
  decide +kernel

private theorem out8_58 : Bitmap.outgoing 8 v58 = wideMask14 := by
  decide +kernel

private theorem out8_57 : Bitmap.outgoing 8 v57 = wideMask35 := by
  decide +kernel

private theorem out8_56 : Bitmap.outgoing 8 v56 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out8_55 : Bitmap.outgoing 8 v55 = wideMask64 := by
  decide +kernel

private theorem out8_54 : Bitmap.outgoing 8 v54 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out8_53 : Bitmap.outgoing 8 v53 = wideMask86 := by
  decide +kernel

private theorem out8_52 : Bitmap.outgoing 8 v52 = wideMask13 := by
  decide +kernel

private theorem out8_51 : Bitmap.outgoing 8 v51 = wideMask12 := by
  decide +kernel

private theorem out8_50 : Bitmap.outgoing 8 v50 = wideMask69 := by
  decide +kernel

private theorem out8_49 : Bitmap.outgoing 8 v49 = wideMask12 := by
  decide +kernel

private theorem out8_48 : Bitmap.outgoing 8 v48 = wideMask83 := by
  decide +kernel

private theorem out8_47 : Bitmap.outgoing 8 v47 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out8_46 : Bitmap.outgoing 8 v46 = wideMask31 := by
  decide +kernel

private theorem out8_45 : Bitmap.outgoing 8 v45 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out8_44 : Bitmap.outgoing 8 v44 = wideMask62 := by
  decide +kernel

private theorem out8_43 : Bitmap.outgoing 8 v43 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out8_42 : Bitmap.outgoing 8 v42 = wideMask51 := by
  decide +kernel

private theorem out8_41 : Bitmap.outgoing 8 v41 = wideMask22 := by
  decide +kernel

private theorem out8_40 : Bitmap.outgoing 8 v40 = wideMask49 := by
  decide +kernel

private theorem out8_39 : Bitmap.outgoing 8 v39 = wideMask21 := by
  decide +kernel

private theorem out8_38 : Bitmap.outgoing 8 v38 = wideMask21 := by
  decide +kernel

private theorem out8_37 : Bitmap.outgoing 8 v37 = wideMask33 := by
  decide +kernel

private theorem out8_36 : Bitmap.outgoing 8 v36 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out8_35 : Bitmap.outgoing 8 v35 = wideMask31 := by
  decide +kernel

private theorem out8_34 : Bitmap.outgoing 8 v34 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out8_33 : Bitmap.outgoing 8 v33 = wideMask62 := by
  decide +kernel

private theorem out8_32 : Bitmap.outgoing 8 v32 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out8_31 : Bitmap.outgoing 8 v31 = wideMask77 := by
  decide +kernel

private theorem out8_30 : Bitmap.outgoing 8 v30 = 1199038364791120855061 := by
  decide +kernel

private theorem out8_29 : Bitmap.outgoing 8 v29 = wideMask37 := by
  decide +kernel

private theorem out8_28 : Bitmap.outgoing 8 v28 = 348789426093961925049958972617562416742661 := by
  decide +kernel

private theorem out8_27 : Bitmap.outgoing 8 v27 = wideMask74 := by
  decide +kernel

private theorem out8_26 : Bitmap.outgoing 8 v26 = 5 := by
  decide +kernel

private theorem out8_25 : Bitmap.outgoing 8 v25 = wideMask46 := by
  decide +kernel

private theorem out8_24 : Bitmap.outgoing 8 v24 = wideMask17 := by
  decide +kernel

private theorem out8_23 : Bitmap.outgoing 8 v23 = wideMask27 := by
  decide +kernel

private theorem out8_22 : Bitmap.outgoing 8 v22 = 5784800237655953878877368326340059594769 := by
  decide +kernel

private theorem out8_21 : Bitmap.outgoing 8 v21 = wideMask56 := by
  decide +kernel

private theorem out8_20 : Bitmap.outgoing 8 v20 = 17 := by
  decide +kernel

private theorem out8_19 : Bitmap.outgoing 8 v19 = wideMask67 := by
  decide +kernel

private theorem out8_18 : Bitmap.outgoing 8 v18 = 309485028268089142451109889 := by
  decide +kernel

private theorem out8_17 : Bitmap.outgoing 8 v17 = wideMask7 := by
  decide +kernel

private theorem out8_16 : Bitmap.outgoing 8 v16 = wideMask65 := by
  decide +kernel

private theorem out8_15 : Bitmap.outgoing 8 v15 = 16777217 := by
  decide +kernel

private theorem out8_14 : Bitmap.outgoing 8 v14 = wideMask59 := by
  decide +kernel

private theorem out8_13 : Bitmap.outgoing 8 v13 = 4740813226943354765569 := by
  decide +kernel

private theorem out8_12 : Bitmap.outgoing 8 v12 = wideMask28 := by
  decide +kernel

private theorem out8_11 : Bitmap.outgoing 8 v11 = 87452568298681185110087274109964430344449 := by
  decide +kernel

private theorem out8_10 : Bitmap.outgoing 8 v10 = wideMask57 := by
  decide +kernel

private theorem out8_9 : Bitmap.outgoing 8 v9 = 257 := by
  decide +kernel

private theorem out8_8 : Bitmap.outgoing 8 v8 = 79228162532711081671548469249 := by
  decide +kernel

private theorem out8_7 : Bitmap.outgoing 8 v7 = wideMask44 := by
  decide +kernel

private theorem out8_6 : Bitmap.outgoing 8 v6 = wideMask15 := by
  decide +kernel

private theorem out8_5 : Bitmap.outgoing 8 v5 = 4294967297 := by
  decide +kernel

private theorem out8_4 : Bitmap.outgoing 8 v4 = 18446744073709551617 := by
  decide +kernel

private theorem out8_3 : Bitmap.outgoing 8 v3 = wideMask26 := by
  decide +kernel

private theorem out8_2 : Bitmap.outgoing 8 v2 = 340282366920938463463374607431768211457 := by
  decide +kernel

private theorem out8_1 : Bitmap.outgoing 8 v1 = wideMask55 := by
  decide +kernel

private theorem out8_0 : Bitmap.outgoing 8 v0 = 1 := by
  decide +kernel

theorem edges_ok_8 : Bitmap.Correct 8 edges5 :=
  Bitmap.cons_ok out8_0 (
  Bitmap.cons_ok out8_1 (
  Bitmap.cons_ok out8_2 (
  Bitmap.cons_ok out8_3 (
  Bitmap.cons_ok out8_4 (
  Bitmap.cons_ok out8_5 (
  Bitmap.cons_ok out8_6 (
  Bitmap.cons_ok out8_7 (
  Bitmap.cons_ok out8_8 (
  Bitmap.cons_ok out8_9 (
  Bitmap.cons_ok out8_10 (
  Bitmap.cons_ok out8_11 (
  Bitmap.cons_ok out8_12 (
  Bitmap.cons_ok out8_13 (
  Bitmap.cons_ok out8_14 (
  Bitmap.cons_ok out8_15 (
  Bitmap.cons_ok out8_16 (
  Bitmap.cons_ok out8_17 (
  Bitmap.cons_ok out8_18 (
  Bitmap.cons_ok out8_19 (
  Bitmap.cons_ok out8_20 (
  Bitmap.cons_ok out8_21 (
  Bitmap.cons_ok out8_22 (
  Bitmap.cons_ok out8_23 (
  Bitmap.cons_ok out8_24 (
  Bitmap.cons_ok out8_25 (
  Bitmap.cons_ok out8_26 (
  Bitmap.cons_ok out8_27 (
  Bitmap.cons_ok out8_28 (
  Bitmap.cons_ok out8_29 (
  Bitmap.cons_ok out8_30 (
  Bitmap.cons_ok out8_31 (
  Bitmap.cons_ok out8_32 (
  Bitmap.cons_ok out8_33 (
  Bitmap.cons_ok out8_34 (
  Bitmap.cons_ok out8_35 (
  Bitmap.cons_ok out8_36 (
  Bitmap.cons_ok out8_37 (
  Bitmap.cons_ok out8_38 (
  Bitmap.cons_ok out8_39 (
  Bitmap.cons_ok out8_40 (
  Bitmap.cons_ok out8_41 (
  Bitmap.cons_ok out8_42 (
  Bitmap.cons_ok out8_43 (
  Bitmap.cons_ok out8_44 (
  Bitmap.cons_ok out8_45 (
  Bitmap.cons_ok out8_46 (
  Bitmap.cons_ok out8_47 (
  Bitmap.cons_ok out8_48 (
  Bitmap.cons_ok out8_49 (
  Bitmap.cons_ok out8_50 (
  Bitmap.cons_ok out8_51 (
  Bitmap.cons_ok out8_52 (
  Bitmap.cons_ok out8_53 (
  Bitmap.cons_ok out8_54 (
  Bitmap.cons_ok out8_55 (
  Bitmap.cons_ok out8_56 (
  Bitmap.cons_ok out8_57 (
  Bitmap.cons_ok out8_58 (
  Bitmap.cons_ok out8_59 (
  Bitmap.cons_ok out8_60 (
  Bitmap.cons_ok out8_61 (
  Bitmap.cons_ok out8_62 (
  Bitmap.cons_ok out8_63 (
  Bitmap.cons_ok out8_64 (
  Bitmap.cons_ok out8_65 (
  Bitmap.cons_ok out8_66 (
  Bitmap.cons_ok out8_67 (
  Bitmap.cons_ok out8_68 (
  Bitmap.cons_ok out8_69 (
  Bitmap.nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end MarkerExact.Data
