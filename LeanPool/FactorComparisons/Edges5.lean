/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Vertices

/-!
# Checking all outgoing marker edges in base 5

Each local equality checks all digit triples and both choices of the future flag by kernel
reduction. Their conjunction certifies the table edges5 for radix 5.
-/

@[expose] public section

namespace MarkerExact.Data

private theorem out5_69 : Bitmap.outgoing 5 v69 = wideMask94 := by
  decide +kernel

private theorem out5_68 : Bitmap.outgoing 5 v68 = wideMask90 := by
  decide +kernel

private theorem out5_67 : Bitmap.outgoing 5 v67 = wideMask43 := by
  decide +kernel

private theorem out5_66 : Bitmap.outgoing 5 v66 = wideMask6 := by
  decide +kernel

private theorem out5_65 : Bitmap.outgoing 5 v65 = wideMask41 := by
  decide +kernel

private theorem out5_64 : Bitmap.outgoing 5 v64 = wideMask4 := by
  decide +kernel

private theorem out5_63 : Bitmap.outgoing 5 v63 = wideMask80 := by
  decide +kernel

private theorem out5_62 : Bitmap.outgoing 5 v62 = wideMask4 := by
  decide +kernel

private theorem out5_61 : Bitmap.outgoing 5 v61 = wideMask54 := by
  decide +kernel

private theorem out5_60 : Bitmap.outgoing 5 v60 = wideMask25 := by
  decide +kernel

private theorem out5_59 : Bitmap.outgoing 5 v59 = wideMask72 := by
  decide +kernel

private theorem out5_58 : Bitmap.outgoing 5 v58 = wideMask14 := by
  decide +kernel

private theorem out5_57 : Bitmap.outgoing 5 v57 = wideMask35 := by
  decide +kernel

private theorem out5_56 : Bitmap.outgoing 5 v56 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out5_55 : Bitmap.outgoing 5 v55 = wideMask64 := by
  decide +kernel

private theorem out5_54 : Bitmap.outgoing 5 v54 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out5_53 : Bitmap.outgoing 5 v53 = wideMask86 := by
  decide +kernel

private theorem out5_52 : Bitmap.outgoing 5 v52 = wideMask13 := by
  decide +kernel

private theorem out5_51 : Bitmap.outgoing 5 v51 = wideMask12 := by
  decide +kernel

private theorem out5_50 : Bitmap.outgoing 5 v50 = wideMask69 := by
  decide +kernel

private theorem out5_49 : Bitmap.outgoing 5 v49 = wideMask12 := by
  decide +kernel

private theorem out5_48 : Bitmap.outgoing 5 v48 = wideMask83 := by
  decide +kernel

private theorem out5_47 : Bitmap.outgoing 5 v47 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out5_46 : Bitmap.outgoing 5 v46 = wideMask31 := by
  decide +kernel

private theorem out5_45 : Bitmap.outgoing 5 v45 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out5_44 : Bitmap.outgoing 5 v44 = wideMask62 := by
  decide +kernel

private theorem out5_43 : Bitmap.outgoing 5 v43 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out5_42 : Bitmap.outgoing 5 v42 = wideMask51 := by
  decide +kernel

private theorem out5_41 : Bitmap.outgoing 5 v41 = wideMask22 := by
  decide +kernel

private theorem out5_40 : Bitmap.outgoing 5 v40 = wideMask49 := by
  decide +kernel

private theorem out5_39 : Bitmap.outgoing 5 v39 = wideMask21 := by
  decide +kernel

private theorem out5_38 : Bitmap.outgoing 5 v38 = wideMask21 := by
  decide +kernel

private theorem out5_37 : Bitmap.outgoing 5 v37 = wideMask33 := by
  decide +kernel

private theorem out5_36 : Bitmap.outgoing 5 v36 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out5_35 : Bitmap.outgoing 5 v35 = wideMask31 := by
  decide +kernel

private theorem out5_34 : Bitmap.outgoing 5 v34 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out5_33 : Bitmap.outgoing 5 v33 = wideMask62 := by
  decide +kernel

private theorem out5_32 : Bitmap.outgoing 5 v32 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out5_31 : Bitmap.outgoing 5 v31 = wideMask77 := by
  decide +kernel

private theorem out5_30 : Bitmap.outgoing 5 v30 = 1199038364791120855061 := by
  decide +kernel

private theorem out5_29 : Bitmap.outgoing 5 v29 = wideMask37 := by
  decide +kernel

private theorem out5_28 : Bitmap.outgoing 5 v28 = 348789426093961925049958972617562416742661 := by
  decide +kernel

private theorem out5_27 : Bitmap.outgoing 5 v27 = wideMask74 := by
  decide +kernel

private theorem out5_26 : Bitmap.outgoing 5 v26 = 5 := by
  decide +kernel

private theorem out5_25 : Bitmap.outgoing 5 v25 = wideMask46 := by
  decide +kernel

private theorem out5_24 : Bitmap.outgoing 5 v24 = wideMask17 := by
  decide +kernel

private theorem out5_23 : Bitmap.outgoing 5 v23 = wideMask27 := by
  decide +kernel

private theorem out5_22 : Bitmap.outgoing 5 v22 = 5784800237655953878877368326340059594769 := by
  decide +kernel

private theorem out5_21 : Bitmap.outgoing 5 v21 = wideMask56 := by
  decide +kernel

private theorem out5_20 : Bitmap.outgoing 5 v20 = 17 := by
  decide +kernel

private theorem out5_19 : Bitmap.outgoing 5 v19 = wideMask67 := by
  decide +kernel

private theorem out5_18 : Bitmap.outgoing 5 v18 = 309485028268089142451109889 := by
  decide +kernel

private theorem out5_17 : Bitmap.outgoing 5 v17 = wideMask7 := by
  decide +kernel

private theorem out5_16 : Bitmap.outgoing 5 v16 = wideMask65 := by
  decide +kernel

private theorem out5_15 : Bitmap.outgoing 5 v15 = 16777217 := by
  decide +kernel

private theorem out5_14 : Bitmap.outgoing 5 v14 = wideMask59 := by
  decide +kernel

private theorem out5_13 : Bitmap.outgoing 5 v13 = 4740813226943354765569 := by
  decide +kernel

private theorem out5_12 : Bitmap.outgoing 5 v12 = wideMask28 := by
  decide +kernel

private theorem out5_11 : Bitmap.outgoing 5 v11 = 87452568298681185110087274109964430344449 := by
  decide +kernel

private theorem out5_10 : Bitmap.outgoing 5 v10 = wideMask57 := by
  decide +kernel

private theorem out5_9 : Bitmap.outgoing 5 v9 = 257 := by
  decide +kernel

private theorem out5_8 : Bitmap.outgoing 5 v8 = 79228162532711081671548469249 := by
  decide +kernel

private theorem out5_7 : Bitmap.outgoing 5 v7 = wideMask44 := by
  decide +kernel

private theorem out5_6 : Bitmap.outgoing 5 v6 = wideMask15 := by
  decide +kernel

private theorem out5_5 : Bitmap.outgoing 5 v5 = 4294967297 := by
  decide +kernel

private theorem out5_4 : Bitmap.outgoing 5 v4 = 18446744073709551617 := by
  decide +kernel

private theorem out5_3 : Bitmap.outgoing 5 v3 = wideMask26 := by
  decide +kernel

private theorem out5_2 : Bitmap.outgoing 5 v2 = 340282366920938463463374607431768211457 := by
  decide +kernel

private theorem out5_1 : Bitmap.outgoing 5 v1 = wideMask55 := by
  decide +kernel

private theorem out5_0 : Bitmap.outgoing 5 v0 = 1 := by
  decide +kernel

theorem edges_ok_5 : Bitmap.Correct 5 edges5 :=
  Bitmap.cons_ok out5_0 (
  Bitmap.cons_ok out5_1 (
  Bitmap.cons_ok out5_2 (
  Bitmap.cons_ok out5_3 (
  Bitmap.cons_ok out5_4 (
  Bitmap.cons_ok out5_5 (
  Bitmap.cons_ok out5_6 (
  Bitmap.cons_ok out5_7 (
  Bitmap.cons_ok out5_8 (
  Bitmap.cons_ok out5_9 (
  Bitmap.cons_ok out5_10 (
  Bitmap.cons_ok out5_11 (
  Bitmap.cons_ok out5_12 (
  Bitmap.cons_ok out5_13 (
  Bitmap.cons_ok out5_14 (
  Bitmap.cons_ok out5_15 (
  Bitmap.cons_ok out5_16 (
  Bitmap.cons_ok out5_17 (
  Bitmap.cons_ok out5_18 (
  Bitmap.cons_ok out5_19 (
  Bitmap.cons_ok out5_20 (
  Bitmap.cons_ok out5_21 (
  Bitmap.cons_ok out5_22 (
  Bitmap.cons_ok out5_23 (
  Bitmap.cons_ok out5_24 (
  Bitmap.cons_ok out5_25 (
  Bitmap.cons_ok out5_26 (
  Bitmap.cons_ok out5_27 (
  Bitmap.cons_ok out5_28 (
  Bitmap.cons_ok out5_29 (
  Bitmap.cons_ok out5_30 (
  Bitmap.cons_ok out5_31 (
  Bitmap.cons_ok out5_32 (
  Bitmap.cons_ok out5_33 (
  Bitmap.cons_ok out5_34 (
  Bitmap.cons_ok out5_35 (
  Bitmap.cons_ok out5_36 (
  Bitmap.cons_ok out5_37 (
  Bitmap.cons_ok out5_38 (
  Bitmap.cons_ok out5_39 (
  Bitmap.cons_ok out5_40 (
  Bitmap.cons_ok out5_41 (
  Bitmap.cons_ok out5_42 (
  Bitmap.cons_ok out5_43 (
  Bitmap.cons_ok out5_44 (
  Bitmap.cons_ok out5_45 (
  Bitmap.cons_ok out5_46 (
  Bitmap.cons_ok out5_47 (
  Bitmap.cons_ok out5_48 (
  Bitmap.cons_ok out5_49 (
  Bitmap.cons_ok out5_50 (
  Bitmap.cons_ok out5_51 (
  Bitmap.cons_ok out5_52 (
  Bitmap.cons_ok out5_53 (
  Bitmap.cons_ok out5_54 (
  Bitmap.cons_ok out5_55 (
  Bitmap.cons_ok out5_56 (
  Bitmap.cons_ok out5_57 (
  Bitmap.cons_ok out5_58 (
  Bitmap.cons_ok out5_59 (
  Bitmap.cons_ok out5_60 (
  Bitmap.cons_ok out5_61 (
  Bitmap.cons_ok out5_62 (
  Bitmap.cons_ok out5_63 (
  Bitmap.cons_ok out5_64 (
  Bitmap.cons_ok out5_65 (
  Bitmap.cons_ok out5_66 (
  Bitmap.cons_ok out5_67 (
  Bitmap.cons_ok out5_68 (
  Bitmap.cons_ok out5_69 (
  Bitmap.nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end MarkerExact.Data
