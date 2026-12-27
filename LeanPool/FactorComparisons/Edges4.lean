/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Vertices

/-!
# Checking all outgoing marker edges in base 4

Each local equality checks all digit triples and both choices of the future flag by kernel
reduction. Their conjunction certifies the table edges4 for radix 4.
-/

@[expose] public section

namespace MarkerExact.Data

private theorem out4_69 : Bitmap.outgoing 4 v69 = wideMask93 := by
  decide +kernel

private theorem out4_68 : Bitmap.outgoing 4 v68 = wideMask89 := by
  decide +kernel

private theorem out4_67 : Bitmap.outgoing 4 v67 = wideMask43 := by
  decide +kernel

private theorem out4_66 : Bitmap.outgoing 4 v66 = wideMask6 := by
  decide +kernel

private theorem out4_65 : Bitmap.outgoing 4 v65 = wideMask41 := by
  decide +kernel

private theorem out4_64 : Bitmap.outgoing 4 v64 = wideMask4 := by
  decide +kernel

private theorem out4_63 : Bitmap.outgoing 4 v63 = wideMask80 := by
  decide +kernel

private theorem out4_62 : Bitmap.outgoing 4 v62 = wideMask4 := by
  decide +kernel

private theorem out4_61 : Bitmap.outgoing 4 v61 = wideMask54 := by
  decide +kernel

private theorem out4_60 : Bitmap.outgoing 4 v60 = wideMask25 := by
  decide +kernel

private theorem out4_59 : Bitmap.outgoing 4 v59 = wideMask72 := by
  decide +kernel

private theorem out4_58 : Bitmap.outgoing 4 v58 = wideMask14 := by
  decide +kernel

private theorem out4_57 : Bitmap.outgoing 4 v57 = wideMask35 := by
  decide +kernel

private theorem out4_56 : Bitmap.outgoing 4 v56 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out4_55 : Bitmap.outgoing 4 v55 = wideMask64 := by
  decide +kernel

private theorem out4_54 : Bitmap.outgoing 4 v54 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out4_53 : Bitmap.outgoing 4 v53 = wideMask86 := by
  decide +kernel

private theorem out4_52 : Bitmap.outgoing 4 v52 = wideMask13 := by
  decide +kernel

private theorem out4_51 : Bitmap.outgoing 4 v51 = wideMask12 := by
  decide +kernel

private theorem out4_50 : Bitmap.outgoing 4 v50 = wideMask69 := by
  decide +kernel

private theorem out4_49 : Bitmap.outgoing 4 v49 = wideMask12 := by
  decide +kernel

private theorem out4_48 : Bitmap.outgoing 4 v48 = wideMask83 := by
  decide +kernel

private theorem out4_47 : Bitmap.outgoing 4 v47 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out4_46 : Bitmap.outgoing 4 v46 = wideMask31 := by
  decide +kernel

private theorem out4_45 : Bitmap.outgoing 4 v45 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out4_44 : Bitmap.outgoing 4 v44 = wideMask62 := by
  decide +kernel

private theorem out4_43 : Bitmap.outgoing 4 v43 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out4_42 : Bitmap.outgoing 4 v42 = wideMask51 := by
  decide +kernel

private theorem out4_41 : Bitmap.outgoing 4 v41 = wideMask22 := by
  decide +kernel

private theorem out4_40 : Bitmap.outgoing 4 v40 = wideMask49 := by
  decide +kernel

private theorem out4_39 : Bitmap.outgoing 4 v39 = wideMask21 := by
  decide +kernel

private theorem out4_38 : Bitmap.outgoing 4 v38 = wideMask21 := by
  decide +kernel

private theorem out4_37 : Bitmap.outgoing 4 v37 = wideMask33 := by
  decide +kernel

private theorem out4_36 : Bitmap.outgoing 4 v36 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out4_35 : Bitmap.outgoing 4 v35 = wideMask31 := by
  decide +kernel

private theorem out4_34 : Bitmap.outgoing 4 v34 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out4_33 : Bitmap.outgoing 4 v33 = wideMask62 := by
  decide +kernel

private theorem out4_32 : Bitmap.outgoing 4 v32 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out4_31 : Bitmap.outgoing 4 v31 = wideMask77 := by
  decide +kernel

private theorem out4_30 : Bitmap.outgoing 4 v30 = 1199038364791120855061 := by
  decide +kernel

private theorem out4_29 : Bitmap.outgoing 4 v29 = wideMask37 := by
  decide +kernel

private theorem out4_28 : Bitmap.outgoing 4 v28 = 348789426093961925049958972617562416742661 := by
  decide +kernel

private theorem out4_27 : Bitmap.outgoing 4 v27 = wideMask74 := by
  decide +kernel

private theorem out4_26 : Bitmap.outgoing 4 v26 = 5 := by
  decide +kernel

private theorem out4_25 : Bitmap.outgoing 4 v25 = wideMask46 := by
  decide +kernel

private theorem out4_24 : Bitmap.outgoing 4 v24 = wideMask17 := by
  decide +kernel

private theorem out4_23 : Bitmap.outgoing 4 v23 = wideMask27 := by
  decide +kernel

private theorem out4_22 : Bitmap.outgoing 4 v22 = 5784800237655953878877368326340059594769 := by
  decide +kernel

private theorem out4_21 : Bitmap.outgoing 4 v21 = wideMask56 := by
  decide +kernel

private theorem out4_20 : Bitmap.outgoing 4 v20 = 17 := by
  decide +kernel

private theorem out4_19 : Bitmap.outgoing 4 v19 = wideMask67 := by
  decide +kernel

private theorem out4_18 : Bitmap.outgoing 4 v18 = 309485028268089142451109889 := by
  decide +kernel

private theorem out4_17 : Bitmap.outgoing 4 v17 = wideMask7 := by
  decide +kernel

private theorem out4_16 : Bitmap.outgoing 4 v16 = wideMask65 := by
  decide +kernel

private theorem out4_15 : Bitmap.outgoing 4 v15 = 16777217 := by
  decide +kernel

private theorem out4_14 : Bitmap.outgoing 4 v14 = wideMask59 := by
  decide +kernel

private theorem out4_13 : Bitmap.outgoing 4 v13 = 4740813226943354765569 := by
  decide +kernel

private theorem out4_12 : Bitmap.outgoing 4 v12 = wideMask28 := by
  decide +kernel

private theorem out4_11 : Bitmap.outgoing 4 v11 = 87452568298681185110087274109964430344449 := by
  decide +kernel

private theorem out4_10 : Bitmap.outgoing 4 v10 = wideMask57 := by
  decide +kernel

private theorem out4_9 : Bitmap.outgoing 4 v9 = 257 := by
  decide +kernel

private theorem out4_8 : Bitmap.outgoing 4 v8 = 79228162532711081671548469249 := by
  decide +kernel

private theorem out4_7 : Bitmap.outgoing 4 v7 = wideMask44 := by
  decide +kernel

private theorem out4_6 : Bitmap.outgoing 4 v6 = wideMask15 := by
  decide +kernel

private theorem out4_5 : Bitmap.outgoing 4 v5 = 4294967297 := by
  decide +kernel

private theorem out4_4 : Bitmap.outgoing 4 v4 = 18446744073709551617 := by
  decide +kernel

private theorem out4_3 : Bitmap.outgoing 4 v3 = wideMask26 := by
  decide +kernel

private theorem out4_2 : Bitmap.outgoing 4 v2 = 340282366920938463463374607431768211457 := by
  decide +kernel

private theorem out4_1 : Bitmap.outgoing 4 v1 = wideMask55 := by
  decide +kernel

private theorem out4_0 : Bitmap.outgoing 4 v0 = 1 := by
  decide +kernel

theorem edges_ok_4 : Bitmap.Correct 4 edges4 :=
  Bitmap.cons_ok out4_0 (
  Bitmap.cons_ok out4_1 (
  Bitmap.cons_ok out4_2 (
  Bitmap.cons_ok out4_3 (
  Bitmap.cons_ok out4_4 (
  Bitmap.cons_ok out4_5 (
  Bitmap.cons_ok out4_6 (
  Bitmap.cons_ok out4_7 (
  Bitmap.cons_ok out4_8 (
  Bitmap.cons_ok out4_9 (
  Bitmap.cons_ok out4_10 (
  Bitmap.cons_ok out4_11 (
  Bitmap.cons_ok out4_12 (
  Bitmap.cons_ok out4_13 (
  Bitmap.cons_ok out4_14 (
  Bitmap.cons_ok out4_15 (
  Bitmap.cons_ok out4_16 (
  Bitmap.cons_ok out4_17 (
  Bitmap.cons_ok out4_18 (
  Bitmap.cons_ok out4_19 (
  Bitmap.cons_ok out4_20 (
  Bitmap.cons_ok out4_21 (
  Bitmap.cons_ok out4_22 (
  Bitmap.cons_ok out4_23 (
  Bitmap.cons_ok out4_24 (
  Bitmap.cons_ok out4_25 (
  Bitmap.cons_ok out4_26 (
  Bitmap.cons_ok out4_27 (
  Bitmap.cons_ok out4_28 (
  Bitmap.cons_ok out4_29 (
  Bitmap.cons_ok out4_30 (
  Bitmap.cons_ok out4_31 (
  Bitmap.cons_ok out4_32 (
  Bitmap.cons_ok out4_33 (
  Bitmap.cons_ok out4_34 (
  Bitmap.cons_ok out4_35 (
  Bitmap.cons_ok out4_36 (
  Bitmap.cons_ok out4_37 (
  Bitmap.cons_ok out4_38 (
  Bitmap.cons_ok out4_39 (
  Bitmap.cons_ok out4_40 (
  Bitmap.cons_ok out4_41 (
  Bitmap.cons_ok out4_42 (
  Bitmap.cons_ok out4_43 (
  Bitmap.cons_ok out4_44 (
  Bitmap.cons_ok out4_45 (
  Bitmap.cons_ok out4_46 (
  Bitmap.cons_ok out4_47 (
  Bitmap.cons_ok out4_48 (
  Bitmap.cons_ok out4_49 (
  Bitmap.cons_ok out4_50 (
  Bitmap.cons_ok out4_51 (
  Bitmap.cons_ok out4_52 (
  Bitmap.cons_ok out4_53 (
  Bitmap.cons_ok out4_54 (
  Bitmap.cons_ok out4_55 (
  Bitmap.cons_ok out4_56 (
  Bitmap.cons_ok out4_57 (
  Bitmap.cons_ok out4_58 (
  Bitmap.cons_ok out4_59 (
  Bitmap.cons_ok out4_60 (
  Bitmap.cons_ok out4_61 (
  Bitmap.cons_ok out4_62 (
  Bitmap.cons_ok out4_63 (
  Bitmap.cons_ok out4_64 (
  Bitmap.cons_ok out4_65 (
  Bitmap.cons_ok out4_66 (
  Bitmap.cons_ok out4_67 (
  Bitmap.cons_ok out4_68 (
  Bitmap.cons_ok out4_69 (
  Bitmap.nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end MarkerExact.Data
