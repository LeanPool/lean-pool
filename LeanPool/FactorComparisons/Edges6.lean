/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Vertices

/-!
# Checking all outgoing marker edges in base 6

Each local equality checks all digit triples and both choices of the future flag by kernel
reduction. Their conjunction certifies the table edges5 for radix 6.
-/

@[expose] public section

namespace MarkerExact.Data

private theorem out6_69 : Bitmap.outgoing 6 v69 = wideMask94 := by
  decide +kernel

private theorem out6_68 : Bitmap.outgoing 6 v68 = wideMask90 := by
  decide +kernel

private theorem out6_67 : Bitmap.outgoing 6 v67 = wideMask43 := by
  decide +kernel

private theorem out6_66 : Bitmap.outgoing 6 v66 = wideMask6 := by
  decide +kernel

private theorem out6_65 : Bitmap.outgoing 6 v65 = wideMask41 := by
  decide +kernel

private theorem out6_64 : Bitmap.outgoing 6 v64 = wideMask4 := by
  decide +kernel

private theorem out6_63 : Bitmap.outgoing 6 v63 = wideMask80 := by
  decide +kernel

private theorem out6_62 : Bitmap.outgoing 6 v62 = wideMask4 := by
  decide +kernel

private theorem out6_61 : Bitmap.outgoing 6 v61 = wideMask54 := by
  decide +kernel

private theorem out6_60 : Bitmap.outgoing 6 v60 = wideMask25 := by
  decide +kernel

private theorem out6_59 : Bitmap.outgoing 6 v59 = wideMask72 := by
  decide +kernel

private theorem out6_58 : Bitmap.outgoing 6 v58 = wideMask14 := by
  decide +kernel

private theorem out6_57 : Bitmap.outgoing 6 v57 = wideMask35 := by
  decide +kernel

private theorem out6_56 : Bitmap.outgoing 6 v56 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out6_55 : Bitmap.outgoing 6 v55 = wideMask64 := by
  decide +kernel

private theorem out6_54 : Bitmap.outgoing 6 v54 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out6_53 : Bitmap.outgoing 6 v53 = wideMask86 := by
  decide +kernel

private theorem out6_52 : Bitmap.outgoing 6 v52 = wideMask13 := by
  decide +kernel

private theorem out6_51 : Bitmap.outgoing 6 v51 = wideMask12 := by
  decide +kernel

private theorem out6_50 : Bitmap.outgoing 6 v50 = wideMask69 := by
  decide +kernel

private theorem out6_49 : Bitmap.outgoing 6 v49 = wideMask12 := by
  decide +kernel

private theorem out6_48 : Bitmap.outgoing 6 v48 = wideMask83 := by
  decide +kernel

private theorem out6_47 : Bitmap.outgoing 6 v47 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out6_46 : Bitmap.outgoing 6 v46 = wideMask31 := by
  decide +kernel

private theorem out6_45 : Bitmap.outgoing 6 v45 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out6_44 : Bitmap.outgoing 6 v44 = wideMask62 := by
  decide +kernel

private theorem out6_43 : Bitmap.outgoing 6 v43 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out6_42 : Bitmap.outgoing 6 v42 = wideMask51 := by
  decide +kernel

private theorem out6_41 : Bitmap.outgoing 6 v41 = wideMask22 := by
  decide +kernel

private theorem out6_40 : Bitmap.outgoing 6 v40 = wideMask49 := by
  decide +kernel

private theorem out6_39 : Bitmap.outgoing 6 v39 = wideMask21 := by
  decide +kernel

private theorem out6_38 : Bitmap.outgoing 6 v38 = wideMask21 := by
  decide +kernel

private theorem out6_37 : Bitmap.outgoing 6 v37 = wideMask33 := by
  decide +kernel

private theorem out6_36 : Bitmap.outgoing 6 v36 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out6_35 : Bitmap.outgoing 6 v35 = wideMask31 := by
  decide +kernel

private theorem out6_34 : Bitmap.outgoing 6 v34 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out6_33 : Bitmap.outgoing 6 v33 = wideMask62 := by
  decide +kernel

private theorem out6_32 : Bitmap.outgoing 6 v32 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out6_31 : Bitmap.outgoing 6 v31 = wideMask77 := by
  decide +kernel

private theorem out6_30 : Bitmap.outgoing 6 v30 = 1199038364791120855061 := by
  decide +kernel

private theorem out6_29 : Bitmap.outgoing 6 v29 = wideMask37 := by
  decide +kernel

private theorem out6_28 : Bitmap.outgoing 6 v28 = 348789426093961925049958972617562416742661 := by
  decide +kernel

private theorem out6_27 : Bitmap.outgoing 6 v27 = wideMask74 := by
  decide +kernel

private theorem out6_26 : Bitmap.outgoing 6 v26 = 5 := by
  decide +kernel

private theorem out6_25 : Bitmap.outgoing 6 v25 = wideMask46 := by
  decide +kernel

private theorem out6_24 : Bitmap.outgoing 6 v24 = wideMask17 := by
  decide +kernel

private theorem out6_23 : Bitmap.outgoing 6 v23 = wideMask27 := by
  decide +kernel

private theorem out6_22 : Bitmap.outgoing 6 v22 = 5784800237655953878877368326340059594769 := by
  decide +kernel

private theorem out6_21 : Bitmap.outgoing 6 v21 = wideMask56 := by
  decide +kernel

private theorem out6_20 : Bitmap.outgoing 6 v20 = 17 := by
  decide +kernel

private theorem out6_19 : Bitmap.outgoing 6 v19 = wideMask67 := by
  decide +kernel

private theorem out6_18 : Bitmap.outgoing 6 v18 = 309485028268089142451109889 := by
  decide +kernel

private theorem out6_17 : Bitmap.outgoing 6 v17 = wideMask7 := by
  decide +kernel

private theorem out6_16 : Bitmap.outgoing 6 v16 = wideMask65 := by
  decide +kernel

private theorem out6_15 : Bitmap.outgoing 6 v15 = 16777217 := by
  decide +kernel

private theorem out6_14 : Bitmap.outgoing 6 v14 = wideMask59 := by
  decide +kernel

private theorem out6_13 : Bitmap.outgoing 6 v13 = 4740813226943354765569 := by
  decide +kernel

private theorem out6_12 : Bitmap.outgoing 6 v12 = wideMask28 := by
  decide +kernel

private theorem out6_11 : Bitmap.outgoing 6 v11 = 87452568298681185110087274109964430344449 := by
  decide +kernel

private theorem out6_10 : Bitmap.outgoing 6 v10 = wideMask57 := by
  decide +kernel

private theorem out6_9 : Bitmap.outgoing 6 v9 = 257 := by
  decide +kernel

private theorem out6_8 : Bitmap.outgoing 6 v8 = 79228162532711081671548469249 := by
  decide +kernel

private theorem out6_7 : Bitmap.outgoing 6 v7 = wideMask44 := by
  decide +kernel

private theorem out6_6 : Bitmap.outgoing 6 v6 = wideMask15 := by
  decide +kernel

private theorem out6_5 : Bitmap.outgoing 6 v5 = 4294967297 := by
  decide +kernel

private theorem out6_4 : Bitmap.outgoing 6 v4 = 18446744073709551617 := by
  decide +kernel

private theorem out6_3 : Bitmap.outgoing 6 v3 = wideMask26 := by
  decide +kernel

private theorem out6_2 : Bitmap.outgoing 6 v2 = 340282366920938463463374607431768211457 := by
  decide +kernel

private theorem out6_1 : Bitmap.outgoing 6 v1 = wideMask55 := by
  decide +kernel

private theorem out6_0 : Bitmap.outgoing 6 v0 = 1 := by
  decide +kernel

theorem edges_ok_6 : Bitmap.Correct 6 edges5 :=
  Bitmap.cons_ok out6_0 (
  Bitmap.cons_ok out6_1 (
  Bitmap.cons_ok out6_2 (
  Bitmap.cons_ok out6_3 (
  Bitmap.cons_ok out6_4 (
  Bitmap.cons_ok out6_5 (
  Bitmap.cons_ok out6_6 (
  Bitmap.cons_ok out6_7 (
  Bitmap.cons_ok out6_8 (
  Bitmap.cons_ok out6_9 (
  Bitmap.cons_ok out6_10 (
  Bitmap.cons_ok out6_11 (
  Bitmap.cons_ok out6_12 (
  Bitmap.cons_ok out6_13 (
  Bitmap.cons_ok out6_14 (
  Bitmap.cons_ok out6_15 (
  Bitmap.cons_ok out6_16 (
  Bitmap.cons_ok out6_17 (
  Bitmap.cons_ok out6_18 (
  Bitmap.cons_ok out6_19 (
  Bitmap.cons_ok out6_20 (
  Bitmap.cons_ok out6_21 (
  Bitmap.cons_ok out6_22 (
  Bitmap.cons_ok out6_23 (
  Bitmap.cons_ok out6_24 (
  Bitmap.cons_ok out6_25 (
  Bitmap.cons_ok out6_26 (
  Bitmap.cons_ok out6_27 (
  Bitmap.cons_ok out6_28 (
  Bitmap.cons_ok out6_29 (
  Bitmap.cons_ok out6_30 (
  Bitmap.cons_ok out6_31 (
  Bitmap.cons_ok out6_32 (
  Bitmap.cons_ok out6_33 (
  Bitmap.cons_ok out6_34 (
  Bitmap.cons_ok out6_35 (
  Bitmap.cons_ok out6_36 (
  Bitmap.cons_ok out6_37 (
  Bitmap.cons_ok out6_38 (
  Bitmap.cons_ok out6_39 (
  Bitmap.cons_ok out6_40 (
  Bitmap.cons_ok out6_41 (
  Bitmap.cons_ok out6_42 (
  Bitmap.cons_ok out6_43 (
  Bitmap.cons_ok out6_44 (
  Bitmap.cons_ok out6_45 (
  Bitmap.cons_ok out6_46 (
  Bitmap.cons_ok out6_47 (
  Bitmap.cons_ok out6_48 (
  Bitmap.cons_ok out6_49 (
  Bitmap.cons_ok out6_50 (
  Bitmap.cons_ok out6_51 (
  Bitmap.cons_ok out6_52 (
  Bitmap.cons_ok out6_53 (
  Bitmap.cons_ok out6_54 (
  Bitmap.cons_ok out6_55 (
  Bitmap.cons_ok out6_56 (
  Bitmap.cons_ok out6_57 (
  Bitmap.cons_ok out6_58 (
  Bitmap.cons_ok out6_59 (
  Bitmap.cons_ok out6_60 (
  Bitmap.cons_ok out6_61 (
  Bitmap.cons_ok out6_62 (
  Bitmap.cons_ok out6_63 (
  Bitmap.cons_ok out6_64 (
  Bitmap.cons_ok out6_65 (
  Bitmap.cons_ok out6_66 (
  Bitmap.cons_ok out6_67 (
  Bitmap.cons_ok out6_68 (
  Bitmap.cons_ok out6_69 (
  Bitmap.nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end MarkerExact.Data
