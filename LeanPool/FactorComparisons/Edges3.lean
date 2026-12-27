/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Vertices

/-!
# Checking all outgoing marker edges in base 3

Each local equality checks all digit triples and both choices of the future flag by kernel
reduction. Their conjunction certifies the table edges3 for radix 3.
-/

@[expose] public section

namespace MarkerExact.Data

private theorem out3_69 : Bitmap.outgoing 3 v69 = wideMask92 := by
  decide +kernel

private theorem out3_68 : Bitmap.outgoing 3 v68 = wideMask88 := by
  decide +kernel

private theorem out3_67 : Bitmap.outgoing 3 v67 = wideMask42 := by
  decide +kernel

private theorem out3_66 : Bitmap.outgoing 3 v66 = wideMask5 := by
  decide +kernel

private theorem out3_65 : Bitmap.outgoing 3 v65 = wideMask40 := by
  decide +kernel

private theorem out3_64 : Bitmap.outgoing 3 v64 = wideMask3 := by
  decide +kernel

private theorem out3_63 : Bitmap.outgoing 3 v63 = wideMask79 := by
  decide +kernel

private theorem out3_62 : Bitmap.outgoing 3 v62 = wideMask4 := by
  decide +kernel

private theorem out3_61 : Bitmap.outgoing 3 v61 = wideMask53 := by
  decide +kernel

private theorem out3_60 : Bitmap.outgoing 3 v60 = wideMask24 := by
  decide +kernel

private theorem out3_59 : Bitmap.outgoing 3 v59 = wideMask71 := by
  decide +kernel

private theorem out3_58 : Bitmap.outgoing 3 v58 = wideMask14 := by
  decide +kernel

private theorem out3_57 : Bitmap.outgoing 3 v57 = wideMask35 := by
  decide +kernel

private theorem out3_56 : Bitmap.outgoing 3 v56 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out3_55 : Bitmap.outgoing 3 v55 = wideMask64 := by
  decide +kernel

private theorem out3_54 : Bitmap.outgoing 3 v54 = 278691258508248601576503803486618165183283 := by
  decide +kernel

private theorem out3_53 : Bitmap.outgoing 3 v53 = wideMask85 := by
  decide +kernel

private theorem out3_52 : Bitmap.outgoing 3 v52 = wideMask13 := by
  decide +kernel

private theorem out3_51 : Bitmap.outgoing 3 v51 = wideMask12 := by
  decide +kernel

private theorem out3_50 : Bitmap.outgoing 3 v50 = wideMask69 := by
  decide +kernel

private theorem out3_49 : Bitmap.outgoing 3 v49 = wideMask12 := by
  decide +kernel

private theorem out3_48 : Bitmap.outgoing 3 v48 = wideMask82 := by
  decide +kernel

private theorem out3_47 : Bitmap.outgoing 3 v47 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out3_46 : Bitmap.outgoing 3 v46 = wideMask31 := by
  decide +kernel

private theorem out3_45 : Bitmap.outgoing 3 v45 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out3_44 : Bitmap.outgoing 3 v44 = wideMask62 := by
  decide +kernel

private theorem out3_43 : Bitmap.outgoing 3 v43 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out3_42 : Bitmap.outgoing 3 v42 = wideMask50 := by
  decide +kernel

private theorem out3_41 : Bitmap.outgoing 3 v41 = wideMask22 := by
  decide +kernel

private theorem out3_40 : Bitmap.outgoing 3 v40 = wideMask49 := by
  decide +kernel

private theorem out3_39 : Bitmap.outgoing 3 v39 = wideMask21 := by
  decide +kernel

private theorem out3_38 : Bitmap.outgoing 3 v38 = wideMask21 := by
  decide +kernel

private theorem out3_37 : Bitmap.outgoing 3 v37 = wideMask33 := by
  decide +kernel

private theorem out3_36 : Bitmap.outgoing 3 v36 = 262357704896043555344484262010723355329283 := by
  decide +kernel

private theorem out3_35 : Bitmap.outgoing 3 v35 = wideMask31 := by
  decide +kernel

private theorem out3_34 : Bitmap.outgoing 3 v34 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out3_33 : Bitmap.outgoing 3 v33 = wideMask62 := by
  decide +kernel

private theorem out3_32 : Bitmap.outgoing 3 v32 = 262357704896043555330261822329893291033347 := by
  decide +kernel

private theorem out3_31 : Bitmap.outgoing 3 v31 = wideMask76 := by
  decide +kernel

private theorem out3_30 : Bitmap.outgoing 3 v30 = 1199038364791120855061 := by
  decide +kernel

private theorem out3_29 : Bitmap.outgoing 3 v29 = wideMask37 := by
  decide +kernel

private theorem out3_28 : Bitmap.outgoing 3 v28 = 348789426093961925049958972617562416742661 := by
  decide +kernel

private theorem out3_27 : Bitmap.outgoing 3 v27 = wideMask74 := by
  decide +kernel

private theorem out3_26 : Bitmap.outgoing 3 v26 = 5 := by
  decide +kernel

private theorem out3_25 : Bitmap.outgoing 3 v25 = wideMask46 := by
  decide +kernel

private theorem out3_24 : Bitmap.outgoing 3 v24 = wideMask17 := by
  decide +kernel

private theorem out3_23 : Bitmap.outgoing 3 v23 = wideMask27 := by
  decide +kernel

private theorem out3_22 : Bitmap.outgoing 3 v22 = 5784800237655953878877368326340059594769 := by
  decide +kernel

private theorem out3_21 : Bitmap.outgoing 3 v21 = wideMask56 := by
  decide +kernel

private theorem out3_20 : Bitmap.outgoing 3 v20 = 17 := by
  decide +kernel

private theorem out3_19 : Bitmap.outgoing 3 v19 = wideMask67 := by
  decide +kernel

private theorem out3_18 : Bitmap.outgoing 3 v18 = 309485028268089142451109889 := by
  decide +kernel

private theorem out3_17 : Bitmap.outgoing 3 v17 = wideMask7 := by
  decide +kernel

private theorem out3_16 : Bitmap.outgoing 3 v16 = wideMask65 := by
  decide +kernel

private theorem out3_15 : Bitmap.outgoing 3 v15 = 16777217 := by
  decide +kernel

private theorem out3_14 : Bitmap.outgoing 3 v14 = wideMask59 := by
  decide +kernel

private theorem out3_13 : Bitmap.outgoing 3 v13 = 4740813226943354765569 := by
  decide +kernel

private theorem out3_12 : Bitmap.outgoing 3 v12 = wideMask28 := by
  decide +kernel

private theorem out3_11 : Bitmap.outgoing 3 v11 = 87452568298681185110087274109964430344449 := by
  decide +kernel

private theorem out3_10 : Bitmap.outgoing 3 v10 = wideMask57 := by
  decide +kernel

private theorem out3_9 : Bitmap.outgoing 3 v9 = 257 := by
  decide +kernel

private theorem out3_8 : Bitmap.outgoing 3 v8 = 79228162532711081671548469249 := by
  decide +kernel

private theorem out3_7 : Bitmap.outgoing 3 v7 = wideMask44 := by
  decide +kernel

private theorem out3_6 : Bitmap.outgoing 3 v6 = wideMask15 := by
  decide +kernel

private theorem out3_5 : Bitmap.outgoing 3 v5 = 4294967297 := by
  decide +kernel

private theorem out3_4 : Bitmap.outgoing 3 v4 = 18446744073709551617 := by
  decide +kernel

private theorem out3_3 : Bitmap.outgoing 3 v3 = wideMask26 := by
  decide +kernel

private theorem out3_2 : Bitmap.outgoing 3 v2 = 340282366920938463463374607431768211457 := by
  decide +kernel

private theorem out3_1 : Bitmap.outgoing 3 v1 = wideMask55 := by
  decide +kernel

private theorem out3_0 : Bitmap.outgoing 3 v0 = 1 := by
  decide +kernel

theorem edges_ok_3 : Bitmap.Correct 3 edges3 :=
  Bitmap.cons_ok out3_0 (
  Bitmap.cons_ok out3_1 (
  Bitmap.cons_ok out3_2 (
  Bitmap.cons_ok out3_3 (
  Bitmap.cons_ok out3_4 (
  Bitmap.cons_ok out3_5 (
  Bitmap.cons_ok out3_6 (
  Bitmap.cons_ok out3_7 (
  Bitmap.cons_ok out3_8 (
  Bitmap.cons_ok out3_9 (
  Bitmap.cons_ok out3_10 (
  Bitmap.cons_ok out3_11 (
  Bitmap.cons_ok out3_12 (
  Bitmap.cons_ok out3_13 (
  Bitmap.cons_ok out3_14 (
  Bitmap.cons_ok out3_15 (
  Bitmap.cons_ok out3_16 (
  Bitmap.cons_ok out3_17 (
  Bitmap.cons_ok out3_18 (
  Bitmap.cons_ok out3_19 (
  Bitmap.cons_ok out3_20 (
  Bitmap.cons_ok out3_21 (
  Bitmap.cons_ok out3_22 (
  Bitmap.cons_ok out3_23 (
  Bitmap.cons_ok out3_24 (
  Bitmap.cons_ok out3_25 (
  Bitmap.cons_ok out3_26 (
  Bitmap.cons_ok out3_27 (
  Bitmap.cons_ok out3_28 (
  Bitmap.cons_ok out3_29 (
  Bitmap.cons_ok out3_30 (
  Bitmap.cons_ok out3_31 (
  Bitmap.cons_ok out3_32 (
  Bitmap.cons_ok out3_33 (
  Bitmap.cons_ok out3_34 (
  Bitmap.cons_ok out3_35 (
  Bitmap.cons_ok out3_36 (
  Bitmap.cons_ok out3_37 (
  Bitmap.cons_ok out3_38 (
  Bitmap.cons_ok out3_39 (
  Bitmap.cons_ok out3_40 (
  Bitmap.cons_ok out3_41 (
  Bitmap.cons_ok out3_42 (
  Bitmap.cons_ok out3_43 (
  Bitmap.cons_ok out3_44 (
  Bitmap.cons_ok out3_45 (
  Bitmap.cons_ok out3_46 (
  Bitmap.cons_ok out3_47 (
  Bitmap.cons_ok out3_48 (
  Bitmap.cons_ok out3_49 (
  Bitmap.cons_ok out3_50 (
  Bitmap.cons_ok out3_51 (
  Bitmap.cons_ok out3_52 (
  Bitmap.cons_ok out3_53 (
  Bitmap.cons_ok out3_54 (
  Bitmap.cons_ok out3_55 (
  Bitmap.cons_ok out3_56 (
  Bitmap.cons_ok out3_57 (
  Bitmap.cons_ok out3_58 (
  Bitmap.cons_ok out3_59 (
  Bitmap.cons_ok out3_60 (
  Bitmap.cons_ok out3_61 (
  Bitmap.cons_ok out3_62 (
  Bitmap.cons_ok out3_63 (
  Bitmap.cons_ok out3_64 (
  Bitmap.cons_ok out3_65 (
  Bitmap.cons_ok out3_66 (
  Bitmap.cons_ok out3_67 (
  Bitmap.cons_ok out3_68 (
  Bitmap.cons_ok out3_69 (
  Bitmap.nil_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end MarkerExact.Data
