/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

public import LeanPool.Heilbronn.Nine.CertificateData.Block2

public import LeanPool.Heilbronn.Nine.C1.OneLower.EightHullModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # The twelve eight-hull certificates

Kernel checks of the certificates (1488 terms), one per mode and octagon word. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerEightHull.Model

open Heilbronn.CertificateData

open Cover C1OneLower

/-- The certificate of mode `one_each`, word 0. -/
noncomputable def tree_one_0 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate221)

theorem tree_one_0_ok : checkTree (spec false (octWords.getD 0 [])) [] tree_one_0 = true := by
  tree_decide

/-- The certificate of mode `one_each`, word 1. -/
noncomputable def tree_one_1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate222)

theorem tree_one_1_ok : checkTree (spec false (octWords.getD 1 [])) [] tree_one_1 = true := by
  tree_decide

/-- The certificate of mode `one_each`, word 2. -/
noncomputable def tree_one_2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate223)

theorem tree_one_2_ok : checkTree (spec false (octWords.getD 2 [])) [] tree_one_2 = true := by
  tree_decide

/-- The certificate of mode `one_each`, word 3. -/
noncomputable def tree_one_3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate224)

theorem tree_one_3_ok : checkTree (spec false (octWords.getD 3 [])) [] tree_one_3 = true := by
  tree_decide

/-- The certificate of mode `one_each`, word 4. -/
noncomputable def tree_one_4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate225)

theorem tree_one_4_ok : checkTree (spec false (octWords.getD 4 [])) [] tree_one_4 = true := by
  tree_decide

/-- The certificate of mode `one_each`, word 5. -/
noncomputable def tree_one_5 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate226)

theorem tree_one_5_ok : checkTree (spec false (octWords.getD 5 [])) [] tree_one_5 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 0. -/
noncomputable def tree_two_0 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate227)

theorem tree_two_0_ok : checkTree (spec true (octWords.getD 0 [])) [] tree_two_0 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 1. -/
noncomputable def tree_two_1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate228)

theorem tree_two_1_ok : checkTree (spec true (octWords.getD 1 [])) [] tree_two_1 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 2. -/
noncomputable def tree_two_2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate229)

theorem tree_two_2_ok : checkTree (spec true (octWords.getD 2 [])) [] tree_two_2 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 3. -/
noncomputable def tree_two_3 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate230)

theorem tree_two_3_ok : checkTree (spec true (octWords.getD 3 [])) [] tree_two_3 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 4. -/
noncomputable def tree_two_4 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate231)

theorem tree_two_4_ok : checkTree (spec true (octWords.getD 4 [])) [] tree_two_4 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 5. -/
noncomputable def tree_two_5 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate232)

theorem tree_two_5_ok : checkTree (spec true (octWords.getD 5 [])) [] tree_two_5 = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerEightHull.Model
