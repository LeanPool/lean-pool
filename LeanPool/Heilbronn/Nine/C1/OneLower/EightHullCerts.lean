/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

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
noncomputable def coverTree1 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate221)

theorem tree_one_0_ok : checkTree (spec false (octWords.getD 0 [])) [] coverTree1 = true := by
  tree_decide

/-- The certificate of mode `one_each`, word 1. -/
noncomputable def coverTree43 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate222)

theorem tree_one_1_ok : checkTree (spec false (octWords.getD 1 [])) [] coverTree43 = true := by
  tree_decide

/-- The certificate of mode `one_each`, word 2. -/
noncomputable def coverTree86 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate223)

theorem tree_one_2_ok : checkTree (spec false (octWords.getD 2 [])) [] coverTree86 = true := by
  tree_decide

/-- The certificate of mode `one_each`, word 3. -/
noncomputable def coverTree118 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate224)

theorem tree_one_3_ok : checkTree (spec false (octWords.getD 3 [])) [] coverTree118 = true := by
  tree_decide

/-- The certificate of mode `one_each`, word 4. -/
noncomputable def coverTree148 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate225)

theorem tree_one_4_ok : checkTree (spec false (octWords.getD 4 [])) [] coverTree148 = true := by
  tree_decide

/-- The certificate of mode `one_each`, word 5. -/
noncomputable def coverTree180 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate226)

theorem tree_one_5_ok : checkTree (spec false (octWords.getD 5 [])) [] coverTree180 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 0. -/
noncomputable def coverTree2 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate227)

theorem tree_two_0_ok : checkTree (spec true (octWords.getD 0 [])) [] coverTree2 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 1. -/
noncomputable def coverTree44 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate228)

theorem tree_two_1_ok : checkTree (spec true (octWords.getD 1 [])) [] coverTree44 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 2. -/
noncomputable def coverTree87 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate229)

theorem tree_two_2_ok : checkTree (spec true (octWords.getD 2 [])) [] coverTree87 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 3. -/
noncomputable def coverTree119 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate230)

theorem tree_two_3_ok : checkTree (spec true (octWords.getD 3 [])) [] coverTree119 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 4. -/
noncomputable def coverTree149 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate231)

theorem tree_two_4_ok : checkTree (spec true (octWords.getD 4 [])) [] coverTree149 = true := by
  tree_decide

/-- The certificate of mode `two_top`, word 5. -/
noncomputable def coverTree181 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate232)

theorem tree_two_5_ok : checkTree (spec true (octWords.getD 5 [])) [] coverTree181 = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerEightHull.Model
