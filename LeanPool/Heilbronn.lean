/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.
-- The upstream license also records "Copyright 2026 vltanh".

public import LeanPool.Heilbronn.Nine.Uniqueness

/-!
# The Heilbronn triangle problem for nine points in the unit square

Source: url:https://github.com/vltanh/lean4-heilbronn/tree/a405d9b79c16eb34dc1c199b765d69231c7d17cf
Authors: The-Anh Vu-Le
Status: verified
Main declarations: `Heilbronn.Nine.optimal_value`, `Heilbronn.Nine.heilbronn_number`,
  `Heilbronn.Nine.optimal_configurations`
Tags: discrete-geometry, extremal-geometry, polynomial-certificates
MSC: 52C10, 52A40
-/
