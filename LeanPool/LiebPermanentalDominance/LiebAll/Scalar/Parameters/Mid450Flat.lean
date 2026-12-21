/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Flat coverage for the mid response at frame cap 450/100 -/

public section

namespace Lieb.Scalar.Data

open Lieb.Frame

theorem mid450_flat : mid450.cover true 24 0 (K*11/100) K (K*450/100) = true := by
  decide +kernel

end Lieb.Scalar.Data
