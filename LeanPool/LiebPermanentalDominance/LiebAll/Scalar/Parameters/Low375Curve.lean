/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Scalar.Parameters.Data

/-! # Curve coverage for the low response at frame cap 375/100 -/

public section

namespace Lieb.Scalar.Data

open Lieb.Frame

theorem low375_curve : low375.cover false 24 0 K 0 (K*375/100) = true := by
  decide +kernel

end Lieb.Scalar.Data
