/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Costs

/-! # Support intervals for each width bound -/

public section

namespace LiebAll.Cycles.Mesh

/-- Width and first moment use units of 1/1000, the squared width, second
moment and hook exponent use units of 1/1000000. -/
structure Tier where
  /-- The least order included in this infinite-order tier. -/
  lo : ℕ
  /-- The scaled width bound for shapes in the tier. -/
  w : ℕ
  /-- The scaled squared-width bound entering the support moments. -/
  A : ℕ
  /-- The scaled upper bound on the normalized second content moment. -/
  U : ℕ
  /-- The scaled upper bound on the normalized first content moment. -/
  c : ℕ
  /-- The scaled hook exponent for the inverse tableau dimension bound. -/
  Z : ℕ

/-- Support bounds and moment fraction use units of 1/1000. The moment
exponent uses units of 1/1000000. For s = 1000 use the hook formula
and for s > 1000 use it with the unrestricted factorial bound. -/
structure Strip where
  /-- The positive lower support fraction of the strip in thousandths. -/
  p : ℕ
  /-- The upper support fraction of the strip in thousandths. -/
  q : ℕ
  /-- The lower order used to verify the strip's cost comparison. -/
  N : ℕ
  /-- The number of factors in the mesh product for the strip. -/
  r : ℕ
  /-- The scaled moment fraction selecting the moment or factorial bound. -/
  s : ℕ
  /-- The scaled exponent allowance in the strip's moment bound. -/
  g : ℕ
  /-- The affine comparison line chosen for the strip. -/
  b : Line

/-- Checks the strip's parameter ranges and the applicable moment or hook cost bound. -/
@[expose] def Strip.test (t : Tier) (a : Strip) : Bool :=
  decide (0 < a.p ∧ 0 < a.N ∧ 0 < a.r ∧ (a.N ≤ t.lo ∨ a.N*a.q ≤ 220000)) &&
    if a.s < 1000 then
      decide (a.q < a.s) && stepTest t.A t.U a.s a.N a.r a.g &&
        costTest a.b a.N a.p a.q a.r (a.g*(220*a.s+a.p)) (dropCost a.q a.s a.r)
    else if a.s = 1000 then
      decide (a.q < 1000) &&
        costTest a.b a.N a.p a.q a.r (220000*t.Z) (dropCost a.q 1000 a.r)
    else costTest a.b a.N a.p a.q a.r (220000*(t.Z+1000000)) (1,1)

/-- Checks the mesh strips in order and verifies that their support intervals cover the range. -/
@[expose] def check (t : Tier) (p : ℕ) : List Strip → Bool
  | [] => decide (1000 ≤ p)
  | a :: as => decide (a.p ≤ p) && Strip.test t a && check t a.q as

end LiebAll.Cycles.Mesh
