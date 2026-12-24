/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.JointFreshness

/-!
- result: Claim 11.13 (Primeness over bounded complementary pieces)
- step: a list enumerating the complementary pieces of `X → U` is jointly fresh over `X`.
- excerpt: aec.tex 4546 "The list b is product-independent by Claim 11.11"; 4458 "is jointly fresh
  over X if it is a sublist of the complementary pieces".
-/

@[expose] public section

namespace AEC
section

universe u v


open FirstOrder Cardinal

theorem infra_11_13_enum_fresh {K : AbstractElementaryClass.{u}} {n : ℕ}
    {L : Set (Finset (Fin n))} {X Y : GeometricSystem K n L} (f : GeometricArrow K X Y)
    {ι : Type v} (label : ι → Finset (Fin n)) (active : ∀ i, label i ∈ L)
    (val : ∀ i, (Y.vertex (label i)).carrier)
    (h : EnumeratesComplements f label active val) :
    JointlyFreshIndexed f label active val := by
  obtain ⟨⟨extra, h1, h2, h3, -⟩, hinj⟩ := h
  exact ⟨⟨extra, h1, h2, h3⟩, hinj⟩

end
end AEC
