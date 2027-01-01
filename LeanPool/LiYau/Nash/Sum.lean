/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Nash.Cover

/-! # Summing local integral estimates on a separated net -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau
noncomputable section
namespace ShortTimeKernel
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (G : ShortTimeKernel X) {c R t r s M : ℝ} {x y o : X}
variable [SecondCountableTopology X] [ProperSpace X] [GeodesicSpace X]

omit [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
theorem net_integral (hc : 1 ≤ c) (D : G.rowVolume R c) (hs : 0 < s) (j : s ≤ R)
    {S : Finset X} (hp : (↑S : Set X).Pairwise (fun a b => s ≤ dist a b))
    {f : X → ℝ} (i : Integrable f G.μ) (n : ∀ᵐ y ∂G.μ, 0 ≤ f y) :
    (∑ a ∈ S, ∫ y in ball a s, f y ∂G.μ) ≤ c^3 * ∫ y, f y ∂G.μ :=
  G.toBallData.net_integral hc D hs j hp i n

omit [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X] in
theorem net_cover_integral {S : Finset X} (j : ∀ y ∈ ball o r, ∃ a ∈ S, y ∈ ball a s)
    {f : X → ℝ} (i : Integrable f G.μ) (n : ∀ᵐ y ∂G.μ, 0 ≤ f y) :
    (∫ y in ball o r, f y ∂G.μ) ≤ ∑ a ∈ S, ∫ y in ball a s, f y ∂G.μ :=
  G.toBallData.net_cover_integral j i n

end ShortTimeKernel
end
end LiYau
