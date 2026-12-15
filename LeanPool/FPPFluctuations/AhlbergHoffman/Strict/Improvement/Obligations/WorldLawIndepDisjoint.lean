/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import Mathlib.Probability.Independence.Basic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjointAux

/-!
# Independence of inputs in disjoint regions

Source: Part V, Section 7 ("Inputs of different cells are independent"; "Use all prepared `A`-roads
on `ξ₂ = j` and `B`-roads
on `ξ₁ = i` … with separate private arrays"), with the product structure of Part V, Section 4.2
("fresh private inputs", "adjoining
auxiliary independent coordinates") and Part V, Section 5 ("Along a single road disjoint spatial
input sets are independent").
Generic. A world has the coordinates: the physical weight of each edge (located at its midpoint),
for each label the private
copy of each edge weight (at its midpoint) and the private array of the field (at `U.location`);
under `worldLaw` they are
mutually independent (iid weights `hPF`, product laws). Take any family of pairwise disjoint regions
`I k ⊆ ℝ²` (microscopic
locations) and measurable functions `G k` of the world that depend only on the inputs located in `I
k`, in the form used throughout
this file set: `G k (mergeWorld (I k) x y) = G k x` for almost every `x` and almost every `y`
(almost surely, since locality of
the road records is pointwise but their physical weights are inputs of the strip only almost surely;
pointwise locality, as for
`wallBound` or `boxCharge`, is a special case). Then `(G k)_k` are mutually independent
(`iIndepFun`).
The family is arbitrary (finite subfamilies are what independence involves), so this gives the
pairwise statement and the
independence of the fields `Y_z`, `J_z` on a translate of `S ℤ²` from locality
(`boxCharge_locality`, `cutExcess_local`) and the
disjointness of the regions `observationRegion g n ρ z` for `S > 2ρ + 1`.
Proof: (1) all coordinates are independent under `worldLaw` (`IsIIDWeights`, the infinite product
laws,
`Measure.prod` of independent blocks). (2) For each `k` let `y_k` be an independent copy; `G k x = G
k (mergeWorld (I k) x y_k)`
almost surely, and `G k (mergeWorld (I k) x y_k)` is a function of the coordinates of `x` in `I k`
and of `y_k` outside `I k`;
for pairwise disjoint regions these blocks are independent over `k` (disjoint coordinate sets of the
independent family
`(x, (y_k)_k)`). (3) Transfer along the almost sure equality.
Used by `accessField_iid` and `accessJ_iid`: independence on each translate. Needs no moment
hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Functions of the inputs located in pairwise disjoint regions are independent under the world law
(Part V, Section 7).
-/
theorem worldLaw_indep_disjoint
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0)
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type}
    {κ : Type} (I : κ → Set Plane) (hI : Pairwise fun k k' => Disjoint (I k) (I k'))
    {β : κ → Type} [∀ k, MeasurableSpace (β k)] (G : ∀ k, World U Λ → β k) :
    letI := worldMeasurableSpace U Λ
    (∀ k, Measurable (G k)) →
    (∀ k, ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), G k (mergeWorld (I k) x y) = G k x) →
    iIndepFun G (worldLaw P U Λ) := by
  intro hmeas hloc
  exact WorldLawIndep.worldLaw_indep_disjoint_aux P hPF.1 U I hI G hmeas hloc

end AhlbergHoffman.Strict.Improvement
