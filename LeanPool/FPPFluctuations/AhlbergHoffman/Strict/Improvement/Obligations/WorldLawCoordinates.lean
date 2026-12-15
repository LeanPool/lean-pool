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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawCoordinatesAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawCoordinatesAux

/-!
# Mixing and independence for sets of coordinates, label aware

Source: Part V, Section 7 ("Inputs of different cells are independent. … with separate private
arrays"), Part V, Section 4.2 (fresh private inputs,
"adjoining auxiliary independent coordinates"), Part V, Section 5 ("Along a single road disjoint
spatial input sets are independent"), Part V, Section 4.2 ("conditioning on `I`
integrates exactly the coordinates outside `I`") and Part V, Section 7.1. Generic. This is the
coordinate-set analogue of `worldLaw_indep_disjoint` and of
`mergeWorld_measurePreserving`, with no reference to locations. The coordinates of a world are
`Edge ⊕ (Λ × (U.Index ⊕ Edge))`: `inl e` the physical weight of the edge `e`; `inr (ℓ, inl i)` the
entry `i` of the private array of the label `ℓ`;
`inr (ℓ, inr e)` the private copy of the weight of `e` for the label `ℓ`. For a set `A` of
coordinates `mix A x y` takes the coordinates in `A` from `x` and
the others from `y` (`mix` is specified by its defining equation `hmix`). Under `worldLaw`
the coordinates are independent (iid weights, product laws). Four parts.
(a) Mixing law: for every `A`, `(x, y) ↦ mix A x y` carries `worldLaw ⊗ worldLaw` to `worldLaw`.
(b) Independence: measurable functions `G k` that are almost everywhere invariant under the mixing
on pairwise disjoint coordinate sets `A k`
(`∀ᵐ x ∀ᵐ y, G k (mix (A k) x y) = G k x`) are mutually independent, for an arbitrary family.
(c) Location-based special case: `mergeWorld I` is `mix` of the coordinates located in `I` (so
`worldLaw_indep_disjoint` and `mergeWorld_measurePreserving` are special cases of (b), (a)).
(d) Enlargement: a.e. invariance under `mix A` implies a.e. invariance under `mix A'` for every `A ⊆
A'` (`G` measurable). This is the label-aware
form of the step "an a.e. locality proved for one region holds for a larger region", which needs the
law of the mixed world (a): with `u = mix A' x y`
and an independent `y''`, `G u = G (mix A u y'') = G (mix A x y'') = G x` almost surely.
Proof: (a) the law of a world is the product over its coordinates (`IsIIDWeights`,
`Measure.infinitePi`, `Measure.prod`), and `mix A`
selects each coordinate from one of two independent factors by a fixed rule; (b) as in
`worldLaw_indep_disjoint`: with independent copies `y_k`, `G k x = G k (mix (A k) x y_k)`
a.s., and these are functions of the pairwise disjoint blocks `(x|_{A k}, y_k|_{A k ᶜ})` of an
independent family of coordinates; (c) unfold `mergeWorld`;
(d) from (a), measure preservation of `(x, y, y'') ↦ (mix A' x y, y'')` and `ae_prod`.
Consumers: `offerCost_local` (the label-aware world `x'` is `mix A x y` for `A` = the retained
edges, all coordinates of the non-primary labels, and the
primary-label array entries and private copies located in the end windows `J`; the enlargement (d)
pushes locality proved for smaller regions to `A`), and
`offerIndependence` (the coordinate sets read by `U` and by `(Z_i)_i` are disjoint although their
locations overlap; apply (b) to the two functions
`U` and `x ↦ (Z_i x)_i`, the latter invariant under `mix (⋃_i A_i)` by (d)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

open Classical in
/-- Mixing law and independence for sets of coordinates of a world (Part V, Sections 4.2 and 7). -/
theorem worldLaw_coordinates
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type}
    (mix : Set (Edge ⊕ (Λ × (U.Index ⊕ Edge))) → World U Λ → World U Λ → World U Λ)
    (hmix : ∀ A x y, mix A x y =
      (fun e => if Sum.inl e ∈ A then x.1 e else y.1 e,
        fun ℓ =>
          (fun i => if Sum.inr (ℓ, Sum.inl i) ∈ A then (x.2 ℓ).1 i else (y.2 ℓ).1 i,
           fun e => if Sum.inr (ℓ, Sum.inr e) ∈ A then (x.2 ℓ).2 e else (y.2 ℓ).2 e))) :
    letI := worldMeasurableSpace U Λ
    (∀ A : Set (Edge ⊕ (Λ × (U.Index ⊕ Edge))),
      MeasurePreserving (fun z : World U Λ × World U Λ => mix A z.1 z.2)
        ((worldLaw P U Λ).prod (worldLaw P U Λ)) (worldLaw P U Λ)) ∧
    (∀ (κ : Type) (A : κ → Set (Edge ⊕ (Λ × (U.Index ⊕ Edge)))),
      (Pairwise fun k k' => Disjoint (A k) (A k')) →
      ∀ (β : κ → Type) [∀ k, MeasurableSpace (β k)] (G : ∀ k, World U Λ → β k),
        (∀ k, Measurable (G k)) →
        (∀ k, ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), G k (mix (A k) x y) = G k x) →
        iIndepFun G (worldLaw P U Λ)) ∧
    (∀ (I : Set Plane) (x y : World U Λ),
      mix {c | Sum.elim edgeMidpoint (fun p => Sum.elim U.location edgeMidpoint p.2) c ∈ I} x y =
        mergeWorld I x y) ∧
    (∀ (A A' : Set (Edge ⊕ (Λ × (U.Index ⊕ Edge)))), A ⊆ A' →
      ∀ (β : Type) [MeasurableSpace β] (G : World U Λ → β), Measurable G →
        (∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), G (mix A x y) = G x) →
        ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), G (mix A' x y) = G x) := by
  have hmixeq : ∀ A, mix A = WorldLawCoordinatesAux.mixWorld A := fun A =>
    funext fun x => funext fun y => hmix A x y
  refine ⟨fun A => ?_, fun κ A hA β _ G hG hloc => ?_, fun I x y => ?_,
    fun A A' hAA' β _ G _ hloc => ?_⟩
  · simp only [hmixeq]
    exact WorldLawCoordinatesAux.measurePreserving_mixWorld P F hPF U A
  · simp only [hmixeq] at hloc
    exact WorldLawCoordinatesAux.worldLaw_indep_sites_aux P hPF.1 U A hA G hG hloc
  · rw [hmixeq]
    exact WorldLawCoordinatesAux.mixWorld_location I x y
  · simp only [hmixeq] at hloc ⊢
    exact WorldLawCoordinatesAux.ae_invariant_enlarge P F hPF U hAA' G hloc

end AhlbergHoffman.Strict.Improvement
