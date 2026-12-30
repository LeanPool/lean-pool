/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferIndependenceAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferIndependenceAuxMeasure
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawCoordinates

/-!
# Helpers for `offerIndependence`: the independence at fixed data

Source: Part V, Section 9.3 and (9.8). Fix the data `(π, L, φ, m, c)` with `L ≥ 10`. Suppose that
* each `Z_i` is almost surely invariant under the merge along the strip of its column
(`crossingCost_local`), and
* `U` is almost surely invariant under every world that is compatible with the end windows
(`offerCost_local`).

Then `Z_i` is invariant under the mixing along `colSites` of its strip (`crossingCost_mix`), hence,
by the enlargement
(`worldLaw_coordinates` (d)), under the mixing along the union `B` of these coordinate sets over the
indices
`i ∈ I°(t, u')`; and `U` is invariant under the mixing along `offerSites` (`offer_mix_conds`). The
two coordinate sets are
disjoint (`disjoint_offerSites_colSites`), and `worldLaw_coordinates` (b), applied to the pair `U`,
`(Z_i)_i`, gives the
independence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.OfferIndependenceAux

open WorldLawCoordinatesAux

/-- The independence of `U(t, u')` and `(Z_i)_{i ∈ I°(t, u')}` from the two locality statements. -/
theorem independence_main (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) {L : ℕ}
    (hL : 10 ≤ L) (φ : ℝ) (m : ℤ) (c : Fin 4)
    (hZ : letI := worldMeasurableSpace π.U BlockLabel
      ∀ i : ℤ, ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
        crossingCost π L φ i (mergeWorld (strip g n L i) x y) = crossingCost π L φ i x)
    (hU : letI := worldMeasurableSpace π.U BlockLabel
      ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel), ∀ x' : World π.U
        BlockLabel,
        (∀ e : Edge, e ∈ retainedEdges g n L (.offer m c) → x'.1 e = x.1 e) →
        (∀ e : Edge, e ∉ retainedEdges g n L (.offer m c) → x'.1 e = y.1 e) →
        (∀ ℓ : BlockLabel, ℓ.1 ≠ Completion.primary → x'.2 ℓ = x.2 ℓ) →
        (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ i : π.U.Index,
          π.U.location i ∈ endWindows g n L m c → (x'.2 ℓ).1 i = (x.2 ℓ).1 i) →
        (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ i : π.U.Index,
          π.U.location i ∉ endWindows g n L m c → (x'.2 ℓ).1 i = (y.2 ℓ).1 i) →
        (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ e : Edge,
          edgeMidpoint e ∈ endWindows g n L m c → (x'.2 ℓ).2 e = (x.2 ℓ).2 e) →
        (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ e : Edge,
          edgeMidpoint e ∉ endWindows g n L m c → (x'.2 ℓ).2 e = (y.2 ℓ).2 e) →
          offerCost π L φ m c x' = offerCost π L φ m c x) :
    letI := worldMeasurableSpace π.U BlockLabel
    IndepFun (offerCost π L φ m c)
      (fun (x : World π.U BlockLabel)
        (i : ↥(Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L))) =>
          crossingCost π L φ (i : ℤ) x)
      (worldLaw P π.U BlockLabel) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  have hcoord := worldLaw_coordinates P F hPF π.U (Λ := BlockLabel)
    (fun A x y => mixWorld A x y) (fun A x y => rfl)
  obtain ⟨-, hb, -, hd⟩ := hcoord
  -- the two coordinate sets
  let B : Set (Edge ⊕ (BlockLabel × (π.U.Index ⊕ Edge))) :=
    ⋃ i : ↥(Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L)),
      colSites π L (strip g n L (i : ℤ))
  let A : Set (Edge ⊕ (BlockLabel × (π.U.Index ⊕ Edge))) :=
    offerSites π L m c (endWindows g n L m c)
  have hdisj : Disjoint A B :=
    Set.disjoint_iUnion_right.2 fun i => disjoint_offerSites_colSites π hL m c i.property
  -- `U` is invariant under the mixing along `A`
  have hUinv : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      offerCost π L φ m c (mixWorld A x y) = offerCost π L φ m c x := by
    filter_upwards [hU] with x hx
    filter_upwards [hx] with y hy
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := offer_mix_conds π L m c (endWindows g n L m c) x y
    exact hy _ h1 h2 h3 h4 h5 h6 h7
  -- `Z_i` is invariant under the mixing along `colSites` of its strip, then along `B`
  have hZ1 : ∀ i : ℤ, ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      crossingCost π L φ i (mixWorld (colSites π L (strip g n L i)) x y) = crossingCost π L φ i x
        := by
    intro i
    filter_upwards [hZ i] with x hx
    filter_upwards [hx] with y hy
    rw [crossingCost_mix]
    exact hy
  have hZB : ∀ i : ↥(Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L)),
      ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
        crossingCost π L φ (i : ℤ) (mixWorld B x y) = crossingCost π L φ (i : ℤ) x :=
    fun i => hd _ B (Set.subset_iUnion (fun j : ↥(Finset.Ioo ((pairEnds L m c).1 + blockR L)
      ((pairEnds L m c).2 - blockR L)) => colSites π L (strip g n L (j : ℤ))) i) ℝ
      (crossingCost π L φ (i : ℤ)) (measurable_crossingCost hPF π L φ (i : ℤ)) (hZ1 i)
  have hZvec : ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      (fun i : ↥(Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L)) =>
        crossingCost π L φ (i : ℤ) (mixWorld B x y)) =
      (fun i : ↥(Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L)) =>
        crossingCost π L φ (i : ℤ) x) := by
    have h1 := ae_all_iff.2 hZB
    filter_upwards [h1] with x hx
    have h2 := ae_all_iff.2 hx
    filter_upwards [h2] with y hy
    exact funext hy
  -- independence of the two functions, as the two coordinates of functions of one type
  let G : Bool → World π.U BlockLabel →
      ℝ × (↥(Finset.Ioo ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L)) → ℝ) :=
    fun k x => cond k (0, fun i => crossingCost π L φ (i : ℤ) x) (offerCost π L φ m c x, 0)
  have hpair : Pairwise fun k k' : Bool => Disjoint (cond k B A) (cond k' B A) := by
    intro k k' hkk'
    cases k <;> cases k'
    · exact absurd rfl hkk'
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hkk'
  have hmeas : ∀ k, Measurable (G k) := by
    intro k
    cases k
    · exact (measurable_offerCost hPF π L φ m c).prodMk measurable_const
    · exact measurable_const.prodMk
        (measurable_pi_iff.2 fun i => measurable_crossingCost hPF π L φ (i : ℤ))
  have hloc : ∀ k, ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel),
      G k (mixWorld (cond k B A) x y) = G k x := by
    intro k
    cases k
    · filter_upwards [hUinv] with x hx
      filter_upwards [hx] with y hy
      change (offerCost π L φ m c (mixWorld A x y), _) = (offerCost π L φ m c x, _)
      rw [hy]
    · filter_upwards [hZvec] with x hx
      filter_upwards [hx] with y hy
      exact congrArg (Prod.mk (0 : ℝ)) hy
  have hind := hb Bool (fun k => cond k B A) hpair (fun _ => ℝ × (↥(Finset.Ioo
    ((pairEnds L m c).1 + blockR L) ((pairEnds L m c).2 - blockR L)) → ℝ)) G hmeas hloc
  exact (hind.indepFun (show (false : Bool) ≠ true by decide)).comp measurable_fst measurable_snd

end AhlbergHoffman.Strict.Improvement.OfferIndependenceAux
