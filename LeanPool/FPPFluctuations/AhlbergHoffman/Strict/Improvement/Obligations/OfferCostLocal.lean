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
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CompletionWorldLaw
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrimaryNodeSpecAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferCostLocalAux

/-!
# Locality of the alternative cost

Source: Part V, Section 9.3 (the alternative environment retains the physical weights in the two end
windows and the strip, fresh iid weights elsewhere; `G`'s private array is the primary one), Part V,
Section 9.3 and (9.8) ("The physical inputs of the alternative are disjoint from
the union of these sets of weights and auxiliary variables determining the primary crossings. It
reads shared private inputs only at its two ends, for `G` and the two primary occurrence records and
labels. Its other completion and wall arrays are independent"). Needed by
`offerIndependence`. For `L ≥ L₀` (before `q_s`), `n` large and divisible, a phase `a σ`, every cut
pair `(m, c)` with `(t, u') = pairEnds L m c`: let `J` be the two end windows `{z | |ξ₁(z/n) - t| ≤
L ∨ |ξ₁(z/n) - u'| ≤ L}` and `E = retainedEdges g n L (.offer m c)`
(the end windows and the strip `|y - f_t(ξ₁)| ≤ s`). Then, almost surely in `x` and in `y`,
`offerCost π L φ m c x' = offerCost π L φ m c x` for every world `x'` that (i) has the physical
weights of `x` on `E` and those of `y` off `E`, (ii) has the inputs of `x` for every label of a
completion
`offer m' c'` (all locations: the alternative's fresh weights, its wall arrays and private copies
are read wherever the gauge windows of its walls reach), and (iii) for the labels `(primary, ·)` has
the private arrays and private weight copies of `x` at the locations in `J` and those of `y` outside
`J`.
The statement is label aware ON PURPOSE: a purely location-based merge `mergeWorld I` with `I` the
end windows and the strip would be false, since the gauge of an alternative wall reads its own
inputs in a window of radius `40` about its cuts, which reach beyond the strip; those inputs are
labeled `offer` and are
independent of everything the primary `Z_i` read, but they share LOCATIONS with the primary band.
What is local to the end windows are the PRIMARY records (the nodes `c_t, c_{u'}`, the wall gauges
at `c_t, c_{u'}`, the portions of `G` near the ends) and the physical weights are read only on `E`
(the primary completion reads `x.1` only on `|ξ₂| ≤ 3s/5`, whose part near the ends lies in `E`).
Why it holds: `offerPrice` is built from index-free differences (`G`'s forward excess from `g_t +
longShift` to `g_l`, wall quantities in the alternative), so the global occurrence indices of the
primary walk of `G` (which depend on the whole walk from level `0`) do not enter; `longShift` is a
difference of two cut
coordinates, local to the end window (`longRoad_offer_agree`). Locality of records and gauges:
`copyWindow_local`, `windowQuantities_local`; the nodes: `primaryNode_spec`.
The world `x'` of the statement is `mix A x y` of `worldLaw_coordinates` for the coordinate set `A`
consisting of the physical weights of the retained edges, all
coordinates of the labels `offer m' c'`, and the array entries and private copies of the primary
labels located in `J`; the a.e. locality obtained from `copyWindow_local`, `windowQuantities_local`,
`link_locality`
for smaller regions is enlarged to `A` by `worldLaw_coordinates` (d), whose proof uses the mixing
law (a) (the label-aware form of `mergeWorld_measurePreserving`).
Uniform over the initial direction neighborhoods (Part V, Section 9.2). Uses: `primaryNode_spec`,
`longRoad_offer_agree`, `copyWindow_local`, `windowQuantities_local`, `link_locality`,
`crossingMinimizer_spec`, `completionWorld_law`, `link_measurable`, `worldLaw_coordinates`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The alternative cost reads only the primary inputs in the end windows, the physical weights on
the retained edges and the inputs of the alternative's own labels (Part V, Section 9.3).
-/
theorem offerCost_local
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ q_s : ℕ, q_s % 8000 = 1 → 8000 / (q_s : ℝ) < 1 / 10 →
      ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) → NearFaceEndpoints δ₀ g →
        ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, ∀ a : ℕ, a < q_s →
          ∀ (m : ℤ) (c : Fin 4) (J : Set Plane),
            J = {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - ((pairEnds L m c).1 : ℝ)| ≤
              (L : ℝ) ∨
              |abCoord g ((1 / (n : ℝ)) • z) 0 - ((pairEnds L m c).2 : ℝ)| ≤ (L : ℝ)} →
            letI := worldMeasurableSpace π.U BlockLabel
            ∀ᵐ x ∂(worldLaw P π.U BlockLabel), ∀ᵐ y ∂(worldLaw P π.U BlockLabel), ∀ x' : World π.U
              BlockLabel,
              (∀ e : Edge, e ∈ retainedEdges g n L (.offer m c) → x'.1 e = x.1 e) →
              (∀ e : Edge, e ∉ retainedEdges g n L (.offer m c) → x'.1 e = y.1 e) →
              (∀ ℓ : BlockLabel, ℓ.1 ≠ Completion.primary → x'.2 ℓ = x.2 ℓ) →
              (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ i : π.U.Index,
                π.U.location i ∈ J → (x'.2 ℓ).1 i = (x.2 ℓ).1 i) →
              (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ i : π.U.Index,
                π.U.location i ∉ J → (x'.2 ℓ).1 i = (y.2 ℓ).1 i) →
              (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ e : Edge,
                edgeMidpoint e ∈ J → (x'.2 ℓ).2 e = (x.2 ℓ).2 e) →
              (∀ ℓ : BlockLabel, ℓ.1 = Completion.primary → ∀ e : Edge,
                edgeMidpoint e ∉ J → (x'.2 ℓ).2 e = (y.2 ℓ).2 e) →
                offerCost π L ((a : ℝ) * rowSpacing g) m c x' = offerCost π L ((a : ℝ) * rowSpacing
                  g) m c x := by
  refine ⟨1, one_pos, 41, by norm_num, ?_⟩
  intro L hL q_s hq1 _ g hg _
  have hq0 : q_s ≠ 0 := by
    rintro rfl
    simp at hq1
  obtain ⟨q, hq⟩ := PrimaryNodeSpecAux.exists_scale g hq0 hg
  have hs0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  refine ⟨⟨⌈latticeConstant g⌉₊ + ⌈4 * latticeConstant g / (g.s : ℝ)⌉₊ + 1, Nat.succ_pos _⟩, q, ?_⟩
  intro n hn hqn π a ha m c J hJ
  have hn' : ⌈latticeConstant g⌉₊ + ⌈4 * latticeConstant g / (g.s : ℝ)⌉₊ + 1 ≤ (n : ℕ) := hn
  have hn'' : ((⌈latticeConstant g⌉₊ + ⌈4 * latticeConstant g / (g.s : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤
    (n : ℝ) := by
    exact_mod_cast hn'
  push_cast at hn''
  have hc1 := Nat.le_ceil (latticeConstant g)
  have hc2 := Nat.le_ceil (4 * latticeConstant g / (g.s : ℝ))
  have hc3 : (0 : ℝ) ≤ ⌈latticeConstant g⌉₊ := Nat.cast_nonneg _
  have hc4 : (0 : ℝ) ≤ ⌈4 * latticeConstant g / (g.s : ℝ)⌉₊ := Nat.cast_nonneg _
  have hlat : latticeConstant g ≤ (n : ℝ) := by linarith
  have hKs : 4 * latticeConstant g ≤ (g.s : ℝ) * n := by
    have h : 4 * latticeConstant g / (g.s : ℝ) ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hs0] at h
    linarith
  have hσ : rowSpacing g = 1 / (q_s : ℝ) := PrimaryNodeSpecAux.rowSpacing_eq hq0 hg
  have hqpos : (0 : ℝ) < q_s := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hφ0 : 0 ≤ (a : ℝ) * rowSpacing g := by rw [hσ]; positivity
  have hφ1 : (a : ℝ) * rowSpacing g < 1 := by
    rw [hσ, mul_one_div, div_lt_one hqpos]
    exact_mod_cast ha
  let _ := worldMeasurableSpace π.U BlockLabel
  let _ := worldMeasurableSpace π.U (Bool × ℤ)
  have hmpP := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L .primary
  have hmpO := completionWorld_law P F hPF p hp hMoment hAtom μ hμ f g n π L (.offer m c)
  have htP : ∀ c' : RoadCopy (Bool × ℤ), ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      OfferCostLocalAux.Tracks π c' (completionWorld π L .primary x) := fun c' =>
    hmpP.quasiMeasurePreserving.ae (p := fun w => OfferCostLocalAux.Tracks π c' w)
      (copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c')
  have htO : ∀ c' : RoadCopy (Bool × ℤ), ∀ᵐ x ∂(worldLaw P π.U BlockLabel),
      OfferCostLocalAux.Tracks π c' (completionWorld π L (.offer m c) x) := fun c' =>
    hmpO.quasiMeasurePreserving.ae (p := fun w => OfferCostLocalAux.Tracks π c' w)
      (copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π c')
  filter_upwards [htP (longRoad g n), htP (wall g n ((a : ℝ) * rowSpacing g) (pairEnds L m c).1),
    htP (wall g n ((a : ℝ) * rowSpacing g) (pairEnds L m c).2), htO (longRoad g n)] with
    x htG htW1 htW2 htOG
  refine Filter.Eventually.of_forall fun y x' h1 _ h3 h4 _ h6 _ => ?_
  have hC : OfferCostLocalAux.Compat π L m c J x x' := by
    refine ⟨h1, h3, h4, h6, ?_⟩
    intro e he
    rw [hJ] at he
    rcases he with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hJ1 : {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - ((pairEnds L m c).1 : ℝ)| ≤
    (L : ℝ)} ⊆ J := by
    rw [hJ]
    exact fun z hz => Or.inl hz
  have hJ2 : {z : Plane | |abCoord g ((1 / (n : ℝ)) • z) 0 - ((pairEnds L m c).2 : ℝ)| ≤
    (L : ℝ)} ⊆ J := by
    rw [hJ]
    exact fun z hz => Or.inr hz
  exact OfferCostLocalAux.offerCost_eq π L ((a : ℝ) * rowSpacing g) m c J hC (by omega) hφ0 hφ1
    hlat hKs
    hJ1 hJ2 (hq n hqn _ a) (hq n hqn _ a) htG htW1 htW2 htOG

end AhlbergHoffman.Strict.Improvement
