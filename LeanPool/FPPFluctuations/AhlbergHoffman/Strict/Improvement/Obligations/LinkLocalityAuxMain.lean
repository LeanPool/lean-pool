/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLocalityAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving

/-!
# Helpers for `link_locality`: the almost sure locality of the link in the square

Source: Part V, Section 8.1. Let `S` be the square of radius `100` about `(jd, kσ)` in `(u, y)`
coordinates, `n` large
enough that the lattice rounding of the wall origins is at most `1/2` in `(u, y)` units and `K_lat ≤
n`.

* `link_merge_le_of_tracking`: if both walls track their nominal lines in `x`, the link of
`mergeWorld S x y` is at most
  the link of `x`. The windows are the levels within `1` of the center of the row on each wall
  (`band_level`); the tube of
  radius `11` over them, their gauge windows and the edges of admissible crossings lie in `S`
  (`LinkLocalityAuxBasic`),
  and `link_merge_le` transports every admissible crossing.
* `link_locality_core`: for almost every `x` and almost every `y` the two worlds `x` and `mergeWorld
S x y` both track,
  by `copyWalk_tracking` and the measure preservation of the merge (`mergeWorld_measurePreserving`),
  so the links
  are equal, `mergeWorld S (mergeWorld S x y) x = x` giving the reverse inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.LinkLtTopAux

namespace AhlbergHoffman.Strict.Improvement.LinkLocalityAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- The walk of a copy tracks its nominal line in the world `x`. -/
def Tracks {g : RoadGeometry f} {n : ℕ+} {P : Measure Config} [IsProbabilityMeasure P] (π :
  RoadPair P g n)
    {Λ : Type} (c : RoadCopy Λ) (x : World π.U Λ) : Prop :=
  ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π c x) u - (1 / (n : ℝ)) • toPlane c.shift
    -
    (copyWalk π c x).val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000

/-- Deterministic core: if both walls track in `x`, the link of the merge along the square is at
most that of `x`.
-/
theorem link_merge_le_of_tracking {P : Measure Config} [IsProbabilityMeasure P] {g : RoadGeometry
  f} {n : ℕ+}
    (hK : latticeConstant g ≤ n) (hr : roundErr g n ≤ 1 / 2) (π : RoadPair P g n) (φ : ℝ) (j k : ℤ)
    (x y : World π.U (Bool × ℤ)) (hx0 : Tracks π (gridRoad g n φ (true, j)) x)
    (hx1 : Tracks π (gridRoad g n φ (true, j + 1)) x) :
    link π φ j k (mergeWorld (square g n 100 j k) x y) ≤ link π φ j k x := by
  obtain ⟨κ0, hκ0⟩ := windowAgree_merge hK π (gridRoad g n φ (true, j)) (lo := wallLevel g φ j k -
    1)
    (hi := wallLevel g φ j k + 1) (by linarith)
    (copyTube_subset_square g n φ j j k (Or.inl rfl) hr le_rfl le_rfl) x y hx0
  obtain ⟨κ1, hκ1⟩ := windowAgree_merge hK π (gridRoad g n φ (true, j + 1))
    (lo := wallLevel g φ (j + 1) k - 1) (hi := wallLevel g φ (j + 1) k + 1) (by linarith)
    (copyTube_subset_square g n φ (j + 1) j k (Or.inr rfl) hr le_rfl le_rfl) x y hx1
  exact link_merge_le π φ j k (square g n 100 j k) x y hκ0 hκ1
    (fun i h1 h2 => gaugeWindow_subset_square g n φ j j k (Or.inl rfl) hr le_rfl le_rfl i h1 h2)
    (fun i h1 h2 => gaugeWindow_subset_square g n φ (j + 1) j k (Or.inr rfl) hr le_rfl le_rfl i h1
      h2)
    (fun a ha => band_level g n φ j k hr _ hx0 a ha)
    (fun a ha => band_level g n φ (j + 1) k hr _ hx1 a ha)
    ⟨by unfold wallLevel; linarith, by unfold wallLevel; linarith⟩
    ⟨by unfold wallLevel; linarith, by unfold wallLevel; linarith⟩
    (fun γ hγ d hd => edgeMidpoint_mem_square g n φ j k γ hγ d hd)

/-- Almost surely, for almost every `y`, the link of the world is unchanged by merging outside the
square.
-/
theorem link_locality_core (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (hK : latticeConstant g ≤ n) (hr : roundErr g n
      ≤ 1 / 2)
    (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
      link π φ j k (mergeWorld (square g n 100 j k) x y) = link π φ j k x := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hprob : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ)) := by
    let := π.U.sampleMeasurable
    have : ∀ i, IsProbabilityMeasure (π.U.law i) := π.U.probability
    unfold worldLaw
    infer_instance
  have t0 : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), Tracks π (gridRoad g n φ (true, j)) x :=
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n φ (true, j))
  have t1 : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), Tracks π (gridRoad g n φ (true, j + 1)) x :=
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n φ (true, j + 1))
  have hmp := mergeWorld_measurePreserving P F hPF π.U (Λ := Bool × ℤ) (square g n 100 j k)
  have hprod := hmp.quasiMeasurePreserving.ae (t0.and t1)
  have hae := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [t0, t1, hae] with x hx0 hx1 hy
  filter_upwards [hy] with y hy
  refine le_antisymm (link_merge_le_of_tracking hK hr π φ j k x y hx0 hx1) ?_
  have h := link_merge_le_of_tracking hK hr π φ j k (mergeWorld (square g n 100 j k) x y) x hy.1
    hy.2
  rwa [mergeWorld_mergeWorld_self] at h

end AhlbergHoffman.Strict.Improvement.LinkLocalityAux
