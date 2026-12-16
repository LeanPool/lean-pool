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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockEncodingAuxTranslation

/-!
# The master world as the private product input of the output road

Source: Part V, Section 5 ("Index each private coordinate by its spatial location and the road's
structural role and nominal origin modulo its integer period.
Translations move all locations and road labels together."), Part V, Section 3.2 (replacement
weights are fresh iid private coordinates at the original midpoints), Part V, Section 9.1 ("Use
distinct private arrays for the roads"), Part V, Section 9.3 (fresh iid replacements and fresh
private arrays for the alternative). The output road is a rule on
`Config × (U'.Index → U'.Sample)` for a private field `U'` (`AdmissibleRoad`); its inputs must
realize the master world of Section 9. Statement: for every scale `n`, pair
`π` and ONE positive block size `L` (fixed BEFORE the encoding is chosen: the shift compatibility
depends on the block length, `blockLength L`, which relabels the walls by `k b` and the completions
by `k`) there is a private field `U'` and a decoding map `Ψ` from the input space `P ⊗ ∏ U'.law` to
the master world `World π.U BlockLabel` such that
(1) `Ψ` is measure preserving onto `worldLaw P π.U BlockLabel` (the physical weights are passed
through; the private arrays of the labels and the private copies of the weights
of the labels, in particular the fresh weights `(κ, none)` of the completions, are independent
coordinates of `U'` of the law of the corresponding private coordinate of `π.U`, resp. of
`F`; `hPF`);
(2) the shift of `U'` implements `translateBlockWorld`: for `toPlane z = k b (n A)`, `Ψ` of the
shifted input is the translate of `Ψ` of the input through `z` with the relabeling
`W_i ↦ W_{i + k b}`, `offer m ↦ offer (m + k)` (the coordinates of the walls and completions are
indexed by the lattice point of their nominal origin, so `shift z` moves the origin by
`z`: "nominal origin modulo its integer period");
(4) `Ψ` passes the physical weights through: `(Ψ q).1 = q.1` (needed to read the period costs of the
output road, which pays the weights `q.1`);
(3) `Ψ` respects locations: if `q''` agrees with `q` on the inputs located in `I` and with `q'`
elsewhere, then `Ψ q'' = mergeWorld I (Ψ q) (Ψ q')`.
Proof: construct `U'` with `Index = (tag × lattice origin × π.U.Index) ⊕ (tag × lattice origin ×
Edge)`, `Sample = π.U.Sample ⊕ ℝ≥0`, laws `π.U.law`, resp. `F`, locations from `π.U.location`,
resp. `edgeMidpoint`, `shift z` moving the lattice origin and applying `π.U.shift z`,
`Bridge.edgeShift z`; `Ψ` decodes the coordinates; (1) is the product structure of `worldLaw` and
`hPF`.
Exists for every `n`, `π` and every `L > 0` (no largeness; the block size is a parameter, not
quantified inside the shift condition). Uses only `hPF` (`IsIIDWeights`) and `Bridge.edgeShift`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The master world of Section 9 is realized by the private product input of a private field,
compatibly with translation and with locations (Part V, Sections 3.2 and 5).
-/
theorem blockEncoding
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∀ (n : ℕ+) (π : RoadPair P g n) (L : ℕ), 0 < L →
      ∃ (U' : PrivateField) (Ψ : Config × (U'.Index → U'.Sample) → World π.U BlockLabel),
        letI := worldMeasurableSpace π.U BlockLabel
        letI := U'.sampleMeasurable
        MeasurePreserving Ψ (P.prod (Measure.infinitePi U'.law)) (worldLaw P π.U BlockLabel) ∧
          (∀ q : Config × (U'.Index → U'.Sample), (Ψ q).1 = q.1) ∧
          (∀ (k : ℤ) (z : ℤ × ℤ), toPlane z = ((k * blockLength L : ℤ) : ℝ) • ((n : ℝ) • directionA
            g) →
              ∀ᵐ q ∂(P.prod (Measure.infinitePi U'.law)),
                Ψ (q.1 ∘ Bridge.edgeShift z, q.2 ∘ U'.shift z) = translateBlockWorld π z (k *
                  blockLength L) k (Ψ q)) ∧
          (∀ (I : Set Plane) (q q' q'' : Config × (U'.Index → U'.Sample)),
              (∀ e, edgeMidpoint e ∈ I → q''.1 e = q.1 e) → (∀ e, edgeMidpoint e ∉ I → q''.1 e =
                q'.1 e) →
              (∀ i, U'.location i ∈ I → q''.2 i = q.2 i) → (∀ i, U'.location i ∉ I → q''.2 i =
                q'.2 i) →
              Ψ q'' = mergeWorld I (Ψ q) (Ψ q')) := by
  have _ := hp
  have _ := hMoment
  have _ := hAtom
  have _ := hμ
  intro n π L hL
  let phase := BlockEncodingConstruction.spatialPhase g n L
  let V := BlockEncodingConstruction.field F π.U (blockLength L) phase
  let Ψ := BlockEncodingConstruction.decode F π.U (blockLength L) phase
  refine ⟨V, Ψ, ?_⟩
  let := π.U.sampleMeasurable
  let := V.sampleMeasurable
  refine ⟨BlockEncodingConstruction.measurePreserving_decode F π.U (blockLength L) phase P hPF,
    fun _ => rfl, ?_, ?_⟩
  · intro k z hz
    exact Filter.Eventually.of_forall fun q =>
      BlockEncodingConstruction.decode_translate F π.U (blockLength L) phase z k
        (BlockEncodingConstruction.spatialPhase_translate g n L hL k z hz) q
  · exact BlockEncodingConstruction.decode_merge F π.U (blockLength L) phase

end AhlbergHoffman.Strict.Improvement
