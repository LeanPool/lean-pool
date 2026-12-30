/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorMeansAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeTranslateAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawMapRestrict
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldTranslateMeasurePreserving

/-!
# Integrability and mean of the potential at a marked cut (helpers for `anchorMeans`)

* `integrable_cutPotential`: by tracking, the vertices at the cut lie in a deterministic finite box
almost surely, so
  the interpolated potential is bounded by finitely many vertex potentials, which are integrable.
* `integral_cutPotential_level`: the mean does not depend on the integer level (covariance of the
road for whole
  periods and invariance of the world law under the period translation).
* `integral_cutPotential_shift`, `integral_cutPotential_label`: the mean does not depend on the
lattice shift
  (invariance of the world law) nor on the label (the world over one label is the marginal).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.AnchorMeansAux

open AhlbergHoffman.Strict.Improvement.MarkedGaugeMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The prepared rule of a copy has its cut vertices in a deterministic finite box almost surely. -/
theorem ae_cut_vertices_mem_box (π : RoadPair P g n) (c : RoadCopy Λ) (t : ℝ) :
    letI := π.U.sampleMeasurable
    ∃ N : ℕ, ∀ᵐ q ∂(P.prod (Measure.infinitePi π.U.law)),
      (copyRule π c q).val.1 ⌊cutParameter (copyRule π c q) t⌋ ∈ Calibration.vertexBox N ∧
      (copyRule π c q).val.1 (⌊cutParameter (copyRule π c q) t⌋ + 1) ∈ Calibration.vertexBox N := by
  let := π.U.sampleMeasurable
  unfold copyRule
  cases hb : c.isB
  · exact Roads.exists_ae_cut_vertices_mem_box π.roadA t
  · exact Roads.exists_ae_cut_vertices_mem_box π.roadB t

theorem measurable_occurrencePotentialCut (π : RoadPair P g n) (c : RoadCopy Λ) (t : ℝ) :
    letI := worldMeasurableSpace π.U Λ
    Measurable (fun x : World π.U Λ => occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c
      x t)) := by
  let _ := worldMeasurableSpace π.U Λ
  have hR := copyMeasurable_walk π c
  have hu : Measurable (fun x : World π.U Λ => copyCut π c x t) :=
    Roads.measurable_cutParameter hR t
  have hf := Int.measurable_floor.comp hu
  have hc : Measurable (fun x : World π.U Λ => copyCut π c x t - (⌊copyCut π c x t⌋ : ℤ)) :=
    hu.sub ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp hf)
  exact ((measurable_const.sub hc).ennreal_ofReal.mul
    (copyMeasurable_potential f.h n measurable_fst (Roads.measurable_walkVertex hR hf))).add
      (hc.ennreal_ofReal.mul (copyMeasurable_potential f.h n measurable_fst
        (Roads.measurable_walkVertex hR (hf.add_const 1))))

theorem measurable_cutPotential (π : RoadPair P g n) (c : RoadCopy Λ) (t : ℝ) :
    letI := worldMeasurableSpace π.U Λ
    Measurable (fun x : World π.U Λ => cutPotential π c t x) := by
  let _ := worldMeasurableSpace π.U Λ
  have hR := copyMeasurable_walk π c
  exact copyMeasurable_occurrencePotential f.h n measurable_fst hR
    (Roads.measurable_cutParameter hR t)

/-- Interpolated potential is bounded by the vertex potentials of a finite set containing both
vertices.
-/
theorem occurrencePotential_le (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (R : ParametrizedWalk)
    (s : ℤ × ℤ) (u : ℝ) (S : Finset (ℤ × ℤ)) (h0 : R.val.1 ⌊u⌋ ∈ S) (h1 : R.val.1 (⌊u⌋ + 1) ∈ S) :
    occurrencePotential h n ω (translateWalk R s) u ≤
      ∑ y ∈ S, potential h n ω (y + s) + ∑ y ∈ S, potential h n ω (y + s) := by
  have ha : ENNReal.ofReal (1 - (u - ⌊u⌋)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [Int.floor_le u])
  have hb : ENNReal.ofReal (u - ⌊u⌋) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [Int.lt_floor_add_one u])
  have p0 : potential h n ω (R.val.1 ⌊u⌋ + s) ≤ ∑ y ∈ S, potential h n ω (y + s) :=
    Finset.single_le_sum (f := fun y => potential h n ω (y + s)) (fun _ _ => zero_le) h0
  have p1 : potential h n ω (R.val.1 (⌊u⌋ + 1) + s) ≤ ∑ y ∈ S, potential h n ω (y + s) :=
    Finset.single_le_sum (f := fun y => potential h n ω (y + s)) (fun _ _ => zero_le) h1
  unfold occurrencePotential
  simp only [translateWalk_vertex]
  calc _ ≤ 1 * potential h n ω (R.val.1 ⌊u⌋ + s) + 1 * potential h n ω (R.val.1 (⌊u⌋ + 1) + s) := by
        gcongr
    _ ≤ _ := by
        rw [one_mul, one_mul]
        exact add_le_add p0 p1

/-- The physical weights of a world have the law `P`. -/
theorem measurePreserving_fst_worldLaw (π : RoadPair P g n) :
    letI := worldMeasurableSpace π.U Λ
    MeasurePreserving (fun x : World π.U Λ => x.1) (worldLaw P π.U Λ) P := by
  let _ := worldMeasurableSpace π.U Λ
  let _ := π.U.sampleMeasurable
  have : ∀ i, IsProbabilityMeasure (π.U.law i) := π.U.probability
  unfold worldLaw
  exact measurePreserving_fst

/-- The potential at a marked cut of any copy is integrable. -/
theorem integrable_cutPotential
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ)
    (hint : ∀ y : ℤ × ℤ, ∫⁻ ω, potential f.h n ω y ∂P < ∞)
    (π : RoadPair P g n) (c : RoadCopy Λ) (t : ℝ) :
    letI := worldMeasurableSpace π.U Λ
    Integrable (fun x : World π.U Λ => cutPotential π c t x) (worldLaw P π.U Λ) := by
  let _ := worldMeasurableSpace π.U Λ
  let _ := π.U.sampleMeasurable
  have : ∀ i, IsProbabilityMeasure (π.U.law i) := π.U.probability
  obtain ⟨N, hN⟩ := ae_cut_vertices_mem_box π c t
  have hmp := measurePreserving_preparedInput F hPF p hp hMoment hAtom hμ π c
  have hfst := measurePreserving_fst_worldLaw (Λ := Λ) π
  have hpotm : ∀ y : ℤ × ℤ, Measurable (fun ω : Config => potential f.h n ω y) := fun y =>
    copyMeasurable_potential f.h n (w := fun ω : Config => ω) measurable_id
      (v := fun _ : Config => y) measurable_const
  have hΦm : Measurable (fun x : World π.U Λ =>
      ∑ y ∈ Calibration.vertexBox N, potential f.h n x.1 (y + c.shift)) :=
    Finset.measurable_sum _ fun y _ => (hpotm (y + c.shift)).comp measurable_fst
  have hΦ : ∫⁻ x, ∑ y ∈ Calibration.vertexBox N, potential f.h n x.1 (y + c.shift)
      ∂(worldLaw P π.U Λ) ≠ ∞ := by
    have hm : ∀ y ∈ Calibration.vertexBox N,
        Measurable (fun x : World π.U Λ => potential f.h n x.1 (y + c.shift)) := fun y _ =>
      (hpotm (y + c.shift)).comp measurable_fst
    rw [lintegral_finsetSum _ hm]
    refine (ENNReal.sum_lt_top.2 fun y _ => ?_).ne
    rw [hfst.lintegral_comp (hpotm (y + c.shift))]
    exact hint _
  refine integrable_toReal_of_lintegral_ne_top
    (measurable_occurrencePotentialCut π c t).aemeasurable ?_
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hΦ, hΦ⟩) ?_
  rw [← lintegral_add_left hΦm]
  refine lintegral_mono_ae ?_
  filter_upwards [hmp.quasiMeasurePreserving.ae hN] with x hx
  have hW : copyWalk π c x = translateWalk (copyRule π c (preparedInput π c x)) c.shift :=
    copyWalk_eq π c x
  change occurrencePotential f.h n x.1 (copyWalk π c x) (cutParameter (copyWalk π c x) t) ≤ _
  rw [hW]
  exact occurrencePotential_le f.h n x.1 _ c.shift _ _ hx.1 hx.2

/-- The mean of the potential at the marked cut does not depend on the integer level. -/
theorem integral_cutPotential_level
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ)
    (hshift : ∀ (ω : Config) (v x : ℤ × ℤ),
      potential f.h n (ω ∘ ⇑(Bridge.edgeShift v)) x = potential f.h n ω (x + v))
    (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) :
    letI := worldMeasurableSpace π.U Λ
    ∫ x, cutPotential π c (i : ℝ) x ∂(worldLaw P π.U Λ) =
      ∫ x, cutPotential π c 0 x ∂(worldLaw P π.U Λ) := by
  let _ := worldMeasurableSpace π.U Λ
  let _ := π.U.sampleMeasurable
  obtain ⟨z₀, hz₀⟩ := exists_periodLattice π c
  have hw : toPlane (i • z₀) = (n : ℝ) • ((i : ℝ) • copyDirection g c) := by
    rw [toPlane_zsmul_lattice, hz₀, smul_comm]
  have hmp := measurePreserving_preparedInput F hPF p hp hMoment hAtom hμ π c
  have hae : ∀ᵐ x ∂(worldLaw P π.U Λ),
      cutPotential π c (i : ℝ) x = cutPotential π c 0 (worldShift π.U (i • z₀) x) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae (ae_covariance_copyRule π c)] with x hx
    rw [cutPotential_worldShift hshift π c (i • z₀) 0 x]
    exact cutPotential_period_of_cov π c (i • z₀) i hw x (hx i (i • z₀) hw)
  rw [integral_congr_ae hae]
  exact (worldTranslate_measurePreserving P F hPF π.U (Λ := Λ) (i • z₀)).integral_comp
    (measurableEmbedding_worldShift P F hPF π.U (Λ := Λ) (i • z₀)) _

/-- The mean of the potential at the marked cut does not depend on the lattice shift of the copy. -/
theorem integral_cutPotential_shift
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F)
    (hshift : ∀ (ω : Config) (v x : ℤ × ℤ),
      potential f.h n (ω ∘ ⇑(Bridge.edgeShift v)) x = potential f.h n ω (x + v))
    (π : RoadPair P g n) (c : RoadCopy Λ) (t : ℝ) :
    letI := worldMeasurableSpace π.U Λ
    ∫ x, cutPotential π c t x ∂(worldLaw P π.U Λ) =
      ∫ x, cutPotential π ⟨c.isB, 0, c.label⟩ t x ∂(worldLaw P π.U Λ) := by
  let _ := worldMeasurableSpace π.U Λ
  have hc : (⟨c.isB, 0, c.label⟩ : RoadCopy Λ).translate c.shift = c := by
    cases c
    simp [RoadCopy.translate]
  have hpt : ∀ x : World π.U Λ, cutPotential π c t x =
      cutPotential π ⟨c.isB, 0, c.label⟩ t (worldShift π.U c.shift x) := fun x => by
    rw [cutPotential_worldShift hshift π ⟨c.isB, 0, c.label⟩ c.shift t x, hc]
  simp_rw [hpt]
  exact (worldTranslate_measurePreserving P F hPF π.U (Λ := Λ) c.shift).integral_comp
    (measurableEmbedding_worldShift P F hPF π.U (Λ := Λ) c.shift) _

theorem measurePreserving_restrictWorld (π : RoadPair P g n) (ℓ : Λ) :
    letI := worldMeasurableSpace π.U Λ
    letI := worldMeasurableSpace π.U Unit
    MeasurePreserving (restrictWorld π.U ℓ) (worldLaw P π.U Λ) (worldLaw P π.U Unit) := by
  let _ := worldMeasurableSpace π.U Λ
  let _ := worldMeasurableSpace π.U Unit
  let _ := π.U.sampleMeasurable
  refine ⟨measurable_fst.prodMk (measurable_pi_iff.2 fun _ =>
    (measurable_pi_apply ℓ).comp measurable_snd), ?_⟩
  exact worldLaw_map_restrict P π.U (fun _ : Unit => ℓ) (fun _ _ _ => Subsingleton.elim _ _)

/-- The mean of the potential at the marked cut of a copy with shift `0` is the mean in the world
over one label.
-/
theorem integral_cutPotential_label (π : RoadPair P g n) (c : RoadCopy Λ) (t : ℝ) :
    letI := worldMeasurableSpace π.U Λ
    letI := worldMeasurableSpace π.U Unit
    ∫ x, cutPotential π ⟨c.isB, 0, c.label⟩ t x ∂(worldLaw P π.U Λ) =
      ∫ y, cutPotential π ⟨c.isB, 0, ()⟩ t y ∂(worldLaw P π.U Unit) := by
  let _ := worldMeasurableSpace π.U Λ
  let _ := worldMeasurableSpace π.U Unit
  have hres := measurePreserving_restrictWorld (Λ := Λ) π c.label
  have hG := measurable_cutPotential (Λ := Unit) π ⟨c.isB, 0, ()⟩ t
  have hcalc : ∫ y, cutPotential π ⟨c.isB, 0, ()⟩ t y ∂(worldLaw P π.U Unit) =
      ∫ x, cutPotential π ⟨c.isB, 0, ()⟩ t (restrictWorld π.U c.label x) ∂(worldLaw P π.U Λ) := by
    rw [← hres.map_eq]
    exact integral_map hres.measurable.aemeasurable hG.aestronglyMeasurable
  rw [hcalc]
  rfl

end AhlbergHoffman.Strict.Improvement.AnchorMeansAux
