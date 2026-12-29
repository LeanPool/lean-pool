/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyPeriodDefectMeanAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PrepareTrackingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldTranslateMeasurePreservingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Roads.CutIntegrals

/-!
# Helpers for `copyPeriodDefect_mean`

For a prepared copy `c` of an admissible road `R` the walk of `c` in a world `x` is the translate of
`R.rule` applied to
`copyInput π c x`, whose law is the input law `P ⊗ (product law of the field)` (`prepare_law`). The
statements below are
phrased for an arbitrary such `R`; `copyPeriodDefect_mean` applies them to the `A`- or the `B`-road
of the pair.

* `measurePreserving_worldShift`: the lattice translation of a world preserves the world law.
* `ae_covariance`: almost surely the walk of `c` at a translate of the world along its nominal line
is the reindexed and
  translated walk (cut covariance of `R`).
* `defect_reindex`, `potential_cut_reindex`: the defect of the period `[X_j, X_{j+1}]` is the defect
of the period
  `[X_0, X_1]` at the translated world, and likewise the potential at the cuts.
* `lintegral_cutPotential_lt_top`: the potential at a cut has finite mean, since the cut vertices
lie in a deterministic
  box.
* `integral_defect_eq_periodMean`: the mean of the defect of one period is the mean excess of the
road.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.CopyPeriodDefectMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The lattice translation of a world preserves the world law. -/
theorem measurePreserving_worldShift {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights
  P F)
    (U : PrivateField) (z : ℤ × ℤ) :
    MeasurePreserving (worldShift U z : World U Λ → World U Λ) (worldLaw P U Λ) (worldLaw P U Λ) :=
      by
  have : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  have hA : MeasurePreserving (fun ω : Config => ω ∘ ⇑(Bridge.edgeShift z)) P P := by
    simpa only [coe_compEquiv] using Bridge.measurePreserving_edgeShift z hPF
  have hB := measurePreserving_infinitePi_map (fun _ : Λ => (Measure.infinitePi U.law).prod P)
    (fun _ => fun q : LabelInput U => ((q.1 ∘ ⇑(U.shift z), q.2 ∘ ⇑(Bridge.edgeShift z)) :
      LabelInput U))
    (fun _ => measurePreserving_labelShift hPF U z)
  exact hA.prod hB

/-- The physical weights of a world have law `P`. -/
theorem measurePreserving_world_fst (U : PrivateField) (Λ : Type) :
    MeasurePreserving (fun x : World U Λ => x.1) (worldLaw P U Λ) P := by
  have : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  unfold worldLaw
  exact measurePreserving_fst

/-- The input of the rule of a prepared copy has the input law (from the preparation law). -/
theorem measurePreserving_copyInput {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hPF : IsIIDWeights
  P F)
    (π : RoadPair P g n) (c : RoadCopy Λ)
    (hlaw : MeasurePreserving
      (fun x : World π.U Λ =>
        (mixConfig (stripEdges g n (copyDirection g c) c.shift) x.1 (x.2 c.label).2,
          (x.2 c.label).1))
      (worldLaw P π.U Λ) (P.prod (Measure.infinitePi π.U.law))) :
    MeasurePreserving (copyInput π c) (worldLaw P π.U Λ) (P.prod (Measure.infinitePi π.U.law)) :=
  (measurePreserving_shiftInput hPF π.U c.shift).comp hlaw

theorem toPlane_zsmul (j : ℤ) (z : ℤ × ℤ) : toPlane (j • z) = (j : ℝ) • toPlane z := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- The cut of a copy is the cut of the rule applied to its input. -/
theorem copyCut_eq (π : RoadPair P g n) (c : RoadCopy Λ) (R : AdmissibleRoad P n g.frame
  (copyDirection g c)
      ((g.s : ℝ) / 1000) π.U)
    (hrule : ∀ x : World π.U Λ, copyWalk π c x = translateWalk (R.rule (copyInput π c x)) c.shift)
    (x : World π.U Λ) (t : ℝ) :
    copyCut π c x t = cutParameter (R.rule (copyInput π c x)) t := by
  unfold copyCut
  rw [hrule]
  rfl

/-- Cut covariance transported to worlds. -/
theorem ae_covariance (π : RoadPair P g n) (c : RoadCopy Λ)
    (R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U)
    (hrule : ∀ x : World π.U Λ, copyWalk π c x = translateWalk (R.rule (copyInput π c x)) c.shift)
    (hqin : MeasurePreserving (copyInput π c) (worldLaw P π.U Λ) (P.prod (Measure.infinitePi
      π.U.law))) :
    ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ (j : ℤ) (z : ℤ × ℤ),
      toPlane z = (n : ℝ) • ((j : ℝ) • copyDirection g c) → ∃ k : ℤ,
        (∀ m : ℤ, (copyWalk π c x).val.1 (m + k) = (copyWalk π c (worldShift π.U z x)).val.1 m +
            z) ∧
        (∀ t : ℝ, (copyWalk π c x).val.2 (t + k) = (copyWalk π c (worldShift π.U z x)).val.2 t +
            j) :=
          by
  filter_upwards [hqin.quasiMeasurePreserving.ae R.covariance] with x hx j z hz
  obtain ⟨k, hk1, hk2⟩ := hx j z hz
  refine ⟨k, fun m => ?_, fun t => ?_⟩
  · rw [hrule, hrule, copyInput_worldShift π c z j hz x]
    change (R.rule (copyInput π c x)).val.1 (m + k) + c.shift = _ + c.shift + z
    rw [hk1 m]
    abel
  · rw [hrule, hrule, copyInput_worldShift π c z j hz x]
    exact hk2 t

/-- The defect of the period `[X_j, X_{j+1}]` is the defect of the period `[X_0, X_1]` at the
translated world.
-/
theorem defect_reindex (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (z : ℤ × ℤ) (j k : ℤ)
    (hv : ∀ m : ℤ, (copyWalk π c x).val.1 (m + k) = (copyWalk π c (worldShift π.U z x)).val.1 m + z)
    (hc : ∀ t : ℝ, (copyWalk π c x).val.2 (t + k) = (copyWalk π c (worldShift π.U z x)).val.2 t +
        j) :
    occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x j) (copyCut π c x (j + 1)) =
      occurrenceDefect f.h n (worldShift π.U z x).1 (copyWalk π c (worldShift π.U z x))
        (copyCut π c (worldShift π.U z x) 0) (copyCut π c (worldShift π.U z x) 1) := by
  have e0 : copyCut π c x j = copyCut π c (worldShift π.U z x) 0 + k := by
    have h := Roads.cutParameter_translate (k : ℝ) (j : ℝ) hc 0
    rw [zero_add] at h
    exact h
  have e1 : copyCut π c x (j + 1) = copyCut π c (worldShift π.U z x) 1 + k := by
    rw [add_comm]
    exact Roads.cutParameter_translate (k : ℝ) (j : ℝ) hc 1
  rw [e0, e1]
  exact occurrenceDefect_reindex f.h n x.1 k z hv _ _

/-- The potential at the cut of level `t + j` is the potential at the cut of level `t` at the
translated world.
-/
theorem potential_cut_reindex (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (z : ℤ × ℤ)
  (j k : ℤ)
    (hv : ∀ m : ℤ, (copyWalk π c x).val.1 (m + k) = (copyWalk π c (worldShift π.U z x)).val.1 m + z)
    (hc : ∀ t : ℝ, (copyWalk π c x).val.2 (t + k) = (copyWalk π c (worldShift π.U z x)).val.2 t + j)
    (t : ℝ) :
    occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x (t + j)) =
      occurrencePotential f.h n (worldShift π.U z x).1 (copyWalk π c (worldShift π.U z x))
        (copyCut π c (worldShift π.U z x) t) := by
  rw [show copyCut π c x (t + j) = copyCut π c (worldShift π.U z x) t + k from
    Roads.cutParameter_translate (k : ℝ) (j : ℝ) hc t]
  exact occurrencePotential_reindex f.h n x.1 k z hv _

/-- The potential at an occurrence coordinate is at most twice the sum of the potentials over any
finite set containing
both endpoint vertices. -/
theorem occurrencePotential_le (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (p : ParametrizedWalk) (u :
ℝ)
    (S : Finset (ℤ × ℤ)) (h0 : p.val.1 ⌊u⌋ ∈ S) (h1 : p.val.1 (⌊u⌋ + 1) ∈ S) :
    occurrencePotential h n ω p u ≤ 2 * ∑ v ∈ S, potential h n ω v := by
  have hθ0 : 0 ≤ u - (⌊u⌋ : ℝ) := Int.self_sub_floor u ▸ Int.fract_nonneg u
  have hθ1 : u - (⌊u⌋ : ℝ) ≤ 1 := (Int.self_sub_floor u ▸ (Int.fract_lt_one u).le)
  have a0 : ENNReal.ofReal (1 - (u - ⌊u⌋)) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  have a1 : ENNReal.ofReal (u - ⌊u⌋) ≤ 1 := ENNReal.ofReal_le_one.2 hθ1
  have b0 : potential h n ω (p.val.1 ⌊u⌋) ≤ ∑ v ∈ S, potential h n ω v :=
    Finset.single_le_sum (f := fun v => potential h n ω v) (fun _ _ => zero_le) h0
  have b1 : potential h n ω (p.val.1 (⌊u⌋ + 1)) ≤ ∑ v ∈ S, potential h n ω v :=
    Finset.single_le_sum (f := fun v => potential h n ω v) (fun _ _ => zero_le) h1
  calc occurrencePotential h n ω p u
      ≤ 1 * potential h n ω (p.val.1 ⌊u⌋) + 1 * potential h n ω (p.val.1 (⌊u⌋ + 1)) :=
        add_le_add (mul_le_mul_left a0 _) (mul_le_mul_left a1 _)
    _ ≤ ∑ v ∈ S, potential h n ω v + ∑ v ∈ S, potential h n ω v := by
        rw [one_mul, one_mul]
        exact add_le_add b0 b1
    _ = 2 * ∑ v ∈ S, potential h n ω v := (two_mul _).symm

/-- The potential at a cut of a prepared copy has finite mean. -/
theorem lintegral_cutPotential_lt_top (π : RoadPair P g n) (c : RoadCopy Λ)
    (R : AdmissibleRoad P n g.frame (copyDirection g c) ((g.s : ℝ) / 1000) π.U)
    (hrule : ∀ x : World π.U Λ, copyWalk π c x = translateWalk (R.rule (copyInput π c x)) c.shift)
    (hqin : MeasurePreserving (copyInput π c) (worldLaw P π.U Λ) (P.prod (Measure.infinitePi
    π.U.law)))
    (hpot : ∀ y : ℤ × ℤ, ∫⁻ ω, potential f.h n ω y ∂P < ∞) (t : ℝ) :
    ∫⁻ x, occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x t) ∂(worldLaw P π.U Λ) < ∞
    := by
  obtain ⟨N, hN⟩ := Roads.exists_ae_cut_vertices_mem_box R t
  let S : Finset (ℤ × ℤ) := (Calibration.vertexBox N).image fun v => v + c.shift
  have hbound : ∀ᵐ x ∂(worldLaw P π.U Λ),
      occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x t) ≤
        2 * ∑ v ∈ S, potential f.h n x.1 v := by
    filter_upwards [hqin.quasiMeasurePreserving.ae hN] with x hx
    rw [copyCut_eq π c R hrule x t]
    refine occurrencePotential_le f.h n x.1 _ _ S ?_ ?_
    · rw [hrule x]
      exact Finset.mem_image.2 ⟨_, hx.1, rfl⟩
    · rw [hrule x]
      exact Finset.mem_image.2 ⟨_, hx.2, rfl⟩
  refine lt_of_le_of_lt (lintegral_mono_ae hbound) ?_
  have hmeas : ∀ v : ℤ × ℤ, Measurable (fun x : World π.U Λ => potential f.h n x.1 v) := fun v =>
    (PotentialIntegrableAux.measurable_potential f.h n v).comp measurable_fst
  rw [lintegral_const_mul' _ _ (by simp), lintegral_finsetSum _ fun v _ => hmeas v]
  refine ENNReal.mul_lt_top (by simp) (ENNReal.sum_lt_top.2 fun v _ => ?_)
  rw [(measurePreserving_world_fst π.U Λ).lintegral_comp
    (PotentialIntegrableAux.measurable_potential f.h n v)]
  exact hpot v

end AhlbergHoffman.Strict.Improvement.CopyPeriodDefectMeanAux
