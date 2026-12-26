/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B232.RoundedFilm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Equality of the native coordinate sigma algebra and canonical
J1 Borel; automatic transport of the actual raw hidden observation
law, not an additional Borel realizability hypothesis. -/

@[expose] public section
namespace U12B232
open Set Filter MeasureTheory A62U12.Path A62U12.Flow
open U12B145 U12B176 U12B182 U12B206 U12B209 U12B213 U12B216 U12B220 U12B223 U12B226 U12B229
open scoped ENNReal NNReal Topology
noncomputable section





/-- Use the native metric when comparing finite-grid film approximations. -/
local instance : MetricSpace Film := nativeMetric
/-- Use the topology of the native time-change metric for film approximation. -/
local instance : TopologicalSpace Film := nativeTopology

theorem identity_to_borel : @Measurable Film Film inferInstance (borel Film) id := by
  let m : MeasurableSpace Film := inferInstance
  let : MeasurableSpace Film := borel Film
  let : BorelSpace Film := ⟨rfl⟩
  exact @measurable_of_tendsto_metrizable Film Film m nativeTopology inferInstance
    (borel Film) inferInstance rounded id rounded_borel (tendsto_pi_nhds.mpr rounded_converges)

theorem borel_le_coordinate : borel Film≤(inferInstance : MeasurableSpace Film) :=
  fun E h=>identity_to_borel (t:=E) h

theorem coordinate_eq_canonical : (inferInstance : MeasurableSpace Film)=borel Film :=
  le_antisymm coordinate_le_borel borel_le_coordinate

/-- Transport a probability law on coordinate-measurable films to the native Borel space via the
identity map. -/
def liftCanonical (P : ProbabilityMeasure Film) : NativeBorelProbability := by
  let out := @Measure.map Film Film inferInstance (borel Film) id P
  have p : @IsProbabilityMeasure Film (borel Film) out := by
    let m : MeasurableSpace Film := inferInstance
    let : MeasurableSpace Film := borel Film
    have q := @Measurable.aemeasurable Film Film m (borel Film) id P identity_to_borel
    exact (@Measure.isProbabilityMeasure_map_iff Film Film m (borel Film) P id q).mpr P.property
  exact ⟨out,p⟩

theorem liftCanonical_apply (P : ProbabilityMeasure Film) {E : Set Film}
    (mE : @MeasurableSet Film (borel Film) E) :
    (@ProbabilityMeasure.toMeasure Film (borel Film) (liftCanonical P)) E=(P:Measure Film) E :=
  @Measure.map_apply Film Film inferInstance (borel Film) P id identity_to_borel E mE

theorem measuredCoordinates_lift (P : ProbabilityMeasure Film) : measuredCoordinates
    (liftCanonical P)=P := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro E mE
  rw [measuredCoordinates_apply _ mE,liftCanonical_apply _ (coordinate_le_borel _ mE)]

theorem lift_measuredCoordinates (P : NativeBorelProbability) : liftCanonical
    (measuredCoordinates P)=P := by
  apply @ProbabilityMeasure.toMeasure_injective Film (borel Film)
  apply @Measure.ext Film (borel Film)
  intro E mE
  rw [liftCanonical_apply _ mE,measuredCoordinates_apply _ (borel_le_coordinate _ mE)]

theorem liftCanonical_lintegral (P : ProbabilityMeasure Film) (φ : Film → ℝ≥0∞)
    (mφ : @Measurable Film ℝ≥0∞ (borel Film) inferInstance φ) :
    @lintegral Film (borel Film) (liftCanonical P) φ = ∫⁻ f,φ f ∂(P:Measure Film) :=
  @lintegral_map Film Film inferInstance (borel Film) P φ id mφ identity_to_borel

local instance : OpensMeasurableSpace Film := ⟨borel_le_coordinate⟩
/-- Use the weak topology on native Borel film laws for the coordinate comparison. -/
local instance : TopologicalSpace NativeBorelProbability := borelWeakTopology

/-- Weak topology on probability laws of films equipped with their coordinate measurable
structure. -/
@[instance_reducible]
def coordinateWeakTopology : TopologicalSpace (ProbabilityMeasure Film) := inferInstance

/-- Use coordinate weak convergence as the local topology on probability laws of films. -/
local instance : TopologicalSpace (ProbabilityMeasure Film) := coordinateWeakTopology

/-- The two descriptions of weak convergence use the same law and the
same continuous tests, for arbitrary convergence filters. -/
theorem liftCanonical_weak {A : Type*} {L : Filter A} (F : A → ProbabilityMeasure Film)
    (P : ProbabilityMeasure Film) :
    Tendsto (fun i=>liftCanonical (F i)) L (𝓝 (liftCanonical P)) ↔ Tendsto F L (𝓝 P) := by
  have CB : @OpensMeasurableSpace Film nativeTopology (borel Film) := by
    let : MeasurableSpace Film := borel Film
    exact ⟨le_rfl⟩
  rw [@ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto Film (borel Film) nativeTopology CB,
    ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
  have hm (φ : BoundedContinuousFunction Film ℝ≥0) : @Measurable Film ℝ≥0∞ (borel
    Film) inferInstance
      (fun f=>φ f) := by
    let : MeasurableSpace Film := borel Film
    let : BorelSpace Film := ⟨rfl⟩
    exact measurable_coe_nnreal_ennreal.comp φ.continuous.measurable
  simp only [liftCanonical_lintegral _ _ (hm _)]

/-- S2 Theorem 1 on the literal older coordinate-law inputs. The weak
convergence here is in the canonical local J1 weak topology, enabled
by the proved sigma-algebra identity rather than stipulated matching. -/
theorem original_coordinate_J1_overlap {I : Type*} {S : I → ℕ → Type*}
    [∀ i n, Fintype (S i n)] [∀ i n, DecidableEq (S i n)] [∀ i n, MeasurableSpace (S i n)]
    [∀ i n, MeasurableSingletonClass (S i n)] (C : ∀ i n, StationaryRates (S i n))
    (b : ∀ i n, S i n → Bool) (P : ∀ i n, Measure (RegularPath (S i n)))
    [∀ i n, IsProbabilityMeasure (P i n)]
    (law : ∀ i n, rawHiddenLaw (C i n) ((P i n).map Subtype.val))
    (V : ProbabilityMeasure Film)
    (weak : ∀ i, Tendsto (fun n => rawObservedProbability (P i n) (b i n)) atTop (𝓝 V))
    (st : lineStationary (V : Measure Film)) (fin : Integrable trueCount (V : Measure Film))
    (rp : 0 < ∫ f, trueCount f ∂(V : Measure Film)) {k : ℕ} (hk : 0 < k)
    (proper : ∀ᵐ f ∂(V : Measure Film), properPackets f (2 * k - 1) (2 * k))
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (left : wholeMean (V : Measure Film) (2 * k - 1) (2 * k) (leftRead k ⁻¹' frontier G) = 0)
    (right :
      wholeMean (V : Measure Film) (2 * k - 1) (2 * k) (rightRead k ⁻¹' frontier G) = 0)
    (vfin : (⨅ i, liminf (fun n => extendedEntropy (C i n)) atTop) < ∞) :
    let cost := ⨅ i, liminf (fun n => extendedEntropy (C i n)) atTop
    let r := ∫ f, trueCount f ∂(V : Measure Film)
    originalOverlapConclusion (actualSelectedReal (V : Measure Film) hk G r) r k
      cost.toReal := by
  let raw (i : I) (n : ℕ) := rawObservedProbability (P i n) (b i n)
  let B (i : I) (n : ℕ) := liftCanonical (raw i n)
  have w (i : I) : Tendsto (B i) atTop (𝓝 (liftCanonical V)) :=
    (liftCanonical_weak (raw i) V).mpr (weak i)
  have obs (i : I) (n : ℕ) :
    (measuredCoordinates (B i n) : Measure Film) = (P i n).map (U12B213.colorFilm (b i n)) := by
    rw [show B i n = liftCanonical (raw i n) from rfl, measuredCoordinates_lift]
    rfl
  have e := measuredCoordinates_lift V
  have main := original_j1_borel_overlap C b P law B (liftCanonical V) obs w
  rw [e] at main
  exact main st fin rp hk proper mG left right vfin

end
end U12B232
