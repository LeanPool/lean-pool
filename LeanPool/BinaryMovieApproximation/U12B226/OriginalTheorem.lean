/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B226.RawFamily

/-! Original S2 Theorem 1: positive-rate exponential overlap and
true finite D0 price at the arbitrary finite stationary family
infimum, with no hidden-activity bound or raw Palm convergence. -/

@[expose] public section
namespace U12B226
open Set Filter MeasureTheory A62U12.Path A62U12.Flow
open A62U12.Ideal hiding Film
open U12B105 U12B136 U12B143 U12B145 U12B176 U12B182 U12B197 U12B203 U12B206 U12B209 U12B213
open U12B216 U12B220 U12B223
open scoped ENNReal NNReal Topology
noncomputable section




open scoped Classical in
/-- Push the compactified selected central-time measure back to real times. -/
def actualSelectedReal (V : Measure Film) {k : ℕ} (hk : 0 < k) (G : Set (Fin (2 * k - 1) → ℝ)) (r :
    ℝ) :
    Measure ℝ :=
  (selectedTimeMeasure V hk G r).map ENNReal.toReal

open scoped Classical in
theorem actualSelectedReal_apply (V : Measure Film) {k : ℕ} (hk : 0 < k)
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G) (fin : Integrable trueCount V)
    {r : ℝ} (rp : 0 < r) {D : Set ℝ} (mD : MeasurableSet D) :
    actualSelectedReal V hk G r D=ENNReal.ofReal (observedBin V hk G D r) := by
  rw [actualSelectedReal,Measure.map_apply ENNReal.measurable_toReal mD,
    selectedTimeMeasure_apply V hk mG (mD.preimage ENNReal.measurable_toReal) fin rp]
  have e (f : Film) : fullNativeMarks (2*k-1) (2*k)
      (symmetricBinGate hk G (ENNReal.ofReal ⁻¹' (ENNReal.toReal ⁻¹' D))) f=
        fullNativeMarks (2*k-1) (2*k) (symmetricBinGate hk G D) f := by
    rw [←stableBox_exact f,←stableBox_exact f]
    unfold nativeMarks
    apply Finset.sum_congr rfl
    intro i im
    have p := actual_center_duration_pos f hk im
    have E (v : Fin ((2*k-1)+2*k)→ℝ) (vh : 0<centerRead hk v) :
        v∈symmetricBinGate hk G (ENNReal.ofReal ⁻¹' (ENNReal.toReal ⁻¹' D))↔
          v∈symmetricBinGate hk G D := by
      unfold symmetricBinGate
      simp only [mem_ofPred_eq,mem_preimage,ENNReal.toReal_ofReal vh.le]
    rw [if_congr (E _ p) rfl rfl]
  simp only [observedBin,wholeMean,e]

open scoped Classical in
/-- Exact content of the first original same-selector theorem.
The forward measure is the actual observed selected submeasure. -/
def originalOverlapConclusion (F : Measure ℝ) (r k cost : ℝ) : Prop :=
  ∃ μ H : Measure ℝ,
    μ univ≤1 ∧ μ (Ioi (0:ℝ))ᶜ=0 ∧ H≤F ∧ finiteLLR F H ∧ r*logEntropy F H≤k*cost ∧
      (0<F univ→0<H univ) ∧
      ∀ D : Set ℝ,MeasurableSet D→H D=
        ∫⁻ t in D∩Ioi 0,∫⁻ lam,ENNReal.ofReal (lam*Real.exp (-lam*t)) ∂μ

open scoped Classical in
theorem original_real_overlap_output {F W : FiniteMeasure ℝ≥0∞} {r k cost : ℝ}
    (rp : 0 < r) (proper : properCompact W) (p : pricedMixture F W (k * cost / r)) :
    originalOverlapConclusion ((F:Measure ℝ≥0∞).map ENNReal.toReal) r k cost := by
  let μ := (W:Measure ℝ≥0∞).map ENNReal.toReal
  let H := (compactMixture W:Measure ℝ≥0∞).map ENNReal.toReal
  have real := real_mixture_after_compactification proper p
  dsimp only at real
  refine ⟨μ,H,?_,?_,real.1,real.2.1,?_,real.2.2.2.1,?_⟩
  · unfold μ
    rw [Measure.map_apply ENNReal.measurable_toReal
      MeasurableSet.univ,preimage_univ,←FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.mpr p.1
  · have a : ∀ᵐ x ∂(W:Measure ℝ≥0∞),x≠0 := compl_mem_ae_iff.mpr proper.1
    have b : ∀ᵐ x ∂(W:Measure ℝ≥0∞),x≠∞ := compl_mem_ae_iff.mpr proper.2
    have N : ∀ᵐ x ∂(W:Measure ℝ≥0∞),x∈(ENNReal.toReal ⁻¹' (Ioi (0:ℝ))ᶜ)ᶜ := by
      filter_upwards [a,b] with x n t
      exact fun h=>h (ENNReal.toReal_pos n t)
    rw [show μ=(W:Measure ℝ≥0∞).map ENNReal.toReal from rfl,
      Measure.map_apply ENNReal.measurable_toReal measurableSet_Ioi.compl]
    exact compl_mem_ae_iff.mp N
  · simpa only [mul_comm] using (le_div_iff₀ rp).mp real.2.2.1
  · intro D mD
    rw [real.2.2.2.2 D mD]
    apply setLIntegral_congr_fun (mD.inter measurableSet_Ioi)
    intro t _
    change (∫⁻ x,expWeight x.toReal t ∂(W:Measure ℝ≥0∞))=∫⁻ lam,expWeight lam t ∂μ
    have m : Measurable (fun lam : ℝ=>expWeight lam t) :=
      (measurable_id.mul ((measurable_id.neg.mul_const t).exp)).ennreal_ofReal
    exact (lintegral_map m ENNReal.measurable_toReal).symm

open scoped Classical in
/-- Exact infimum over any class of actual finite stationary
approximating families. Unsupported directed entropy in individual
competitors has its original extended value. -/
theorem original_raw_same_selector_overlap {I : Type*} {S : I → ℕ → Type*}
    [∀ i n, Fintype (S i n)] [∀ i n, DecidableEq (S i n)] [∀ i n, MeasurableSpace (S i n)]
    [∀ i n, MeasurableSingletonClass (S i n)]
    (C : ∀ i n, StationaryRates (S i n)) (b : ∀ i n, S i n → Bool)
    (P : ∀ i n, Measure (ℝ → S i n))
    (law : ∀ i n, rawHiddenLaw (C i n) (P i n))
    (V : Measure Film) [IsProbabilityMeasure V]
    (wc : ∀ i j, WordConverges (fun n => (P i n).map (rivalGridWord (b i n) (mesh j)))
      (V.map (sample (mesh j))))
    (st : lineStationary V) (fin : Integrable trueCount V) (rp : 0 < ∫ f, trueCount f ∂V)
    {k : ℕ} (hk : 0 < k) (proper : ∀ᵐ f ∂V, properPackets f (2 * k - 1) (2 * k))
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (left : wholeMean V (2 * k - 1) (2 * k) (leftRead k ⁻¹' frontier G) = 0)
    (right : wholeMean V (2 * k - 1) (2 * k) (rightRead k ⁻¹' frontier G) = 0)
    (vfin : (⨅ i, liminf (fun n => extendedEntropy (C i n)) atTop) < ∞) :
    let cost := ⨅ i,liminf (fun n=>extendedEntropy (C i n)) atTop
    let r := ∫ f,trueCount f ∂V
    originalOverlapConclusion (actualSelectedReal V hk G r) r k cost.toReal := by
  dsimp only
  let cost (i : I) := liminf (fun n=>extendedEntropy (C i n)) atTop
  let A := selectedTimeFinite V hk mG fin rp
  have w (i : I) (c : cost i<∞) : ∃ W,pricedMixture A W ((k:ℝ)*(cost i).toReal/(∫ f,trueCount f
    ∂V)) := by
    obtain ⟨W,_,h⟩:=raw_family_overlap_liminf (C i) (b i) (P i) (law i)
      V (wc i) st fin rp hk proper mG left right c
    exact ⟨W,h⟩
  obtain ⟨W,wp,p⟩:=priced_mixture_infimum cost A (selectedTime_measure_proper V hk mG fin rp)
    k _ (Nat.cast_nonneg _) rp vfin w
  exact original_real_overlap_output rp wp p

open scoped Classical in
/-- Local weak version through the explicit native CP50 clock-chart
interface. The actual regular source film is projected once;
all soundness components thereafter use its real crossings. -/
theorem original_raw_overlap_localWeak
    {τ : TopologicalSpace Film} [@OpensMeasurableSpace Film τ inferInstance]
    [@HasOuterApproxClosed Film τ]
    (chart : LocalClockChart τ)
    {I : Type*} {S : I → ℕ → Type*}
    [∀ i n, Fintype (S i n)] [∀ i n, DecidableEq (S i n)] [∀ i n, MeasurableSpace (S i n)]
    [∀ i n, MeasurableSingletonClass (S i n)]
    (C : ∀ i n, StationaryRates (S i n)) (b : ∀ i n, S i n → Bool)
    (P : ∀ i n, Measure (RegularPath (S i n))) [∀ i n, IsProbabilityMeasure (P i n)]
    (law : ∀ i n, rawHiddenLaw (C i n) ((P i n).map Subtype.val))
    (V : ProbabilityMeasure Film)
    (weak : ∀ i, LocalFilmWeak τ (fun n => rawObservedProbability (P i n) (b i n)) V)
    (st : lineStationary (V : Measure Film)) (fin : Integrable trueCount (V : Measure Film))
    (rp : 0 < ∫ f, trueCount f ∂(V : Measure Film)) {k : ℕ} (hk : 0 < k)
    (proper : ∀ᵐ f ∂(V : Measure Film), properPackets f (2 * k - 1) (2 * k))
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (left : wholeMean (V : Measure Film) (2 * k - 1) (2 * k) (leftRead k ⁻¹' frontier G) = 0)
    (right : wholeMean (V : Measure Film) (2 * k - 1) (2 * k) (rightRead k ⁻¹' frontier G) = 0)
    (vfin : (⨅ i, liminf (fun n => extendedEntropy (C i n)) atTop) < ∞) :
    let cost := ⨅ i,liminf (fun n=>extendedEntropy (C i n)) atTop
    let r := ∫ f,trueCount f ∂(V:Measure Film)
    originalOverlapConclusion (actualSelectedReal (V:Measure Film) hk G r) r k cost.toReal := by
  let Praw (i : I) (n : ℕ) := (P i n).map Subtype.val
  let _ (i : I) (n : ℕ) : IsProbabilityMeasure (Praw i n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  have wc (i : I) (j : ℕ) : WordConverges (fun n=>(Praw i n).map (rivalGridWord (b i n) (mesh j)))
      ((V:Measure Film).map (sample (mesh j))) := by
    have w := grid_words_from_localWeak chart (fun n=>rawObservedProbability (P i n)
      (b i n)) V (weak i) st (mesh j)
    change WordConverges (fun n=>((P i n).map (U12B213.colorFilm (b i n))).map (sample (mesh j)))
      ((V:Measure Film).map (sample (mesh j))) at w
    simp_rw [sample_actual_source] at w
    exact w
  exact original_raw_same_selector_overlap C b Praw law V wc st fin rp hk proper mG left right vfin

end
end U12B226
