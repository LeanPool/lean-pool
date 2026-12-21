/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12FiniteWitness.NativeCanonicalConvergence
public import LeanPool.BinaryMovieApproximation.U12B324.AllDegreeDivergence

/-! The original robust sequential minimum is over all finite stationary
competitors in local J1, never just the constructed generator. -/

@[expose] public section
noncomputable section


namespace U12FiniteWitness
open MeasureTheory Set Filter TopologicalSpace
open A62U12.Path A62U12.Physical A62U12.Family
open scoped ENNReal Topology NNReal

local notation "Film" => U12B206.Film
local notation "Obs" => U12B229.NativeBorelProbability
open scoped Classical in
/-- Use the native film metric in the finite-competitor comparison. -/
local instance : MetricSpace Film := U12B229.nativeMetric
open scoped Classical in
/-- Use the native film topology in the finite-competitor comparison. -/
local instance : TopologicalSpace Film := U12B229.nativeTopology
open scoped Classical in
/-- Use weak convergence of Borel probability laws for the observable output. -/
local instance : TopologicalSpace Obs := U12B229.borelWeakTopology

open scoped Classical in
/-- One arbitrary finite stationary competitor, with actual regular hidden
path law and deterministic instantaneous binary observation. No positivity
of stationary weights, support reciprocity, or hidden rate cap required. -/
structure NativeFiniteCompetitor where
  /-- Hidden state space of the native finite competitor. -/
  X : Type
  /-- Enumeration witnessing finiteness of the hidden state space. -/
  finite : Fintype X
  /-- Decidable test for equality of two hidden states. -/
  eq : DecidableEq X
  /-- Measurable structure on the hidden state space. -/
  ms : MeasurableSpace X
  single : @MeasurableSingletonClass X ms
  /-- Stationary occupancies and jump rates of the hidden chain. -/
  rates : @U12B145.StationaryRates X finite
  /-- Measure on regular paths carrying the hidden dynamics. -/
  path : let _ : MeasurableSpace X := ms
    Measure (RegularPath X)
  prob : let _ : MeasurableSpace X := ms
    IsProbabilityMeasure path
  law : let _ : Fintype X := finite
    let _ : DecidableEq X := eq
    let _ : MeasurableSpace X := ms
    U12B145.rawHiddenLaw rates (path.map Subtype.val)
  /-- Map from each hidden state to its observed Boolean label. -/
  label : X → Bool

open scoped Classical in
/-- Canonical Borel film law induced by labeling the competitor’s hidden path. -/
def NativeFiniteCompetitor.observation (R : NativeFiniteCompetitor) : Obs :=
  let _ : Fintype R.X := R.finite
  let _ : MeasurableSpace R.X := R.ms
  let _ : MeasurableSingletonClass R.X := R.single
  let _ : IsProbabilityMeasure R.path := R.prob
  U12B232.liftCanonical (U12B220.rawObservedProbability R.path R.label)

open scoped Classical in
/-- Extended entropy-production rate of the competitor’s hidden dynamics. -/
def NativeFiniteCompetitor.cost (R : NativeFiniteCompetitor) : ℝ≥0∞ :=
  let _ : Fintype R.X := R.finite
  let _ : DecidableEq R.X := R.eq
  U12B145.extendedEntropy R.rates

open scoped Classical in
/-- Infimum of limiting inferior costs of all finite competitors whose
observations converge weakly in the canonical local-J1 Borel topology. -/
def nativeRobustMinimum (P : Obs) : ℝ≥0∞ :=
  ⨅ r : { r : ℕ → NativeFiniteCompetitor //
    Tendsto (fun n => (r n).observation) atTop (𝓝 P) },
      liminf (fun n => (r.val n).cost) atTop

open scoped Classical in
/-- Exact (not approximate) finite-lift cost infimum. -/
def nativeExactMinimum (P : Obs) : ℝ≥0∞ :=
  ⨅ r : { r : NativeFiniteCompetitor // r.observation=P }, r.val.cost

open scoped Classical in
private theorem robust_le_exact (P : Obs) : nativeRobustMinimum P ≤ nativeExactMinimum P := by
  apply le_iInf
  intro r
  have h : Tendsto (fun _ : ℕ => r.val.observation) atTop (𝓝 P) := by
    rw [r.property]
    exact tendsto_const_nhds
  have c := iInf_le (fun x : {r : ℕ→NativeFiniteCompetitor //
      Tendsto (fun n=>(r n).observation) atTop (𝓝 P)} => liminf (fun n=>(x.val n).cost) atTop)
        ⟨fun _=>r.val,h⟩
  simpa only [nativeRobustMinimum,liminf_const] using c

open scoped Classical in
/-- Canonical Borel probability law of the ideal film at the given depth and threshold. -/
def nativeCP66IdealLaw (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) : Obs :=
  U12B232.liftCanonical (⟨U12B303.idealPath k c hc,inferInstance⟩ : ProbabilityMeasure Film)

open scoped Classical in
private instance : TopologicalSpace.SeparableSpace Film := by
  let D := ⋃ n : ℕ, Set.range (U12B232.gridDecode n)
  refine ⟨⟨D,Set.countable_iUnion (fun n => Set.countable_range (U12B232.gridDecode n)),?_⟩⟩
  intro f
  apply mem_closure_of_tendsto (U12B232.rounded_converges f)
  exact Eventually.of_forall (fun n => Set.mem_iUnion.mpr ⟨n,Set.mem_range_self
    (U12B232.fixedWord n f)⟩)

open scoped Classical in
private instance : FirstCountableTopology Obs := by
  have M : MetrizableSpace Obs := by
    let _ : MeasurableSpace Film := borel Film
    let _ : BorelSpace Film := ⟨rfl⟩
    change MetrizableSpace (ProbabilityMeasure Film)
    infer_instance
  infer_instance

open scoped Classical in
private def cheap (K : ℝ≥0∞) : Set Obs :=
  {P | ∃ R : NativeFiniteCompetitor, R.observation=P ∧ R.cost≤K}

open scoped Classical in
private theorem ideal_not_closure_cheap (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (K : ℝ≥0∞) (fin : K < ⊤) : nativeCP66IdealLaw k c hc ∉ closure (cheap K) := by
  intro existsSeq
  obtain ⟨p,hp,limit⟩ := mem_closure_iff_seq_limit.mp existsSeq
  choose R law cost using hp
  let _ (n : ℕ) : Fintype (R n).X := (R n).finite
  let _ (n : ℕ) : DecidableEq (R n).X := (R n).eq
  let _ (n : ℕ) : MeasurableSpace (R n).X := (R n).ms
  let _ (n : ℕ) : MeasurableSingletonClass (R n).X := (R n).single
  let _ (n : ℕ) : IsProbabilityMeasure (R n).path := (R n).prob
  have l : Tendsto (fun n => (R n).observation) atTop (𝓝 (nativeCP66IdealLaw k c hc)) :=
    (show (fun n => (R n).observation) = p from funext law) ▸ limit
  have w := (U12B324.native_all_degree_raw_J1_divergence
    (fun n => (R n).rates) (fun n => (R n).label) (fun n => (R n).path)
    (fun n => (R n).law) k c hc l).2
  have e : ∀ᶠ n in atTop, K < (R n).cost := w.eventually (Ioi_mem_nhds fin)
  obtain ⟨N,after⟩ := eventually_atTop.mp e
  exact (not_lt_of_ge (cost N)) (after N le_rfl)

open scoped Classical in
private def robustBall (K : ℝ≥0∞) : Set Obs := (closure (cheap K))ᶜ

open scoped Classical in
private theorem all_rivals_above (K : ℝ≥0∞) {P : Obs} (m : P ∈ robustBall K)
    (R : NativeFiniteCompetitor) (eq : R.observation = P) : K<R.cost := by
  by_contra! c
  exact m (subset_closure (show P∈cheap K from ⟨R,eq,c⟩))

open scoped Classical in
private theorem robust_from_ball (K : ℝ≥0∞) {P : Obs} (m : P ∈ robustBall K) :
    K≤nativeRobustMinimum P := by
  apply le_iInf
  intro r
  have o : IsOpen (robustBall K) := isClosed_closure.isOpen_compl
  have eventually_inside : ∀ᶠ n in atTop, (r.val n).observation ∈ robustBall K :=
    r.property.eventually (o.mem_nhds m)
  have eventually_cost : ∀ᶠ n in atTop, K ≤ (r.val n).cost :=
    eventually_inside.mono (fun _ h => (all_rivals_above K h _ rfl).le)
  exact le_liminf_of_le (h := eventually_cost)

open scoped Classical in
/-- For every finite cap the exact CP66 ideal law has an open neighborhood
excluding **every** actual finite competitor with cost at most that cap.
No explicit numerical radius is asserted. -/
theorem ideal_open_all_rival_exclusion (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    (K : ℝ≥0∞) (fin : K < ⊤) :
    ∃ U : Set Obs, IsOpen U ∧ nativeCP66IdealLaw k c hc ∈ U ∧
      ∀ R : NativeFiniteCompetitor, R.observation ∈ U → K<R.cost :=
  ⟨robustBall K,isClosed_closure.isOpen_compl,ideal_not_closure_cheap k c hc K fin,
    fun _ h => all_rivals_above K h _ rfl⟩

open scoped Classical in
private def tierRival {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c} (T : NativeWordTier k c hc) :=
  A62U12.Ideal.wordRival k (s2 k c hc) T.depth (2^(4*T.depth)) (minMass_pos k)
    T.guarantees (s2_cal k c hc) (by positivity) T.mass_one

open scoped Classical in
private theorem tier_raw_law {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath (Site T.machine)))
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val)) :
    U12B145.rawHiddenLaw (U12B145.nativeRates (tierRival T)) (H.map Subtype.val) := by
  have rival_law : hiddenLaw (A62U12.Ideal.rivalSkeleton (tierRival T)) (H.map Subtype.val) := by
    unfold tierRival A62U12.Ideal.wordRival
    exact A62U12.Ideal.array_law _ _ _ _ _ _ law
  intro l ordered F
  rw [U12B145.nativeRates_frames]
  exact rival_law l ordered F

open scoped Classical in
private def tier_competitor {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath
      (Site T.machine))) [IsProbabilityMeasure H]
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val)) :
    NativeFiniteCompetitor where
  X := Site T.machine
  finite := inferInstance
  eq := inferInstance
  ms := inferInstance
  single := inferInstance
  rates := U12B145.nativeRates (tierRival T)
  path := H
  prob := inferInstance
  law := tier_raw_law T H law
  label := T.color

open scoped Classical in
private theorem tier_cost_finite {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) (H : Measure (RegularPath
      (Site T.machine))) [IsProbabilityMeasure H]
    (law : hiddenLaw (physicalSkeleton T.machine T.mass_one) (H.map Subtype.val)) :
    (tier_competitor T H law).cost<⊤ := by
  let C := tierRival T
  have reciprocal : U12B145.supportedReciprocal (U12B145.nativeRates C) :=
    fun i z => C.reciprocal i z
  change U12B145.extendedEntropy (U12B145.nativeRates C)<⊤
  rw [U12B145.extendedEntropy,ite_eq_left reciprocal]
  exact ENNReal.ofReal_lt_top

open scoped Classical in
/-- The same calibrated finite wordMachine witnesses, not the dyadic
surrogate, have finite exact lift costs and arbitrarily large robust
minima over all finite weak approximants. Threshold slack below the
excluded cap makes the bound strict even after taking an infimum. -/
theorem same_native_witness_robust_cost (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    ∃ T : ℕ → NativeWordTier k c hc,
      ∃ H : ∀ j, Measure (RegularPath (Site (T j).machine)),
        ∃ prob : ∀ j, IsProbabilityMeasure (H j),
          (∀ j,
              hiddenLaw (physicalSkeleton (T j).machine (T j).mass_one)
                ((H j).map Subtype.val)) ∧
            (∀ j d, (H j).map (timeShift d) = H j) ∧
              (∀ j,
                  (((H j).map Subtype.val).map (fun f t => (T j).color (f t))).map
                      A62U12.Ideal.backwards =
                    ((H j).map Subtype.val).map (fun f t => (T j).color (f t))) ∧
                (∀ d W : ℝ,
                    0 ≤ W →
                      Tendsto
                        (fun j =>
                          A62U12.Ideal.eventTV
                            ((A62U12.Ideal.idealFilm k c hc).map (readWindow id d W))
                            ((H j).map (readWindow (T j).color d W ∘ Subtype.val)))
                        atTop (𝓝 0)) ∧
                  let P (j : ℕ) :=
                    U12B232.liftCanonical (@nativeTierObservation k c hc (T j) (H j) (prob j))
                  (∀ j,
                      nativeRobustMinimum (P j) ≤ nativeExactMinimum (P j) ∧
                        nativeExactMinimum (P j) < ⊤) ∧
                    ∀ b : ℝ≥0∞, b < ⊤ → ∀ᶠ j in atTop, b < nativeRobustMinimum (P j) := by
  obtain ⟨T, H, prob, law, stat, rev, tvseq⟩ := native_same_witness_window_sequence k c hc
  have lim := native_tier_window_tv_to_canonical k c hc T H prob tvseq
  refine ⟨T, H, prob, law, stat, rev, tvseq, ?_, ?_⟩
  · intro j
    let _ := prob j
    let X := tier_competitor (T j) (H j) (law j)
    refine ⟨robust_le_exact X.observation, ?_⟩
    apply lt_of_le_of_lt _ (tier_cost_finite (T j) (H j) (law j))
    exact
      iInf_le
        (fun r : { r : NativeFiniteCompetitor // r.observation = X.observation } =>
          r.val.cost)
        ⟨X, rfl⟩
  · intro b fin
    obtain ⟨K, lo, hi⟩ := exists_between fin
    have m : nativeCP66IdealLaw k c hc ∈ robustBall K := ideal_not_closure_cheap k c hc K hi
    have o : IsOpen (robustBall K) := isClosed_closure.isOpen_compl
    exact (lim.eventually (o.mem_nhds m)).mono (fun j h => lo.trans_le (robust_from_ball K h))


open scoped Classical in
private theorem tier_depth_injective {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c} :
    Function.Injective (NativeWordTier.depth (k:=k) (c:=c) (hc:=hc)) := by
  rintro ⟨i,h,g⟩ ⟨j,h',g'⟩ e
  change i=j at e
  subst j
  rfl

open scoped Classical in
private def finiteTierCost {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c} (T : NativeWordTier k c hc) :
    ℝ≥0∞ :=
  U12B145.extendedEntropy (U12B145.nativeRates (tierRival T))

open scoped Classical in
private theorem finite_tier_cost_lt_top {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : NativeWordTier k c hc) : finiteTierCost T < ⊤ := by
  let C := tierRival T
  have reciprocal : U12B145.supportedReciprocal (U12B145.nativeRates C) :=
    fun i z => C.reciprocal i z
  change U12B145.extendedEntropy (U12B145.nativeRates C) < ⊤
  rw [U12B145.extendedEntropy,ite_eq_left reciprocal]
  exact ENNReal.ofReal_lt_top

open scoped Classical in
/-- The very same robustly diverging witness sequence has depths
tending to infinity. A bounded depth fixes a member of a finite
family of genuine finite-cost calibrated generators; no diagonal
reselection of the stationary path or T sequence is needed. -/
theorem native_word_depth_of_robust_divergence {k : ℕ} {c : ℝ} {hc : Real.log (3 / 2) ≤ c}
    (T : ℕ → NativeWordTier k c hc)
    (H : ∀ j, Measure (RegularPath (Site (T j).machine)))
    (prob : ∀ j, IsProbabilityMeasure (H j))
    (law : ∀ j, hiddenLaw (physicalSkeleton (T j).machine (T j).mass_one) ((H j).map Subtype.val))
    (hi : ∀ b : ℝ≥0∞, b<⊤ → ∀ᶠ j in atTop,
      b<nativeRobustMinimum (U12B232.liftCanonical (@nativeTierObservation k c hc (T j) (H j)
        (prob j)))) :
    Tendsto (fun j => (T j).depth) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  let U : Set (NativeWordTier k c hc) := NativeWordTier.depth ⁻¹' Iic N
  have ff : U.Finite := (finite_Iic N).preimage
    (tier_depth_injective (k:=k) (c:=c) (hc:=hc)).injOn
  let B := ff.toFinset.sup finiteTierCost
  have fin : B < ⊤ := (Finset.sup_lt_iff ENNReal.zero_lt_top).mpr (fun x _=>finite_tier_cost_lt_top
    x)
  filter_upwards [hi B fin] with j hj
  by_contra! lt
  let _ := prob j
  let X := tier_competitor (T j) (H j) (law j)
  have hmem : T j ∈ ff.toFinset := ff.mem_toFinset.mpr lt.le
  have bound : X.cost ≤ B := Finset.le_sup (f:=finiteTierCost) hmem
  have min := (robust_le_exact X.observation).trans
    (iInf_le (fun r : {r : NativeFiniteCompetitor // r.observation=X.observation}=>r.val.cost)
      ⟨X,rfl⟩)
  exact (not_lt_of_ge (min.trans bound)) hj

end U12FiniteWitness
