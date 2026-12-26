/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B229.CanonicalJ1
public import LeanPool.BinaryMovieApproximation.U12B226.OriginalTheorem

/-! Borel evaluations and the original weak-law implication directly
on canonical J1 Borel probability laws. -/

@[expose] public section
namespace U12B229
open Set Filter MeasureTheory A62U12.Path A62U12.Flow
open U12B105 U12B143 U12B145 U12B176 U12B182 U12B206 U12B209 U12B213 U12B216 U12B220 U12B223 U12B226
open scoped ENNReal NNReal Topology
noncomputable section





/-- Equip Boolean films locally with their native time-change metric. -/
local instance : MetricSpace Film := nativeMetric
/-- Equip Boolean films locally with the topology of the native metric. -/
local instance : TopologicalSpace Film := nativeTopology

/-- Films that take the specified Boolean value throughout the open interval. -/
def flatOn (a b : ℝ) (u : Bool) : Set Film := {f | ∀ t∈Ioo a b,f.val t=u}

theorem flatOn_closed (a b : ℝ) (u : Bool) : IsClosed (flatOn a b u) := by
  rw [←isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro f nf
  change ¬∀ t∈Ioo a b,f.val t=u at nf
  push Not at nf
  obtain ⟨t,tm,tne⟩:=nf
  obtain ⟨⟨r,tr,fr⟩,_⟩:=f.property t
  obtain ⟨x,xm,xno⟩:=no_break_between f (lt_min tr tm.2)
  have neq : f.val x≠u := (fr x xm.1.le (xm.2.trans_le (min_le_left ..))) ▸ tne
  have cl := eval_locally_constant native_clock_chart f x xno
  exact cl.mono fun g gg hg=>neq (gg.symm.trans (hg x ⟨tm.1.trans xm.1,
    xm.2.trans_le (min_le_right ..)⟩))

theorem evalSet_borel (t : ℝ) (u : Bool) :
    @MeasurableSet Film (borel Film) {f | f.val t=u} := by
  let : MeasurableSpace Film := borel Film
  let : BorelSpace Film := ⟨rfl⟩
  let b (n : ℕ) : ℝ := t+1/(n+1)
  have p (n : ℕ) : t<b n := by exact lt_add_of_pos_right _ (one_div_pos.mpr (by positivity))
  have e : {f : Film | f.val t=u}=⋃ n : ℕ,flatOn t (b n) u := by
    ext f
    obtain ⟨⟨r,tr,fr⟩,_⟩:=f.property t
    constructor
    · intro ft
      obtain ⟨n,hn⟩:=exists_nat_one_div_lt (sub_pos.mpr tr)
      exact mem_iUnion.mpr ⟨n,fun x xm=>(fr x xm.1.le (xm.2.trans
        (by dsimp [b];linarith))).trans ft⟩
    · intro fe
      obtain ⟨n,fn⟩:=mem_iUnion.mp fe
      let x := (t+min r (b n))/2
      have q := lt_min tr (p n)
      have l : t<x := by dsimp [x];linarith
      have h : x<min r (b n) := by dsimp [x];linarith
      exact (fr _ l.le (h.trans_le (min_le_left ..))).symm.trans (fn x ⟨l,h.trans_le
        (min_le_right ..)⟩)
  rw [e]
  exact MeasurableSet.iUnion fun n=>(flatOn_closed t (b n) u).measurableSet

/-- The old evaluation measurable space embeds into the actual
canonical Borel space, on the very same regular physical films. -/
theorem coordinate_le_borel : (inferInstance : MeasurableSpace Film)≤borel Film := by
  let : MeasurableSpace Film := borel Film
  have m : Measurable (Subtype.val : Film→ℝ→Bool) := Measurable.of_eval fun t=>by
    apply measurable_to_countable'
    intro u
    exact evalSet_borel t u
  exact m.comap_le

theorem borel_break (t : ℝ) : @MeasurableSet Film (borel Film) (breakAt t) :=
  coordinate_le_borel _ (break_measurable t)

/-- Probability laws on films with the Borel measurable structure from the native topology. -/
abbrev NativeBorelProbability := @ProbabilityMeasure Film (borel Film)

/-- Weak topology of probability measures on the native Borel space of Boolean films. -/
@[instance_reducible]
def borelWeakTopology : TopologicalSpace NativeBorelProbability := by
  letI : MeasurableSpace Film := borel Film
  letI : BorelSpace Film := ⟨rfl⟩
  exact (inferInstance : TopologicalSpace (ProbabilityMeasure Film))

/-- Use weak convergence of native Borel probability laws in this section. -/
local instance : TopologicalSpace NativeBorelProbability := borelWeakTopology

/-- Literal coordinate observation of the same Borel law. -/
def measuredCoordinates (P : NativeBorelProbability) : ProbabilityMeasure Film := by
  let μ : @Measure Film (borel Film) := P
  have m : @Measurable Film Film (borel Film) inferInstance id := fun _ h=>coordinate_le_borel _ h
  let out := @Measure.map Film Film (borel Film) inferInstance id μ
  have h : IsProbabilityMeasure out := (Measure.isProbabilityMeasure_map_iff
    m.aemeasurable).mpr inferInstance
  exact ⟨out,h⟩

theorem measuredCoordinates_apply (P : NativeBorelProbability) {S : Set Film}
    (mS : MeasurableSet S) :
    (measuredCoordinates P : Measure Film) S=(@ProbabilityMeasure.toMeasure Film
      (borel Film) P) S := by
  unfold measuredCoordinates
  have m : @Measurable Film Film (borel Film) inferInstance id := fun _ h=>coordinate_le_borel _ h
  exact @Measure.map_apply Film Film (borel Film) inferInstance P _ m S mS

theorem j1_borel_words (Vₙ : ℕ → NativeBorelProbability) (V : NativeBorelProbability)
    (weak : Tendsto Vₙ atTop (𝓝 V)) (st : lineStationary (measuredCoordinates V : Measure Film))
    (h : ℝ) :
    WordConverges (fun n=>(measuredCoordinates (Vₙ n):Measure Film).map (sample h))
      ((measuredCoordinates V:Measure Film).map (sample h)) := by
  intro A a
  let E : Set Film := {f | ∀ j : A,f.val ((j:ℝ)*h)=a j}
  let W : Set GridWord := {g | ∀ j : A,g j=a j}
  have raw : MeasurableSet W := by
    dsimp only [W]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter
      (fun j : A=>measurableSet_eq_fun (measurable_pi_apply (j:ℤ)) measurable_const)
  have mE : MeasurableSet E := (sample_measurable h) raw
  have val (Z : NativeBorelProbability) :
      finiteWordLaw ((measuredCoordinates Z:Measure Film).map (sample h)) A a=
        ((@ProbabilityMeasure.toMeasure Film (borel Film) Z) E).toReal := by
    unfold finiteWordLaw Measure.real
    rw [Measure.map_apply (sample_measurable h) raw]
    exact congrArg ENNReal.toReal (measuredCoordinates_apply Z mE)
  have noJump (t : ℝ) : (@ProbabilityMeasure.toMeasure Film (borel Film) V) (breakAt t)=0 := by
    rw [←measuredCoordinates_apply V (break_measurable t)]
    exact stationary_no_fixed_break _ st t
  simp only [val]
  let : MeasurableSpace Film := borel Film
  let : BorelSpace Film := ⟨rfl⟩
  have bound : frontier E⊆⋃ j : A,breakAt ((j:ℝ)*h) := by
    intro f ff
    by_contra ne
    have eq : ∀ᶠ g in 𝓝 f,∀ j : A,g.val ((j:ℝ)*h)=f.val ((j:ℝ)*h) :=
      Filter.eventually_all.mpr (fun j=>eval_locally_constant native_clock_chart f _
        (fun here=>ne (mem_iUnion.mpr ⟨j,here⟩)))
    by_cases mem : f∈E
    · exact ff.2 (mem_interior_iff_mem_nhds.mpr
        (eq.mono fun g hg j=>(hg j).trans (mem j)))
    · have aux : Eᶜ∈𝓝 f := eq.mono fun g hg gm=>mem (fun j=>(hg j).symm.trans (gm j))
      have e : f∈interior Eᶜ := mem_interior_iff_mem_nhds.mpr aux
      rw [interior_compl] at e
      exact e ff.1
  have z : (V : Measure Film) (frontier E)=0 := measure_mono_null bound (measure_iUnion_null fun
    j=>noJump _)
  exact (ENNReal.tendsto_toReal (measure_ne_top (V : Measure Film) E)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak z)

/-- Original S2 theorem with actual canonical local J1 weak convergence
of the observed Borel probability laws. The equality identifies their
coordinate law with the literal raw finite source observation. -/
theorem original_j1_borel_overlap {I : Type*} {S : I → ℕ → Type*}
    [∀ i n, Fintype (S i n)] [∀ i n, DecidableEq (S i n)] [∀ i n, MeasurableSpace (S i n)]
    [∀ i n, MeasurableSingletonClass (S i n)]
    (C : ∀ i n, StationaryRates (S i n)) (b : ∀ i n, S i n → Bool)
    (P : ∀ i n, Measure (RegularPath (S i n))) [∀ i n, IsProbabilityMeasure (P i n)]
    (law : ∀ i n, rawHiddenLaw (C i n) ((P i n).map Subtype.val))
    (Vₙ : I → ℕ → NativeBorelProbability) (V : NativeBorelProbability)
    (obs : ∀ i n, (measuredCoordinates (Vₙ i n) : Measure Film) = (P i n).map (U12B213.colorFilm
      (b i n)))
    (weak : ∀ i, Tendsto (Vₙ i) atTop (𝓝 V))
    (st : lineStationary (measuredCoordinates V : Measure Film))
    (fin : Integrable trueCount (measuredCoordinates V : Measure Film))
    (rp : 0 < ∫ f, trueCount f ∂(measuredCoordinates V : Measure Film))
    {k : ℕ} (hk : 0 < k) (proper : ∀ᵐ f ∂(measuredCoordinates V : Measure Film),
      properPackets f (2 * k - 1) (2 * k))
    {G : Set (Fin (2 * k - 1) → ℝ)} (mG : MeasurableSet G)
    (left : wholeMean (measuredCoordinates V : Measure Film) (2 * k - 1) (2 * k)
      (leftRead k ⁻¹' frontier G) = 0)
    (right : wholeMean (measuredCoordinates V : Measure Film) (2 * k - 1) (2 * k)
      (rightRead k ⁻¹' frontier G) = 0)
    (vfin : (⨅ i, liminf (fun n => extendedEntropy (C i n)) atTop) < ∞) :
    let cost := ⨅ i,liminf (fun n=>extendedEntropy (C i n)) atTop
    let r := ∫ f,trueCount f ∂(measuredCoordinates V:Measure Film)
    originalOverlapConclusion (actualSelectedReal (measuredCoordinates V:Measure Film) hk G r)
      r k cost.toReal := by
  let Praw (i : I) (n : ℕ) := (P i n).map Subtype.val
  let _ (i : I) (n : ℕ) : IsProbabilityMeasure (Praw i n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr inferInstance
  have wc (i : I) (j : ℕ) :
      WordConverges (fun n=>(Praw i n).map (rivalGridWord (b i n) (mesh j)))
        ((measuredCoordinates V:Measure Film).map (sample (mesh j))) := by
    have w := j1_borel_words (Vₙ i) V (weak i) st (mesh j)
    simp_rw [obs i,sample_actual_source] at w
    exact w
  exact original_raw_same_selector_overlap C b Praw law (measuredCoordinates
    V) wc st fin rp hk proper mG left right vfin

end
end U12B229
