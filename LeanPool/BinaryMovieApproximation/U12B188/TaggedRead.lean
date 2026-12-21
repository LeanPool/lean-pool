/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B188.ColorStop

/-! A single actual physical record on the tagged space, selected
from the disjoint observed microscopic lengths. -/

@[expose] public section
namespace U12B188
open A62U12.Ideal A62U12.Path U12B169 U12B172 U12B176 U12B179 U12B182 U12B184 MeasureTheory
  Set Filter
open scoped ENNReal Topology Function
noncomputable section



variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

open scoped Classical in
/-- Some finite prefix completes the required gate block with a final exit. -/
def hasBlock (d : X → Bool) (k : ℕ) (m : PositiveRay X) :=
  ∃ n,m∈observedStop d k n univ

open scoped Classical in
/-- Rays for which the stopping rule eventually completes a block. -/
def finished (d : X → Bool) (k : ℕ) : Set (PositiveRay X) := {m | hasBlock d k m}

open scoped Classical in
theorem finished_meas (d : X → Bool) (k : ℕ) : MeasurableSet (finished d k) := by
  unfold finished hasBlock
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion (fun n=>observedStop_meas d k n MeasurableSet.univ)

open scoped Classical in
/-- Fallback one-state trace with the supplied label and zero holding time. -/
def defaultTag (x : X) : AllTraces X := ⟨0,fun _=>(x,0)⟩

open scoped Classical in
/-- Read the first completed block, tagging it by its stopping index; otherwise return the
fallback trace. -/
def taggedRead (x : X) (d : X → Bool) (k : ℕ) (m : PositiveRay X) : AllTraces X :=
  if h : hasBlock d k m then ⟨Nat.find h,(readPrefix (Nat.find h+1) m).1⟩ else defaultTag x

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem tagged_at (x : X) (d : X → Bool) (k n : ℕ) (m : PositiveRay X)
    (p : m ∈ observedStop d k n univ) :
    taggedRead x d k m=⟨n,(readPrefix (n+1) m).1⟩ := by
  have yes : hasBlock d k m := ⟨n,p⟩
  have eq : Nat.find yes=n := by
    by_contra ne
    exact (disjoint_left.mp (stop_disjoint d k ne) (Nat.find_spec yes) p)
  rw [taggedRead,dite_eq_left yes,eq]

open scoped Classical in
omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem observed_membership (d : X → Bool) (k n : ℕ) (A : Set (Trace X n)) (m : PositiveRay X) :
    m∈observedStop d k n A↔m∈observedStop d k n univ ∧ (readPrefix (n+1) m).1∈A := by
  change (_ ∧ _)↔(_ ∧ _∈univ)∧_
  simp only [mem_univ,and_true,mem_preimage]

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem tagged_preimage (x : X) (d : X → Bool) (k : ℕ) (S : Set (AllTraces X)) :
    taggedRead x d k ⁻¹' S∩finished d k=
      ⋃ n,observedStop d k n ((Sigma.mk n : Trace X n→AllTraces X) ⁻¹' S) := by
  ext m
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨n,hn⟩:=b
    apply mem_iUnion.mpr
    refine ⟨n,(observed_membership d k n _ m).mpr ⟨hn,?_⟩⟩
    change taggedRead x d k m∈S at a
    rw [tagged_at x d k n m hn] at a
    exact a
  · intro h
    obtain ⟨n,hn⟩:=mem_iUnion.mp h
    obtain ⟨p,q⟩:=(observed_membership d k n _ m).mp hn
    refine ⟨?_,⟨n,p⟩⟩
    change taggedRead x d k m∈S
    rw [tagged_at x d k n m p]
    exact q

open scoped Classical in
theorem taggedRead_meas (x : X) (d : X → Bool) (k : ℕ) : Measurable (taggedRead x d k) := by
  intro S mS
  have eq : taggedRead x d k ⁻¹' S=
      (taggedRead x d k ⁻¹' S∩finished d k)∪((finished d k)ᶜ∩{m | defaultTag x∈S}) := by
    ext m
    by_cases h : hasBlock d k m
    · simp [finished,h]
    · simp [finished,h,taggedRead]
  rw [eq,tagged_preimage x d k S]
  exact (MeasurableSet.iUnion (fun n=>observedStop_meas d k n ((measurable_fiber n) mS))).union
    ((finished_meas d k).compl.inter (MeasurableSet.const _))

open scoped Classical in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem observed_fibers_disjoint (d : X → Bool) (k : ℕ) (S : Set (AllTraces X)) :
    Pairwise (Disjoint on (fun n=>observedStop d k n ((Sigma.mk n :
      Trace X n→AllTraces X) ⁻¹' S))) := by
  intro i j ne
  exact (stop_disjoint d k ne).mono
    (fun m h=>((observed_membership d k i _ m).mp h).1)
    (fun m h=>((observed_membership d k j _ m).mp h).1)

open scoped Classical in
omit [Fintype X] in
omit [DecidableEq X] in
omit [MeasurableSingletonClass X] in
omit [MeasurableSpace X] in
theorem bilateral_timeShift [Finite X]
    (d : X → Bool) (f : RegularPath X) (a : ℝ) (h : Bilateral d f) :
    Bilateral d (timeShift a f) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  intro fw t ht
  exact (ahead_shift d fw f a t).mpr (h fw (a+t) ((ingress_shift d f a t).mp ht))

open scoped Classical in
/-- Mixture of pinned futures from inside states weighted by their entering mass. -/
def outerRayLaw (C : Rival X) (P : Measure (RegularPath X)) (d : X → Bool) : Measure
    (PositiveRay X) :=
  ∑ x : Inside d,ENNReal.ofReal (entering C d x) • pinnedFuture C P x

open scoped Classical in
omit [DecidableEq X] [MeasurableSingletonClass X] in
theorem outerRay_apply (C : Rival X) (P : Measure (RegularPath X)) (d : X → Bool)
    {B : Set (PositiveRay X)} (_mB : MeasurableSet B) :
    outerRayLaw C P d B=∑ x : Inside d,ENNReal.ofReal (entering C d x)*pinnedFuture C P x B := by
  rw [outerRayLaw,_root_.sum_apply (Finset.univ : Finset (Inside d)) _ _]
  simp only [_root_.smul_apply,smul_eq_mul]

variable (C : Rival X) (P : Measure (RegularPath X)) [IsProbabilityMeasure P]
variable (law : hiddenLaw (rivalSkeleton C) (P.map Subtype.val))

open scoped Classical in
include law in
theorem outerRay_ready_null (d : X → Bool) :
    outerRayLaw C P d {m | ¬fullReady m}=0 := by
  have h (x : X) : pinnedFuture C P x {m | ¬fullReady m}=0 := by
    have ae : ∀ᵐ m ∂pinnedFuture C P x,∀ n : ℕ,ready n m :=
      ae_all_iff.mpr (fun n=>ready_ae C P law n x)
    exact ae_iff.mp ae
  have mb : MeasurableSet {m : PositiveRay X | ¬fullReady m} := fullReady_meas.compl
  simp [outerRay_apply C P d mb,h]

open scoped Classical in
include law in
theorem outerRay_native (d : X → Bool) {B : Set (PositiveRay X)} (mB : MeasurableSet B) :
    (∫⁻ f,nativeCount d 0 (outerFutureMark B) f ∂P)=outerRayLaw C P d B := by
  rw [outerRay_apply C P d mB,native_outer_future_mean C P law d mB]

open scoped Classical in
include law in
/-- Honest finite completion at the physical outer anchor, under
the true native crossing intensity, not under added ergodicity. -/
theorem native_finished_ae (seed : X) (d : X → Bool) (k : ℕ) (hk : 0 < k) :
    ∀ᵐ m ∂outerRayLaw C P d,m∈finished d k := by
  let G : Set (PositiveRay X) := {m | ¬fullReady m}
  have mG : MeasurableSet G := fullReady_meas.compl
  have aeRec : ∀ᵐ f ∂P,Bilateral d f := eventually_all.mpr (fun fw=>native_recurrent C P law seed d
    fw)
  rw [ae_iff]
  change outerRayLaw C P d (finished d k)ᶜ=0
  rw [←outerRay_native C P law d (finished_meas d k).compl]
  have le : ∀ᵐ f ∂P,nativeCount d 0 (outerFutureMark (finished d k)ᶜ) f≤
      nativeCount d 0 (outerFutureMark G) f := aeRec.mono (fun f hf=>by
    rw [nativeCount_as_measure,nativeCount_as_measure]
    apply measure_mono
    intro t ht
    refine ⟨ht.1,ht.2.1,?_⟩
    change ¬fullReady (wholeAfter t f)
    intro yes
    have p0 : ingress d (timeShift t f) 0 :=
      (ingress_shift d f t 0).mpr (by simpa using ht.2.1)
    have found := physical_stopping_exists d (timeShift t f) (bilateral_timeShift d f t
      hf) p0 yes k hk
    have bad : wholeAfter t f∉finished d k := ht.2.2
    exact bad found)
  apply le_antisymm _ bot_le
  exact (lintegral_mono_ae le).trans (le_of_eq ((outerRay_native C P law d mG).trans
    (outerRay_ready_null C P law d)))

end
end U12B188
