/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B167.StageCharge
public import Mathlib.MeasureTheory.Constructions.Pi

/-! The exact positive holding-time reference for complete microscopic
blocks. Reversal moves each residence length together with its state,
including the original exterior holds. -/

@[expose] public section
namespace U12B169
open Set MeasureTheory
open scoped ENNReal
noncomputable section



/-- A fixed-length trace of hidden states paired with their holding times. -/
abbrev Trace (X : Type*) (n : ℕ) := Fin (n+1)→X×ℝ
/-- Disjoint union of finite state-duration traces over all lengths. -/
abbrev AllTraces (X : Type*) := Σ n : ℕ, Trace X n

variable {X : Type*} [MeasurableSpace X]

/-- Reference measure counting states and using Lebesgue measure for positive holding times. -/
def holdBase : Measure (X×ℝ) :=
  (Measure.count : Measure X).prod (volume.restrict (Ioi (0:ℝ)))

/-- Product state-and-duration reference measure for a trace of fixed length. -/
def ref (n : ℕ) : Measure (Trace X n) :=
  Measure.pi (fun _=>holdBase (X:=X))

variable [Fintype X] [MeasurableSingletonClass X]

omit [Fintype X] in
instance ref_sigma [Finite X] (n : ℕ) : SigmaFinite (ref (X:=X) n) := by
  let := Fintype.ofFinite X
  unfold ref holdBase
  infer_instance

/-- Measurable reversal of the order of the state-duration pairs in a trace. -/
def revE (n : ℕ) : Trace X n ≃ᵐ Trace X n :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1)=>X×ℝ) Fin.revPerm

omit [Fintype X] [MeasurableSingletonClass X] in
theorem rev_apply (n : ℕ) (z : Trace X n) (i : Fin (n + 1)) :
    revE n z i=z i.rev := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin (n+1)=>X×ℝ)
    Fin.revPerm z i.rev
  simpa [revE] using h

omit [Fintype X] [MeasurableSingletonClass X] in
theorem rev_invol (n : ℕ) : Function.Involutive (revE (X:=X) n) := by
  intro z
  funext i
  simp only [rev_apply,Fin.rev_rev]

omit [Fintype X] in
/-- Reversing all state/hold coordinates really preserves the product
of counting measure and positive Lebesgue measure. This is not an
assertion about an iid underlying physical process. -/
theorem ref_preserving [Finite X] (n : ℕ) : MeasurePreserving (revE (X:=X) n) (ref n) (ref n) := by
  classical
  let := Fintype.ofFinite X
  have q : SigmaFinite (holdBase (X:=X)) := by unfold holdBase;infer_instance
  exact measurePreserving_piCongrLeft (fun _ : Fin (n+1)=>holdBase (X:=X)) Fin.revPerm

omit [Fintype X] [MeasurableSingletonClass X] in
theorem measurable_fiber (n : ℕ) : Measurable (Sigma.mk n : Trace X n→AllTraces X) := by
  intro A mA
  change MeasurableSet[⨅ j : ℕ,(inferInstance : MeasurableSpace (Trace X j)).map
    (Sigma.mk j)] A at mA
  exact MeasurableSpace.measurableSet_iInf.mp mA n

omit [Fintype X] [MeasurableSingletonClass X] in
theorem sigma_measurable {Y : Type*} [MeasurableSpace Y] (f : AllTraces X → Y)
    (h : ∀ n, Measurable (fun z : Trace X n=>f ⟨n,z⟩)) : Measurable f := by
  intro A mA
  change MeasurableSet[⨅ j : ℕ,(inferInstance : MeasurableSpace (Trace X j)).map
    (Sigma.mk j)] (f⁻¹' A)
  exact MeasurableSpace.measurableSet_iInf.mpr (fun n=>(h n) mA)

/-- Reverse the trace while keeping its length tag fixed. -/
def allRev : AllTraces X→AllTraces X := fun z=>⟨z.1,revE z.1 z.2⟩

omit [Fintype X] [MeasurableSingletonClass X] in
theorem allRev_invol : Function.Involutive (allRev (X:=X)) := by
  rintro ⟨n,z⟩
  exact congrArg (Sigma.mk n) (rev_invol n z)

omit [Fintype X] [MeasurableSingletonClass X] in
theorem allRev_measurable : Measurable (allRev (X:=X)) := by
  apply sigma_measurable
  intro n
  exact (measurable_fiber n).comp (revE n).measurable

/-- Measurable involution that reverses a trace within each length component. -/
def allRevE : AllTraces X ≃ᵐ AllTraces X where
  toEquiv := Function.Involutive.toPerm allRev allRev_invol
  measurable_toFun := allRev_measurable
  measurable_invFun := allRev_measurable

/-- Sum of the tagged reference measures across all finite trace lengths. -/
def allRef : Measure (AllTraces X) := Measure.sum (fun n=>(ref n).map (Sigma.mk n))

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
theorem allRef_apply [Finite X] {S : Set (AllTraces X)} (mS : MeasurableSet S) :
    allRef S=∑' n,ref n ((Sigma.mk n) ⁻¹' S) := by
  let : Fintype X := Fintype.ofFinite X
  unfold allRef
  rw [Measure.sum_apply _ mS]
  simp_rw [Measure.map_apply (measurable_fiber _) mS]

omit [Fintype X] in
/-- Reversal on the full countable union of true microscopic lengths.
Each length has its own full Lebesgue/counting reference. -/
theorem all_ref_preserving [Finite X] : MeasurePreserving (allRev (X:=X)) allRef allRef := by
  classical
  let := Fintype.ofFinite X
  refine ⟨allRev_measurable,?_⟩
  apply Measure.ext
  intro S mS
  rw [Measure.map_apply allRev_measurable mS,allRef_apply (allRev_measurable mS),allRef_apply mS]
  apply tsum_congr
  intro n
  have hs := (measurable_fiber n) mS
  change ref n (revE n ⁻¹' (Sigma.mk n ⁻¹' S))=_
  rw [←Measure.map_apply (revE n).measurable hs,(ref_preserving (X:=X) n).map_eq]

omit [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X] in
theorem fiber_preimage (n m : ℕ) (T : Set (Trace X n)) :
    (Sigma.mk m : Trace X m→AllTraces X) ⁻¹' (Sigma.mk n '' T)=
      if h : m=n then h ▸ T else ∅ := by
  classical
  split
  · rename_i h
    subst m
    exact (show Function.Injective (Sigma.mk n :
      Trace X n→AllTraces X) from sigma_mk_injective).preimage_image _
  · rename_i h
    ext z
    constructor
    · rintro ⟨u,_,eq⟩
      exact (h (congrArg Sigma.fst eq).symm).elim
    · simp

omit [Fintype X] in
omit [MeasurableSingletonClass X] in
theorem measurable_fiberImage [Finite X] {n : ℕ} {T : Set (Trace X n)} (mT : MeasurableSet T) :
    MeasurableSet (Sigma.mk n '' T : Set (AllTraces X)) := by
  let : Fintype X := Fintype.ofFinite X
  change MeasurableSet[⨅ j : ℕ,(inferInstance : MeasurableSpace (Trace X j)).map (Sigma.mk j)] _
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro m
  change MeasurableSet ((Sigma.mk m) ⁻¹' (Sigma.mk n '' T))
  rw [fiber_preimage]
  split
  · rename_i h
    subst m
    exact mT
  · exact MeasurableSet.empty

omit [MeasurableSingletonClass X] in
omit [Fintype X] in
theorem allRef_fiberImage [Finite X] {n : ℕ} {T : Set (Trace X n)} (mT : MeasurableSet T) :
    allRef (Sigma.mk n '' T)=ref n T := by
  classical
  let := Fintype.ofFinite X
  rw [allRef_apply (measurable_fiberImage mT)]
  rw [tsum_eq_single n]
  · simp [fiber_preimage]
  · intro m h
    simp [fiber_preimage,h]

omit [Fintype X] in
instance allRef_sigma [Finite X] : SigmaFinite (allRef (X:=X)) := by
  let := Fintype.ofFinite X
  let F (q : ℕ×ℕ) : Set (AllTraces X) := (Sigma.mk q.1) '' spanningSets (ref q.1) q.2
  apply Measure.sigmaFinite_of_countable (S:=range F) (countable_range _)
  · rintro _ ⟨⟨n,m⟩,rfl⟩
    change allRef (Sigma.mk n '' spanningSets (ref n) m)<⊤
    rw [allRef_fiberImage (measurableSet_spanningSets _ _)]
    exact measure_spanningSets_lt_top _ _
  · apply eq_univ_of_forall
    rintro ⟨n,z⟩
    obtain ⟨m,hm⟩ := (iUnion_eq_univ_iff.mp (iUnion_spanningSets (ref n))) z
    exact ⟨F (n,m),⟨(n,m),rfl⟩,z,hm,rfl⟩

end
end U12B169
