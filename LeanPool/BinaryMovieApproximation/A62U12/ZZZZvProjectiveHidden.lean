/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZtThinSkeleton
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZuCompactExtension

/-! The actual finite-dimensional laws and their stationary global extension.
Projectivity is verified on finite atoms by integrating out the deleted
hidden states, not postulated as a Kolmogorov premise. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open MeasureTheory Set
open scoped ENNReal
variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] (K :
    Skeleton S) (seed : S)
/-- Increasingly sorted list of the chosen observation times. -/
def timeList (I : Finset ℝ) := I.sort (·≤·)
theorem ordered_timeList (I : Finset ℝ) : (timeList I).Pairwise (·<·) := by
  exact I.sortedLT_sort.pairwise
theorem thin_timeList {I J : Finset ℝ} (sub : J ⊆ I) :
    (timeList I).filter (fun t => decide (t∈J))=timeList J := by
  classical
  let l := (timeList I).filter (fun t => decide (t∈J))
  have eq : l.toFinset = J := by
    ext t
    have mem : t ∈ l.toFinset ↔ t ∈ I ∧ t ∈ J := by simp [l, timeList]
    exact mem.trans ⟨fun h => h.2, fun h => ⟨sub h, h⟩⟩
  have e := (List.toFinset_sort (r:= (·≤·)) ((I.sort_nodup _).filter (fun t => decide (t∈J)))).mpr
    ((I.pairwise_sort (·≤·)).filter _)
  change l=timeList J
  rw [←eq];exact e.symm
/-- Sample the skeleton at the chosen times in chronological order. -/
def meshSample (I : Finset ℝ) := sampled K seed none (timeList I)
/-- Restrict the mesh sample law to the coordinates in its finite index set. -/
def marginal (I : Finset ℝ) : Measure (I→S) := (meshSample K seed I).map (I.restrict
    (π:=fun _ => S))
theorem mesh_sub_event {I J : Finset ℝ} (sub : J ⊆ I) (F : ℝ → Set S) :
    meshSample K seed I (coordEvent F (timeList J)) = frameWeight K F none (timeList J) := by
  have h := sampled_thin K seed F (fun t => decide
    (t∈J)) none (timeList I) (ordered_timeList I) (by simp)
  rwa [thin_timeList sub] at h
theorem sample_probability (I : Finset ℝ) : IsProbabilityMeasure (meshSample K seed I) := by
  constructor
  have h := mesh_sub_event K seed (I:=I) (J:=∅) (Finset.empty_subset _) (fun _ => (univ : Set S))
  simpa [coordEvent,timeList,frameWeight] using h
/-- Require the specified single state at chosen times and allow every state elsewhere. -/
def assignment (I : Finset ℝ) (v : I → S) (t : ℝ) : Set S := if h : t∈I then {v ⟨t,h⟩} else univ
omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem cylinder_assignment (I : Finset ℝ) (v : I → S) :
    (I.restrict (π:=fun _ => S)) ⁻¹' {v} = coordEvent (assignment I v) (timeList I) := by
  ext f; change (I.restrict f=v) ↔ ∀ t∈timeList I,f t∈assignment I v t
  constructor
  · intro eq t ht
    have h : t∈I := by simpa [timeList] using ht
    simpa [assignment,h] using congrFun eq ⟨t,h⟩
  · intro h;funext t
    simpa [assignment,t.property] using h t.val (by simp [timeList])
theorem marginal_projective : IsProjectiveMeasureFamily (α:=fun _ : ℝ => S) (marginal K seed) := by
  classical
  intro I J sub;apply Measure.ext_of_singleton;intro f
  unfold marginal
  rw [Measure.map_map (Finset.measurable_restrict₂ sub) (Finset.measurable_restrict I)]
  change (meshSample K seed J).map J.restrict {f}=(meshSample K seed I).map J.restrict {f}
  rw [Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _),
    Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton
      _),cylinder_assignment,
    mesh_sub_event K seed (Finset.Subset.refl J),mesh_sub_event K seed sub]
/-- The path law has the prescribed mass on every strictly ordered observation cylinder. -/
def hiddenLaw (μ : Measure (ℝ → S)) := ∀ (l : List ℝ), l.Pairwise (· < ·) → ∀ F : ℝ→Set S,
    μ (coordEvent F l)=frameWeight K F none l
include seed in
theorem global_hidden_measure : ∃ μ : Measure (ℝ→S),IsProbabilityMeasure μ ∧ hiddenLaw K μ ∧
    ∀ ν,hiddenLaw K ν→ν=μ := by
  classical
  have mp (I : Finset ℝ) : IsProbabilityMeasure (marginal K seed I) := by
    let := sample_probability K seed I
    exact (inferInstance : IsProbabilityMeasure ((meshSample K seed I).map (I.restrict
      (π:=fun _ => S))))
  obtain ⟨μ,mass,lim,unique⟩ := finite_state_extension (marginal K seed) (marginal_projective K
    seed)
  have law : hiddenLaw K μ := by
    intro l hl F
    let I := l.toFinset
    have e : timeList I=l := (List.toFinset_sort (·≤·) hl.nodup).mpr (hl.imp (fun h => le_of_lt h))
    let E := {g : I→S | ∀ t:I,g t∈F t.val}
    have mE : MeasurableSet E := (Set.toFinite _).measurableSet
    have ev : (I.restrict (π:=fun _ => S)) ⁻¹' E=coordEvent F l := by
      ext f;change (∀ t:I,f t.val∈F t.val) ↔ ∀ t∈l,f t∈F t
      exact ⟨fun h t ht => h ⟨t,by simpa [I] using ht⟩,
        fun h t => h t (List.mem_toFinset.mp t.property)⟩
    have eq := congrArg (fun m : Measure (I→S) => m E) (lim I)
    change μ.map I.restrict E=(meshSample K seed I).map I.restrict E at eq
    simp only [Measure.map_apply (Finset.measurable_restrict (X:=fun _ => S) I) mE,ev] at eq
    exact eq.trans (e ▸ mesh_sub_event K seed (Finset.Subset.refl I) F)
  refine ⟨μ,mass,law,fun ν hν => unique ν ?_⟩
  intro I;rw [←lim I];apply Measure.ext_of_singleton;intro f
  rw [Measure.map_apply (Finset.measurable_restrict I) (measurableSet_singleton _),Measure.map_apply
    (Finset.measurable_restrict I) (measurableSet_singleton _),cylinder_assignment]
  exact (hν _ (ordered_timeList I) _).trans (law _ (ordered_timeList I) _).symm
end A62U12.Path
