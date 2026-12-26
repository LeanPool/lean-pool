/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzeModification

/-! Actual bi-infinite stationary hidden path measure on the subtype of
right-continuous, left-limited finite-state paths, with the trace/evaluation
sigma-algebra, its measurable translations and all physical observations. -/

@[expose] public section
noncomputable section


namespace A62U12.Path
open MeasureTheory Set A62U12.Flow A62U12.Physical A62U12.Palm
open scoped ENNReal
variable {S : Type*}
theorem translate_regular (d : ℝ) {f : ℝ → S} (h : stepRegular f) : stepRegular
    (translatePath d f) := by
  intro t
  obtain ⟨⟨b,hb,hr⟩,a,ha,y,hl⟩ := h (t+d)
  exact ⟨⟨b-d,by linarith,fun s hs sb => hr (s+d) (by linarith) (by linarith)⟩,
    ⟨a-d,by linarith,y,fun s as' st => hl (s+d) (by linarith) (by linarith)⟩⟩
/-- Translate the time argument of a regular path, preserving its regularity. -/
def timeShift (d : ℝ) (f : RegularPath S) :
    RegularPath S := ⟨translatePath d f.val,translate_regular d f.property⟩
theorem timeShift_action (a b : ℝ) (f : RegularPath S) :
    timeShift 0 f=f ∧ timeShift a (timeShift b f)=timeShift (a+b) f := by
  constructor <;> apply Subtype.ext <;> funext t <;> simp [timeShift,translatePath,add_assoc]
variable [MeasurableSpace S]
theorem timeShift_meas (d : ℝ) : Measurable (timeShift (S:=S) d) :=
  ((translate_meas d).comp measurable_subtypeVal).subtype_mk
theorem regular_law_ext (P Q : Measure (RegularPath S)) (h : P.map Subtype.val =
    Q.map Subtype.val) :
    P=Q := by
  apply Measure.ext;intro E mE
  obtain ⟨T,mT,e⟩ := mE
  rw [←e,←Measure.map_apply measurable_subtypeVal mT,h,Measure.map_apply measurable_subtypeVal mT]
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
variable [MeasurableSpace (Site A)] [MeasurableSingletonClass
    (Site A)] [MeasurableSpace W] [MeasurableSingletonClass W]
theorem stationary_cadlag_realization (nm : (∑ x, rho A x) = 1) :
    ∃ P : Measure (RegularPath (Site A)),IsProbabilityMeasure P ∧ hiddenLaw (physicalSkeleton A
      nm) (P.map Subtype.val) ∧
    (∀ Q : Measure (RegularPath (Site A)),hiddenLaw (physicalSkeleton A nm)
      (Q.map Subtype.val)→Q=P) ∧
    (∀ d,P.map (timeShift d)=P) ∧
    ∀ (c : W→Bool) (d T : ℝ),0≤T →
      let Q := P.map (readWindow (fun x => c x.1.1) d T ∘ Subtype.val)
      realizesGenerator A c T Q ∧ (∀ ν,realizesGenerator A c T ν→ν=Q) ∧
      ∀ E,MeasurableSet E→Q E=lawEvent A c T E := by
  classical
  obtain ⟨μ,pm,law,uniq,stat,obs⟩ := common_physical_movies A nm
  have ns : Nonempty (Site A) := by
    by_contra! h;have e : IsEmpty (Site A) := not_nonempty_iff.mp (by simpa using h);simp at nm
  let P := μ.map (takeRegular ns.some)
  have push : P.map Subtype.val=μ := modification_law ns.some (dom A) (dom_pos A).le (mismatch_bound
    A nm law)
  refine ⟨P,(inferInstance : IsProbabilityMeasure (μ.map _)),push ▸ law,?_,?_,?_⟩
  · intro Q hh;apply regular_law_ext;rw [push];exact uniq _ hh
  · intro d;apply regular_law_ext
    rw [Measure.map_map measurable_subtypeVal (timeShift_meas d),push]
    change P.map (translatePath d ∘ Subtype.val)=μ
    rw [←Measure.map_map (translate_meas d) measurable_subtypeVal,push,stat]
  · intro c d T hT
    simp only [←Measure.map_map (readWindow_meas ..) measurable_subtypeVal,push]
    exact obs c d T hT
end A62U12.Path
