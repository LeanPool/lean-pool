/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZyGlobalObservation

/-! All translated finite windows of the one bi-infinite hidden stationary
measure project to the same physical stopped binary movie laws of CP12. -/

@[expose] public section
noncomputable section


namespace A62U12.Path
open MeasureTheory Set A62U12.Flow A62U12.Physical A62U12.Palm A62U12.Window
open scoped ENNReal NNReal
/-- Read a Boolean movie on the window starting at the specified offset in a hidden path. -/
def readWindow {S : Type*} (c : S → Bool) (d T : ℝ) (f : ℝ → S) (t : Icc 0 T) := c (f (t+d))
theorem readWindow_meas {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (c : S → Bool) (d T : ℝ) : Measurable (readWindow c d T) := by
  classical
  let := Fintype.ofFinite S
  exact
    Measurable.of_eval (fun t => (measurable_of_countable c).comp (measurable_pi_apply ((t:ℝ)+d)))
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
variable [MeasurableSpace (Site A)] [MeasurableSingletonClass (Site A)]
theorem projected_generator (nm : (∑ x,
    rho A x) = 1) {μ : Measure (ℝ → Site A)} (law : hiddenLaw (physicalSkeleton A nm) μ)
    (c : W → Bool) (T : ℝ) : realizesGenerator A c T (μ.map (readWindow
      (fun x => c x.1.1) 0 T)) := by
  intro l h
  let b : Site A→Bool := fun x => c x.1.1
  rw [Measure.map_apply (readWindow_meas ..) (meshEvent_meas ..)]
  have e : readWindow b 0 T ⁻¹' meshEvent T 0 l=traceEvent (absoluteFrames b 0 l) := by
    ext f;rw [absolute_event]
    have eq : readWindow b 0 T f=fun t : Icc 0 T => (b ∘ f) t := by ext t;simp [readWindow]
    change readWindow b 0 T f∈meshEvent T 0 l ↔ _
    rw [eq];exact clip_accepts T 0 l le_rfl h.le (b ∘ f)
  rw [e,hidden_weak_rectangles _ law (fun t x y
    => by by_cases h : x=y <;> simp [physical_instant A nm,h]) _ (absolute_sorted ..).1,
    trace_ordinary A nm,origin_whole A nm]
variable [MeasurableSpace W] [MeasurableSingletonClass W]
theorem common_physical_movies (nm : (∑ x, rho A x) = 1) :
    ∃ μ : Measure (ℝ→Site A),IsProbabilityMeasure μ ∧ hiddenLaw (physicalSkeleton A nm) μ ∧
      (∀ ν,hiddenLaw (physicalSkeleton A nm) ν→ν=μ) ∧ (∀ d,μ.map (translatePath d)=μ) ∧
      ∀ (c : W→Bool) (d T : ℝ),0≤T →
        let Q := μ.map (readWindow (fun x => c x.1.1) d T)
        realizesGenerator A c T Q ∧ (∀ ν,realizesGenerator A c T ν→ν=Q) ∧
        ∀ E,MeasurableSet E→Q E=lawEvent A c T E := by
  obtain ⟨μ,pm,law,stat,unique⟩ := physical_global_stationary A nm
  refine ⟨μ,pm,law,unique,stat,?_⟩
  intro c d T hT
  let b : Site A→Bool := fun x => c x.1.1
  have comp : readWindow b 0 T ∘ translatePath d=readWindow b d T := by
    funext f t;simp [readWindow,translatePath]
  have sh : μ.map (readWindow b d T)=μ.map (readWindow b 0 T) := by
    rw [←comp,←Measure.map_map (readWindow_meas ..) (translate_meas ..),stat]
  change realizesGenerator A c T (μ.map (readWindow b d T)) ∧ _
  have gen : realizesGenerator A c T (μ.map
    (readWindow b d T)) := sh ▸ projected_generator A nm law c T
  obtain ⟨Q,_,_,val,uq⟩ := stationary_observation_law A nm T hT c
  have eq := uq _ gen
  exact ⟨gen,fun ν hh => (uq ν hh).trans eq.symm,fun E hm => eq ▸ val E hm⟩
end A62U12.Path
