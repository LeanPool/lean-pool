/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzhCappedMovie

/-! Supports the binary-movie formalization, beginning with `restrictFilm`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Path A62U12.Bridge A62U12.Family A62U12.Window A62U12.Accuracy A62U12.Mark
  MeasureTheory Set
open scoped ENNReal NNReal
/-- Restrict a whole Boolean film to the time window `[0,W]`. -/
def restrictFilm (W : ℝ) (f : Film) (t : Icc 0 W) := f t
theorem restrict_meas (W : ℝ) : Measurable (restrictFilm W) := Measurable.of_eval
    (fun t => measurable_pi_apply (t:ℝ))
/-- Origin environments whose first `n+1` intervals already extend beyond the observation
window. -/
def finished (n : ℕ) (W : ℝ) : Set OriginSpace := {p | W+p.2<edge p.1 (n+1:ℕ)}
/-- Pull a finite-window event back to the underlying interval lengths and origin offset. -/
def physicalEvent (b : Bool) (W : ℝ) (E : Set
    (Icc 0 W → Bool)) := (restrictFilm W ∘ paintAt true b) ⁻¹' E
theorem finished_meas (n W) : MeasurableSet (finished n W) := measurableSet_lt
    (measurable_const.add measurable_snd) ((edge_meas (n+1:ℕ)).comp measurable_fst)
theorem finished_mono (W : ℝ) : Monotone (fun n => finished n W) := by
  apply monotone_nat_of_le_succ
  intro n p hp
  change W+p.2<edge p.1 (n+1:ℕ) at hp
  change W+p.2<edge p.1 (((n+1:ℕ):ℤ)+1)
  rw [edge_next];exact hp.trans_le (le_add_of_nonneg_right (p.1 _).val_nonneg)
theorem reward_completed (k c hc b n) (W : ℝ) (E : Set (Icc 0 W → Bool)) (mE : MeasurableSet E) :
    (∫⁻ p,reward b n W E (first n p.1,(p.1 0:ℝ)-p.2) ∂ordinary k c hc b)=
      ordinary k c hc b (finished n W ∩ physicalEvent b W E) := by
  have setmeas : MeasurableSet (finished n W ∩ physicalEvent b W E) := (finished_meas n
    W).inter (((restrict_meas W).comp (paint_meas true b)) mE)
  rw [←lintegral_indicator_one₀ setmeas.nullMeasurableSet]
  apply lintegral_congr_ae
  have ins : ∀ᵐ p ∂ordinary k c hc b,p∈inside := ae_restrict_mem inside_meas
  filter_upwards [ins,physical_good k c hc b] with p hi h
  have hn := hi.1.le
  by_cases later : p∈finished n W
  · have hl : W+p.2<edge p.1 (n+1:ℕ) := later
    have e : clip W (story b n (first n p.1)
      ((p.1 0:ℝ)-p.2))=restrictFilm W (paintAt true b p) := by
      ext t;exact story_paints b n h p.2 hn t t.property.1 (by linarith [t.property.2])
    have late : ¬ edge p.1 (n+1:ℕ)-p.2≤W := by linarith
    simp only [reward,story_clock,ite_eq_right late]
    by_cases ev : restrictFilm W (paintAt true b p)∈E <;>
      simp [Set.indicator,physicalEvent,later,e,ev]
  · have le : edge p.1 (n+1:ℕ)-p.2≤W := by have ne : ¬W+p.2<edge p.1 (n+1:ℕ) := later;linarith
    simp only [reward,story_clock,ite_eq_left le];simp [later]
theorem phase_exhaustion (k c hc b) (W : ℝ) (E : Set (Icc 0 W → Bool)) :
    (⨆ n,ordinary k c hc b (finished n W ∩ physicalEvent b W E))=ordinary k c hc b (physicalEvent b
      W E) := by
  let A := fun n => finished n W ∩ physicalEvent b W E
  have mono : Monotone A := fun _ _ h => inter_subset_inter_left _ ((finished_mono W) h)
  rw [←mono.measure_iUnion]
  apply measure_congr
  filter_upwards [physical_good k c hc b] with p hp
  simp only [A,Set.mem_iUnion,Set.mem_inter_iff]
  constructor
  · rintro ⟨_,_,hh⟩;exact hh
  · intro hh;obtain ⟨n,hn⟩ := hp.2.1 (W+p.2)
    exact ⟨n,hn.trans (edge_strict hp (show (n:ℤ)<(n+1:ℕ) by omega)),hh⟩
/-- Discrete register measurable structure for passage from finite blocks to the full window. -/
local instance spaceExhaust (k : ℕ) : MeasurableSpace (Reg k) := ⊤
local instance singlesExhaust (k : ℕ) : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
theorem stopped_ideal_window (k c hc) (W : ℝ) (E : Set (Icc 0 W → Bool)) (mE : MeasurableSet E) :
    ((idealFilm k c hc).map (restrictFilm W)) E=
      movieEvent (clockBase (Reg k)) uniformFraction (clockBase (Reg k)) Prod.fst
        (draw (pRow k) (idealVisit k (s2 k c hc))) (regDraw (nextK k) (idealVisit k
          (s2 k c hc))) W E := by
  have phase (b : Bool) : phaseFilm k c hc b (restrictFilm W ⁻¹' E)=ordinary k c hc b (physicalEvent
    b W E) :=
    Measure.map_apply (paint_meas true b) ((restrict_meas W) mE)
  let A (b n) := ordinary k c hc b (finished n W ∩ physicalEvent b W E)
  have mono (b : Bool) : Monotone (fun n => (2:ℝ≥0∞)⁻¹*A b n) := by
    intro i j h;
    exact mul_le_mul_right (measure_mono (inter_subset_inter_left _ ((finished_mono W) h))) _
  rw [Measure.map_apply (restrict_meas W) mE,idealFilm,_root_.add_apply]
  simp only [_root_.smul_apply,smul_eq_mul,phase,←phase_exhaustion k c hc _ W E,ENNReal.mul_iSup]
  change (⨆ n,(2:ℝ≥0∞)⁻¹*A false n)+(⨆ n,(2:ℝ≥0∞)⁻¹*A true n)=⨆ n,mixture k c hc (trunc k c hc W E
    n)
  rw [ENNReal.iSup_add_iSup_of_monotone (mono false) (mono true)]
  apply iSup_congr;intro n
  rw [capped_movie _ _ _ W E mE n]
  simp only [reward_completed _ _ _ _ _ W E mE,Fintype.sum_bool,A,add_comm]
end A62U12.Ideal
