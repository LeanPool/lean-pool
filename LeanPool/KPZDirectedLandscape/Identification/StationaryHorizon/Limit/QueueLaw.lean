/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Limit.QueueIter
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Invariance of DZ's tuple under `n` independent queues (memo SH7, law half)

Iterating `horizonLaw_pastQueue` (SH5) over `n` independent Brownian rows with a common drift `d`
below all slopes preserves the law of DZ's tuple, and all the queues are almost surely stable. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

variable {k : ℕ} {a : Fin k → ℝ} {d : ℝ}

theorem isProbabilityMeasure_horizonLaw {k : ℕ} (a : Fin k → ℝ) :
    IsProbabilityMeasure (horizonLaw 2 a) := by
  unfold horizonLaw; infer_instance

theorem queueIter_succ (n : ℕ) (W : Fin (n + 1) → C(ℝ, ℝ)) (f : C(ℝ, ℝ)) :
    queueIter (n + 1) W f =
      pastQueue (W (Fin.last n)) (queueIter n (fun j => W j.castSucc) f) := rfl

/-- Each coordinate of DZ's tuple is Brownian (SH6(a)). -/
theorem measurePreserving_horizonLaw_eval (ha : StrictMono a) (i : Fin k) :
    MeasurePreserving (fun R : Fin k → C(ℝ, ℝ) => R i) (horizonLaw 2 a) (bmLaw 2 (a i)) := by
  refine ⟨measurable_pi_apply i, ?_⟩
  rw [horizonLaw, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
    (aemeasurable_dzHorizon two_pos ha)]
  exact dzHorizon_marginal a ha i

theorem measurable_pastQueue : Measurable fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => pastQueue p.1 p.2 :=
  measurable_reflectCenter.comp (measurable_queueD.comp
    ((measurable_reflectPath.comp measurable_snd).prodMk
      (measurable_reflectPath.comp measurable_fst)))

theorem measurable_queueIter (n : ℕ) :
    Measurable fun p : (Fin n → C(ℝ, ℝ)) × C(ℝ, ℝ) => queueIter n p.1 p.2 := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have h1 : Measurable fun p : (Fin (n + 1) → C(ℝ, ℝ)) × C(ℝ, ℝ) =>
        ((fun j : Fin n => p.1 j.castSucc), p.2) :=
      (measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp measurable_fst).prodMk
        measurable_snd
    have h2 : Measurable fun p : (Fin (n + 1) → C(ℝ, ℝ)) × C(ℝ, ℝ) => p.1 (Fin.last n) :=
      (measurable_pi_apply (Fin.last n)).comp measurable_fst
    have h3 := measurable_pastQueue.comp (h2.prodMk (ih.comp h1))
    simpa only [Function.comp_def, queueIter_succ] using h3

theorem measurable_queueIter_tuple (n : ℕ) :
    Measurable fun (q : (Fin n → C(ℝ, ℝ)) × (Fin k → C(ℝ, ℝ))) (i : Fin k) =>
      queueIter n q.1 (q.2 i) :=
  measurable_pi_iff.2 fun i => (measurable_queueIter n).comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

private theorem measurable_pastQueue_tuple :
    Measurable fun (p : C(ℝ, ℝ) × (Fin k → C(ℝ, ℝ))) (i : Fin k) => pastQueue p.1 (p.2 i) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h : Measurable fun p : C(ℝ, ℝ) × (Fin k → C(ℝ, ℝ)) => (p.1, p.2 i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have h' := measurable_pastQueue.comp h
  simpa only [Function.comp_def] using h'

/-- Splitting the rows into the last one and the others. -/
private theorem mp_splitLast (n : ℕ) (H : Measure (Fin k → C(ℝ, ℝ))) [SFinite H] :
    MeasurePreserving (fun q : (Fin (n + 1) → C(ℝ, ℝ)) × (Fin k → C(ℝ, ℝ)) =>
        (q.1 (Fin.last n), ((fun j : Fin n => q.1 j.castSucc), q.2)))
      ((Measure.pi fun _ : Fin (n + 1) => bmLaw 2 d).prod H)
      ((bmLaw 2 d).prod ((Measure.pi fun _ : Fin n => bmLaw 2 d).prod H)) := by
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => bmLaw 2 d)
    (Fin.last n)).prod (MeasurePreserving.id H)
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := C(ℝ, ℝ))
      (β := Fin n → C(ℝ, ℝ)) (γ := Fin k → C(ℝ, ℝ)))
      (((bmLaw 2 d).prod (Measure.pi fun _ : Fin n => bmLaw 2 d)).prod H)
      ((bmLaw 2 d).prod ((Measure.pi fun _ : Fin n => bmLaw 2 d).prod H)) :=
    ⟨MeasurableEquiv.measurable _, Measure.prodAssoc_prod⟩
  have h3 := h2.comp h1
  convert h3 using 1
  funext q
  simp [MeasurableEquiv.prodAssoc, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  rfl

/-- **Node SH7, law half**: `n` independent queues preserve the law of DZ's tuple. -/
theorem queueIter_measurePreserving (ha : StrictMono a) (hd : ∀ i, d < a i) (n : ℕ) :
    MeasurePreserving (fun (q : (Fin n → C(ℝ, ℝ)) × (Fin k → C(ℝ, ℝ))) (i : Fin k) =>
        queueIter n q.1 (q.2 i))
      ((Measure.pi fun _ : Fin n => bmLaw 2 d).prod (horizonLaw 2 a)) (horizonLaw 2 a) := by
  have := isProbabilityMeasure_horizonLaw a
  induction n with
  | zero => exact measurePreserving_snd
  | succ n ih =>
    have hq : MeasurePreserving (fun (p : C(ℝ, ℝ) × (Fin k → C(ℝ, ℝ))) i =>
        pastQueue p.1 (p.2 i)) ((bmLaw 2 d).prod (horizonLaw 2 a)) (horizonLaw 2 a) :=
      ⟨measurable_pastQueue_tuple, horizonLaw_pastQueue two_pos ha hd⟩
    have h1 := (MeasurePreserving.id (bmLaw 2 d)).prod ih
    have h2 := hq.comp h1
    have h3 := h2.comp (mp_splitLast n (horizonLaw 2 a))
    simpa only [Function.comp_def, Prod.map, id, queueIter_succ] using h3

/-- Almost surely, all the queues are stable. -/
theorem ae_queueOK (ha : StrictMono a) (hd : ∀ i, d < a i) (n : ℕ) :
    ∀ᵐ q ∂((Measure.pi fun _ : Fin n => bmLaw 2 d).prod (horizonLaw 2 a)),
      ∀ i, QueueOK n q.1 (q.2 i) := by
  have := isProbabilityMeasure_horizonLaw a
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ _ => trivial
  | succ n ih =>
    have hρ (m : ℝ) : MeasurePreserving reflectPath (bmLaw 2 m) (bmLaw 2 m) :=
      ⟨measurable_reflectPath, map_reflectPath_bmLaw two_pos m⟩
    have hsplit := mp_splitLast (k := k) (d := d) n (horizonLaw 2 a)
    have h1 : ∀ᵐ q ∂((Measure.pi fun _ : Fin (n + 1) => bmLaw 2 d).prod (horizonLaw 2 a)),
        ∀ i, QueueOK n (fun j => q.1 j.castSucc) (q.2 i) :=
      (measurePreserving_snd.comp hsplit).quasiMeasurePreserving.ae ih
    have h2 : ∀ᵐ p ∂((bmLaw 2 d).prod (horizonLaw 2 a)), ∀ i,
        FutureDecay (reflectPath p.1 - reflectPath (p.2 i)) := by
      have e1 : ∀ᵐ p ∂((bmLaw 2 d).prod (horizonLaw 2 a)), HasSlope (reflectPath p.1) d :=
        ((hρ d).comp measurePreserving_fst).quasiMeasurePreserving.ae (ae_bmLaw_hasSlope two_pos)
      have e2 : ∀ᵐ p ∂((bmLaw 2 d).prod (horizonLaw 2 a)), ∀ i,
          HasSlope (reflectPath (p.2 i)) (a i) :=
        ae_all_iff.2 fun i => ((hρ (a i)).comp ((measurePreserving_horizonLaw_eval ha i).comp
          measurePreserving_snd)).quasiMeasurePreserving.ae (ae_bmLaw_hasSlope two_pos)
      filter_upwards [e1, e2] with p hp1 hp2 i
      exact (hp2 i).futureDecay_sub hp1 (hd i)
    have h3 := (((MeasurePreserving.id (bmLaw 2 d)).prod
      (queueIter_measurePreserving ha hd n)).comp hsplit).quasiMeasurePreserving.ae h2
    filter_upwards [h1, h3] with q hq1 hq2 i
    exact ⟨hq1 i, hq2 i⟩

end KPZIdentification.StationaryHorizon
