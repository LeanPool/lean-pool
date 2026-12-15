/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187TimeSimplex
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Tactic

/-!
# First-time slicing and elapsed time on the ordered simplex

The tail must be strictly later than its first time. Translating by that
first time takes its coordinate measures to positive elapsed times.
The null singleton at elapsed time zero permits closed-interval notation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace C187.PassB

private theorem measurable_timeCons (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) =>
      (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ)) := by
  apply measurable_pi_iff.2
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

/-- Slice a strict time simplex at its first coordinate. Remaining times
belong to the open-left interval `(s,T]` and remain strictly ordered. -/
theorem lintegral_strictTimeSimplex_slice {n : ℕ} (T : ℝ)
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ t in strictTimeSimplex (n + 1), F t
      ∂Measure.pi (fun _ : Fin (n + 1) => volume.restrict (Icc 0 T))) =
      ∫⁻ s in Icc 0 T,
        (∫⁻ z in strictTimeSimplex n, F (Fin.cons s z)
          ∂Measure.pi (fun _ : Fin n => volume.restrict (Ioc s T))) := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ => μ
  let U : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ => μ
  let G (p : ℝ × (Fin n → ℝ)) :=
    (strictTimeSimplex (n + 1)).indicator F (Fin.cons p.1 p.2)
  have hG : Measurable G :=
    (hF.indicator (measurableSet_strictTimeSimplex (n + 1))).comp (measurable_timeCons n)
  have hsplit : HasLaw (fun t : Fin (n + 1) → ℝ => (t 0, Fin.tail t)) (μ.prod ν) U :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).hasLaw
  calc
    _ = ∫⁻ t, (strictTimeSimplex (n + 1)).indicator F t ∂U :=
      (lintegral_indicator (measurableSet_strictTimeSimplex (n + 1)) F).symm
    _ = ∫⁻ t, G (t 0, Fin.tail t) ∂U := by
      apply lintegral_congr
      intro t
      simp only [G, Fin.cons_self_tail]
    _ = ∫⁻ p, G p ∂μ.prod ν := hsplit.lintegral_comp hG.aemeasurable
    _ = ∫⁻ s, ∫⁻ z, G (s, z) ∂ν ∂μ := lintegral_prod G hG.aemeasurable
    _ = _ := by
      refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      let E : Set (Fin n → ℝ) := univ.pi fun _ => Ioi s
      have hE : MeasurableSet E := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
      have hS := measurableSet_strictTimeSimplex n
      have hsInt : Ioi s ∩ Icc 0 T = Ioc s T := by
        ext r
        constructor
        · exact fun h => ⟨h.1, h.2.2⟩
        · exact fun h => ⟨h.1, hs.1.trans h.1.le, h.2⟩
      have hν : ν.restrict E = Measure.pi (fun _ : Fin n => volume.restrict (Ioc s T)) := by
        unfold ν E μ
        rw [Measure.restrict_pi_pi]
        simp only [Measure.restrict_restrict measurableSet_Ioi, hsInt]
      have hmem (z : Fin n → ℝ) : Fin.cons s z ∈ strictTimeSimplex (n + 1) ↔
          z ∈ E ∩ strictTimeSimplex n := by
        change StrictMono (Fin.cons s z) ↔ z ∈ E ∩ strictTimeSimplex n
        rw [Fin.strictMono_cons]
        simp [E, strictTimeSimplex, Set.mem_pi]
      have hvalue (z : Fin n → ℝ) : G (s, z) =
          (E ∩ strictTimeSimplex n).indicator (fun v => F (Fin.cons s v)) z := by
        by_cases hz : z ∈ E ∩ strictTimeSimplex n
        · have hp := (hmem z).2 hz
          simp only [G, indicator_of_mem hp, indicator_of_mem hz]
        · have hp : Fin.cons s z ∉ strictTimeSimplex (n + 1) :=
            fun h => hz ((hmem z).1 h)
          simp only [G, indicator_of_notMem hp, indicator_of_notMem hz]
      calc
        _ = ∫⁻ z, (E ∩ strictTimeSimplex n).indicator (fun v => F (Fin.cons s v)) z ∂ν :=
          lintegral_congr hvalue
        _ = ∫⁻ z in E ∩ strictTimeSimplex n, F (Fin.cons s z) ∂ν :=
          lintegral_indicator (hE.inter hS) _
        _ = ∫⁻ z in strictTimeSimplex n, F (Fin.cons s z) ∂ν.restrict E := by
          rw [Measure.restrict_restrict hS, Set.inter_comm]
        _ = _ := by rw [hν]

private theorem map_add_timeRestriction (s T : ℝ) :
    ((volume : Measure ℝ).restrict (Ioc 0 (T - s))).map (fun u => s + u) =
      volume.restrict (Ioc s T) := by
  have hpre : (fun u : ℝ => s + u) ⁻¹' Ioc s T = Ioc 0 (T - s) := by
    ext u
    simp only [mem_preimage, mem_Ioc]
    constructor <;> intro hu <;> constructor <;> linarith [hu.1, hu.2]
  have hm : Measurable (fun u : ℝ => s + u) := measurable_id.const_add s
  rw [← hpre, ← Measure.restrict_map hm measurableSet_Ioc, map_add_left_eq_self volume s]

/-- Translation identifies strict ordering on absolute times in `(s,T]`
with strict ordering on elapsed times in `[0,T-s]`. The latter includes
zero only under a Lebesgue-null change of every coordinate measure. -/
theorem lintegral_strictTimeSimplex_shift {n : ℕ} (s T : ℝ)
    (G : (Fin n → ℝ) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ z in strictTimeSimplex n, G z
      ∂Measure.pi (fun _ : Fin n => volume.restrict (Ioc s T))) =
      ∫⁻ u in strictTimeSimplex n, G (fun j => s + u j)
        ∂Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 (T - s))) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (T - s))
  let ν : Measure ℝ := volume.restrict (Ioc s T)
  let e (u : Fin n → ℝ) (j : Fin n) := s + u j
  let A := strictTimeSimplex n
  have hm : Measurable e := by
    apply measurable_pi_iff.2
    intro j
    change Measurable (fun u : Fin n → ℝ => s + u j)
    exact (measurable_pi_apply (X := fun _ : Fin n => ℝ) j).const_add s
  have hscalar : μ.map (fun u : ℝ => s + u) = ν := map_add_timeRestriction s T
  let _ : IsFiniteMeasure (μ.map (fun u : ℝ => s + u)) := by
    rw [hscalar]
    exact Real.isFiniteMeasure_restrict_Ioc s T
  have hmap : (Measure.pi fun _ : Fin n => μ).map e = Measure.pi (fun _ : Fin n => ν) := by
    rw [Measure.pi_map_pi (f := fun _ => fun u : ℝ => s + u)
      (fun _ => (show Measurable (fun u : ℝ => s + u) from measurable_id.const_add s).aemeasurable)]
    simp only [hscalar]
  have hpre : e ⁻¹' A = A := by
    ext u
    simp [A, strictTimeSimplex, StrictMono, e]
  have hp : MeasurePreserving e ((Measure.pi fun _ : Fin n => μ).restrict A)
      ((Measure.pi fun _ : Fin n => ν).restrict A) := by
    refine ⟨hm, ?_⟩
    calc
      _ = ((Measure.pi fun _ : Fin n => μ).restrict (e ⁻¹' A)).map e := by rw [hpre]
      _ = ((Measure.pi fun _ : Fin n => μ).map e).restrict A :=
        (Measure.restrict_map hm (measurableSet_strictTimeSimplex n)).symm
      _ = _ := by rw [hmap]
  have hμ : μ = volume.restrict (Icc 0 (T - s)) := restrict_Ioc_eq_restrict_Icc
  have h := (hp.hasLaw.lintegral_comp hG.aemeasurable).symm
  change (∫⁻ z in A, G z ∂Measure.pi (fun _ : Fin n => ν)) =
    ∫⁻ u in A, G (e u) ∂Measure.pi (fun _ : Fin n => μ) at h
  rw [hμ] at h
  exact h

/-- First-time slicing, written in closed elapsed time for the native
occupation recursion. -/
theorem lintegral_strictTimeSimplex_slice_shift {n : ℕ} (T : ℝ)
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ t in strictTimeSimplex (n + 1), F t
      ∂Measure.pi (fun _ : Fin (n + 1) => volume.restrict (Icc 0 T))) =
      ∫⁻ s in Icc 0 T,
        (∫⁻ u in strictTimeSimplex n, F (Fin.cons s (fun j => s + u j))
          ∂Measure.pi (fun _ : Fin n => volume.restrict (Icc 0 (T - s)))) := by
  rw [lintegral_strictTimeSimplex_slice T F hF]
  apply lintegral_congr
  intro s
  have hm : Measurable (fun z : Fin n → ℝ => F (Fin.cons s z)) :=
    hF.comp ((measurable_timeCons n).comp (measurable_prodMk_left (x := s)))
  exact lintegral_strictTimeSimplex_shift s T _ hm

end C187.PassB
