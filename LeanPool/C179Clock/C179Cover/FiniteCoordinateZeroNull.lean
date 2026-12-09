/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset

/-! Appendix E: Finite Coordinate Zero Null. -/

@[expose] public section
namespace C179Cover

open Filter MeasureTheory Set
open scoped Topology

private theorem one_real_zero_countable (F : ℝ → ℝ)
    (ha : AnalyticOnNhd ℝ F univ) (hw : ∃ x, F x ≠ 0) :
    ({x : ℝ | F x = 0} : Set ℝ).Countable := by
  obtain ⟨w, hw⟩ := hw
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with he | hn
  · exact (hw (he (mem_univ w))).elim
  · have hco : ({x : ℝ | F x = 0} : Set ℝ)ᶜ ∈ Filter.codiscreteWithin univ := hn
    have h := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin hco)
    simpa only [inter_univ] using h

theorem finite_coordinate_zero_null {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (hF : Measurable F)
    (ha : ∀ (x : Fin n → ℝ) (i : Fin n),
      AnalyticOnNhd ℝ (fun r : ℝ => F (Function.update x i r)) univ)
    (hw : ∃ x, F x ≠ 0) :
    (volume : Measure (Fin n → ℝ)) {x | F x = 0} = 0 := by
  induction n with
  | zero =>
    obtain ⟨w, hw⟩ := hw
    have hz : ({x : Fin 0 → ℝ | F x = 0} : Set (Fin 0 → ℝ)) = ∅ := by
      ext x
      have hx : x = w := Subsingleton.elim _ _
      simp [hx, hw]
    rw [hz, measure_empty]
  | succ n ih =>
    obtain ⟨w, hw⟩ := hw
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have he (p : ℝ × (Fin n → ℝ)) : e.symm p = Fin.cons p.1 p.2 := by
      change @Fin.insertNth n (fun _ : Fin (n + 1) => ℝ) 0 p.1 p.2 = _
      rw [Fin.insertNth_zero']
    have hem : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hp : MeasurePreserving e.symm volume volume := MeasurePreserving.symm e hem
    let G : (Fin n → ℝ) → ℝ := fun a => F (Fin.cons (w 0) a)
    have hGm : Measurable G := by
      have hPair : Measurable (fun a : Fin n → ℝ => (w 0, a)) :=
        measurable_const.prodMk measurable_id
      simpa only [Function.comp_def, he, G] using hF.comp (e.symm.measurable.comp hPair)
    have hGa (x : Fin n → ℝ) (i : Fin n) :
        AnalyticOnNhd ℝ (fun r : ℝ => G (Function.update x i r)) univ := by
      simpa only [G, Fin.cons_update] using ha (Fin.cons (w 0) x) i.succ
    have hG0 := ih G hGm hGa
      ⟨Fin.tail w, by simpa only [G, Fin.cons_self_tail] using hw⟩
    let S : Set (ℝ × (Fin n → ℝ)) := e.symm ⁻¹' {x | F x = 0}
    have hZ : MeasurableSet {x | F x = 0} := measurableSet_eq_fun hF measurable_const
    have hS : MeasurableSet S := e.symm.measurable hZ
    have hFib : ∀ᵐ a ∂(volume : Measure (Fin n → ℝ)),
        (volume : Measure ℝ) ((fun y : ℝ => (y, a)) ⁻¹' S) = 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hG0] with a hna
      have hSaw : AnalyticOnNhd ℝ (fun y : ℝ => F (Fin.cons y a)) univ := by
        simpa only [Fin.update_cons_zero] using ha (Fin.cons (w 0) a) 0
      have hNe : F (Fin.cons (w 0) a) ≠ 0 := hna
      have hC := one_real_zero_countable _ hSaw ⟨w 0, hNe⟩
      have hEq : (fun y : ℝ => (y, a)) ⁻¹' S = {y | F (Fin.cons y a) = 0} := by
        ext y
        change F (e.symm (y, a)) = 0 ↔ F (Fin.cons y a) = 0
        rw [he]
      rw [hEq]
      exact hC.measure_zero volume
    rw [← hp.map_eq, Measure.map_apply hp.measurable hZ,
      Measure.volume_eq_prod ℝ (Fin n → ℝ)]
    change (volume.prod volume) S = 0
    rw [Measure.prod_apply_symm hS, lintegral_congr_ae hFib]
    simp

end C179Cover
