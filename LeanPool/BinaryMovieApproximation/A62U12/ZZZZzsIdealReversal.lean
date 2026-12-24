/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzrPhysicalClock

/-! Endpoint conventions are invisible at each fixed physical time after
ordinary-origin sampling. Equality of whole measures follows by finite
projective uniqueness, not an invalid uncountable intersection. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory Set
open scoped ENNReal NNReal
theorem misses_edge (k c hc b) (t : ℝ) (n : ℤ) :
    ∀ᵐ p ∂ordinary k c hc b, p.2+t≠edge p.1 n := by
  apply ae_restrict_of_ae
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · apply ae_of_all;intro v
    have h : ∀ᵐ a : ℝ ∂volume,a≠edge v n-t := by rw [ae_iff];simp
    exact h.mono (fun a ha e => ha (by linarith only [e]))
  · exact (measurableSet_eq_fun (measurable_snd.add_const t)
    ((edge_meas n).comp measurable_fst)).compl
theorem endpoint_version (k c hc b) (t : ℝ) :
    ∀ᵐ p ∂ordinary k c hc b,paintAt true b p t=paintAt false b p t := by
  have all : ∀ᵐ p ∂ordinary k c hc b,∀ n : ℤ,p.2+t≠edge p.1 n := ae_all_iff.mpr (misses_edge k c hc
    b t)
  filter_upwards [all] with p hp
  simp only [paintAt,decide_eq_decide,ite_true,Bool.false_eq_true,ite_false];constructor
  · rintro ⟨n,on,lo,hi⟩;exact ⟨n,on,lt_of_le_of_ne lo (hp n).symm,hi⟩
  · rintro ⟨n,on,lo,hi⟩;exact ⟨n,on,lo.le,hi⟩
/-- A Boolean-valued movie on the entire real time line. -/
abbrev Film := ℝ→Bool
/-- Read a whole movie with the sign of its time coordinate reversed. -/
def backwards (f : Film) : Film := fun t => f (-t)
theorem backwards_meas : Measurable backwards := Measurable.of_eval (fun t => measurable_pi_apply
    (-t))
/-- Movie law obtained by painting intervals from an ordinary origin in phase `b`. -/
def phaseFilm (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (b : Bool) :
    Measure Film := (ordinary k c hc b).map (paintAt true b)
theorem phase_open (k c hc b) : phaseFilm k c hc b=(ordinary k c hc b).map (paintAt false b) := by
  let μ := ordinary k c hc b
  let ν := μ.map (paintAt false b)
  let fam (I : Finset ℝ) := ν.map (I.restrict (π:=fun _ => Bool))
  have lim : IsProjectiveLimit (α:=fun _ : ℝ => Bool) ν fam := fun _ => rfl
  apply IsProjectiveLimit.unique _ lim
  intro I
  change (μ.map (paintAt true b)).map I.restrict=(μ.map (paintAt false b)).map I.restrict
  rw [Measure.map_map (Finset.measurable_restrict I) (paint_meas ..),Measure.map_map
    (Finset.measurable_restrict I) (paint_meas ..)]
  apply Measure.map_congr
  have h : ∀ᵐ p ∂μ,∀ i:I,paintAt true b p i=paintAt false b p i := ae_all_iff.mpr (fun i =>
    endpoint_version k c hc b i)
  exact h.mono (fun p hp => funext hp)
theorem phase_reversal (k c hc b) : (phaseFilm k c hc b).map backwards=phaseFilm k c hc b := by
  rw [phase_open,Measure.map_map backwards_meas (paint_meas ..)]
  have eq : backwards ∘ paintAt false b=paintAt false b ∘ mirror := by
    funext p t;exact (paint_turn b p t).symm
  rw [eq,←Measure.map_map (paint_meas ..)
    (mirror_origin k c hc b).measurable,(mirror_origin k c hc b).map_eq]
/-- Equal mixture of the two ordinary-origin phase movie laws. -/
def idealFilm (k c hc) := ((2:ℝ≥0∞)⁻¹) • phaseFilm k c hc false +
    ((2:ℝ≥0∞)⁻¹) • phaseFilm k c hc true
instance (k c hc b) : IsProbabilityMeasure (phaseFilm k c hc
    b) := (Measure.isProbabilityMeasure_map_iff (paint_meas ..).aemeasurable).mpr inferInstance
instance (k c hc) : IsProbabilityMeasure (idealFilm k c hc) where
  measure_univ := by simp [idealFilm,ENNReal.inv_two_add_inv_two]
theorem physical_reversal (k c hc) : (idealFilm k c hc).map backwards = idealFilm k c hc := by
  rw [idealFilm, Measure.map_add _ _ backwards_meas, Measure.map_smul, Measure.map_smul,
      phase_reversal, phase_reversal] <;>
    exact backwards_meas.aemeasurable
end A62U12.Ideal
