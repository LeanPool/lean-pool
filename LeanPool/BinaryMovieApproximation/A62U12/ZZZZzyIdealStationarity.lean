/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzxRoofBalance

/-! Stationarity for all real physical translations: crossing-phase boundary
terms cancel after mixing the two origins, each with mean visit length one. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory Set
open scoped ENNReal NNReal
/-- Average the event’s offset-strip mass over the crossing-origin length law. -/
def band (k c hc b) (d : ℝ) (E : Set Film) := ∫⁻ v,strip b E v 0 d ∂atCross k c hc b
theorem band_finite (k c hc b d) (E : Set Film) : band k c hc b d E≠⊤ := by
  have le : band k c hc b d E≤volume (Ioc (0:ℝ) d) := by
    calc
      _ ≤ ∫⁻ _ : Lengths,volume (Ioc (0:ℝ) d) ∂atCross k c hc b := by
        apply lintegral_mono;
        intro v;
        simpa [strip] using (measure_mono (μ:=volume) (inter_subset_left :
          Ioc (0:ℝ) (0+d) ∩ {u | paintAt true b (v,u)∈E} ⊆ Ioc 0 (0+d)))
      _ = _ := by simp
  exact ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) le
theorem phase_balance (k c hc b) {E : Set Film} (mE : MeasurableSet E) (d : ℝ) (hd : 0 ≤ d) :
    phaseFilm k c hc b (slide d ⁻¹' E)+band k c hc b d E=
      phaseFilm k c hc b E+band k c hc (!b) d E := by
  let μ := atCross k c hc b
  let l (v : Lengths) : ℝ := v 0
  have ml : Measurable l := measurable_coe_nnreal_real.comp (measurable_pi_apply _)
  have e (v : Lengths) : strip b (slide d ⁻¹' E) v 0 (l v)=strip b E v d (l
    v) := by simpa using strip_shift b mE v 0 (l v) d
  rw [ordinary_strip _ _ _ _ ((slide_meas _) mE),ordinary_strip _ _ _ _ mE]
  change (∫⁻ v,strip b (slide d ⁻¹' E) v 0 (l v) ∂μ)+(∫⁻ v,strip b E v 0 d ∂μ)=
    (∫⁻ v,strip b E v 0 (l v) ∂μ)+∫⁻ v,strip (!b) E v 0 d ∂atCross k c hc (!b)
  rw [←(crossing_next k c hc b).lintegral_comp (strip_meas (!b) mE (fun _ => 0)
    (fun _ => d) measurable_const measurable_const)]
  simp_rw [e,←strip_next b mE]
  rw [←lintegral_add_left (strip_meas b mE _ l measurable_const ml),
    ←lintegral_add_left (strip_meas b mE _ l measurable_const ml)]
  exact lintegral_congr (fun v => strip_chain b E v d (l v) hd (v 0).val_nonneg)
theorem slide_positive (k c hc) (d : ℝ) (hd : 0 ≤ d) : (idealFilm k c hc).map
    (slide d)=idealFilm k c hc := by
  ext E mE;rw [Measure.map_apply (slide_meas _) mE]
  let R b := band k c hc b d E
  have A := phase_balance k c hc false mE d hd
  have B := phase_balance k c hc true mE d hd
  have e : ((phaseFilm k c hc false (slide d ⁻¹' E)+phaseFilm k c hc true
    (slide d ⁻¹' E))+(R false+R true))=
      ((phaseFilm k c hc false E+phaseFilm k c hc true E)+(R false+R true)) := by
    calc
      _ = (phaseFilm k c hc false (slide d ⁻¹' E)+R false)+(phaseFilm k c hc true
        (slide d ⁻¹' E)+R true) := by ac_rfl
      _ = (phaseFilm k c hc false E+R true)+(phaseFilm k c hc true E+R false) := congrArg₂ (·+·) A B
      _ = _ := by ac_rfl
  have fin := ENNReal.add_ne_top.mpr ⟨band_finite k c hc false d E,band_finite k c hc true d E⟩
  have eq := (ENNReal.add_left_inj fin).mp e
  simp only [idealFilm,_root_.add_apply,_root_.smul_apply,smul_eq_mul,←mul_add,eq]
theorem ideal_stationary (k c hc) (d : ℝ) : (idealFilm k c hc).map (slide d)=idealFilm k c hc := by
  rcases le_total 0 d with h|h
  · exact slide_positive k c hc d h
  · have e := congrArg (Measure.map (slide d)) (slide_positive k c hc (-d) (neg_nonneg.mpr h))
    rw [Measure.map_map (slide_meas _) (slide_meas _)] at e
    have eq : slide d ∘ slide (-d)=id := by funext v t;change v ((t+d)+(-d))=v t;congr 1;ring
    rw [eq,Measure.map_id] at e;exact e.symm
end A62U12.Ideal
