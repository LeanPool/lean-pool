/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntPinSwitch.Costs
public import LeanPool.FPPFluctuations.Lattice.IntNomeetFrame
public import LeanPool.FPPFluctuations.Lattice.IntPinLogic.Clipping
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LeanPool.FPPFluctuations.Lattice.IntPinGain.Clipping
import LeanPool.FPPFluctuations.Lattice.PowGain.Costs
import LeanPool.FPPFluctuations.Lattice.PowSave.Measurable
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! The unit-lag witness survives both exceptions and gives the clipped gain for
the two physical singleton pins at a fixed duration. -/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FPPLattice

private theorem pin_gain_inter_mass (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {A D : Set (Config 1)} (hD : MeasurableSet D)
    (hAprob : ENNReal.ofReal (0.95 : ℝ) ≤ P A)
    (hDprob : ENNReal.ofReal (0.95 : ℝ) ≤ P D) :
    (0.9 : ℝ) ≤ P.real (A ∩ D) := by
  have ha := ENNReal.toReal_mono (measure_ne_top P A) hAprob
  have hd := ENNReal.toReal_mono (measure_ne_top P D) hDprob
  rw [ENNReal.toReal_ofReal (by norm_num)] at ha hd
  have hu : P.real (A ∪ D) ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (subset_univ (A ∪ D)) : P.real (A ∪ D) ≤ P.real univ)
  change (0.95 : ℝ) ≤ P.real A at ha
  change (0.95 : ℝ) ≤ P.real D at hd
  linarith only [ha, hd, hu, measureReal_union_add_inter (μ := P) (s := A) hD
    (measure_ne_top P A) (measure_ne_top P D)]

private theorem pin_gain_finite_pin {H : ℝ} {x : EReal}
    (hx : x ∈ Icc ((-H / 4 : ℝ) : EReal) ((H / 4 : ℝ) : EReal)) :
    (x.toReal : EReal) = x ∧ -H / 4 ≤ x.toReal ∧ x.toReal ≤ H / 4 := by
  have hb : x ≠ ⊥ := ne_of_gt ((EReal.coe_ne_bot _).bot_lt.trans_le hx.1)
  have ht : x ≠ ⊤ := ne_of_lt (hx.2.trans_lt (EReal.coe_ne_top _).lt_top)
  have he := EReal.coe_toReal ht hb
  refine ⟨he, EReal.coe_le_coe_iff.mp ?_, EReal.coe_le_coe_iff.mp ?_⟩
  · rw [he]
    exact hx.1
  · rw [he]
    exact hx.2

private theorem pin_gain_measure_real_le {Ω : Type*} [MeasurableSpace Ω]
    {M : Measure Ω} {A : Set Ω} {e : ℝ} (he : 0 ≤ e)
    (h : M A ≤ ENNReal.ofReal e) : M.real A ≤ e := by
  simpa only [Measure.real, ENNReal.toReal_ofReal he] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- Apply the lagwise copy inequalities to the two pinned minima. The old
competition's first offer is interior on the surviving unit-lag witness. -/
theorem int_pin_gain_of_copy (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (N m : ℕ) (t p lam H p₀ δ : ℝ) (i a : ℤ)
    (hH : 8 ≤ H) (hp₀ : 0 ≤ p₀) (hδ : 0 ≤ δ)
    (hi : ENNReal.ofReal (0.95 : ℝ) ≤ P (intPinSmallEvent μ N t p lam H i a))
    (hzero : ENNReal.ofReal (0.95 : ℝ) ≤ P (intPinSmallEvent μ N t p lam H 0 a))
    (L : ℝ × Config 1 → ℝ≥0∞) (hL : Measurable L)
    (hbudget : (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ)
    (B : Set (ℝ × Config 1)) (hB : MeasurableSet B)
    (hBmass : (volume.prod P) B ≤ ENNReal.ofReal (1 / 10))
    (hSwitch :
      let C := intPinCompetition μ N t p lam i a
      let E := intPinSmallEvent μ N t p lam H i a ∩ intPinSmallEvent μ N t p lam H 0 a
      (volume.prod P) {z : ℝ × Config 1 | z ∈ intNomeetLagWitness C E ∧
        ¬ PowSwitch N (4 * m : ℝ) z.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F z.1} ≤ ENNReal.ofReal (1 / 10))
    (hCopy :
      let C := intPinCompetition μ N t p lam i a
      ∀ᵐ lag : ℝ ∂volume,
        ∃ copy : Config 1 → Edge 1 → Option (Edge 1),
          Measurable (fun z : Config 1 × Config 1 => powFill (copy z.1) z.1 z.2) ∧
          (P.prod P).map (fun z => powFill (copy z.1) z.1 z.2) = P ∧
          (∀ᵐ ω ∂P, (∀ ξ : Config 1,
            powShiftedTwoMin N m (powFill (copy ω) ω ξ) C.I₁ C.I₂ C.G₁ C.G₂ C.F lag ≤
              C.U ω lag + (L (lag, ω) : EReal)) ∧
            ((lag, ω) ∉ B → PowSwitch N (4 * m : ℝ) ω C.I₁ C.I₂ C.G₁ C.G₂ C.F lag →
              ENNReal.ofReal p₀ ≤ P {ξ |
                powShiftedTwoMin N m (powFill (copy ω) ω ξ) C.I₁ C.I₂ C.G₁ C.G₂ C.F lag + 2 ≤
                  C.U ω lag + (L (lag, ω) : EReal)}))) :
    (∫ ω, intLagCost H (powPinCost μ N t p lam (i - (m : ℤ)) (a - (m : ℤ)) ω)
        (powPinCost μ N t p lam 0 a ω) ∂P) + (p₀ - δ) ≤
      ∫ ω, intLagCost H (powPinCost μ N t p lam i a ω) (powPinCost μ N t p lam 0 a ω) ∂P := by
  let C := intPinCompetition μ N t p lam i a
  let A := intPinSmallEvent μ N t p lam H i a
  let D := intPinSmallEvent μ N t p lam H 0 a
  let E := A ∩ D
  let W := intNomeetLagWitness C E
  let T : Set (ℝ × Config 1) := {z | PowSwitch N (4 * m : ℝ) z.2 C.I₁ C.I₂ C.G₁ C.G₂ C.F z.1}
  let S := (W ∩ T) \ B
  let M := (volume : Measure ℝ).prod P
  let J := volume.restrict (Ioc (-H) H)
  let u := powPinCost μ N t p lam i a
  let v := powPinCost μ N t p lam 0 a
  let x := powPinCost μ N t p lam (i - (m : ℤ)) (a - (m : ℤ))
  have hf : C.F = fun y : ℤ =>
      -(N * slopeCost μ t) - p * ((y : ℝ) - N * t) + lam * |(y : ℝ) - a| := by
    funext y
    simp only [C, intPinCompetition, powCompetition, mul_comm t (N : ℝ)]
  have hfirst (ω : Config 1) : famMin C.N ω C.I₁ C.G₁ C.F = u ω := by
    rw [hf]
    exact pow_gain_famMin_pinCost μ N t p lam i a ω
  have hsecond (ω : Config 1) : famMin C.N ω C.I₂ C.G₂ C.F = v ω := by
    rw [hf]
    exact pow_gain_famMin_pinCost μ N t p lam 0 a ω
  have hOld (ω : Config 1) (lag : ℝ) :
      C.U ω lag = min (u ω) (v ω + (lag : EReal)) := by
    rw [StripCompetition.U, famMin_add_lag, hfirst, hsecond]
  have hNew (ω : Config 1) (lag : ℝ) :
      powShiftedTwoMin N m ω C.I₁ C.I₂ C.G₁ C.G₂ C.F lag = min (x ω) (v ω + (lag : EReal)) := by
    change min (famMin N ω (({i} : Finset ℤ).image (fun k => k - (m : ℤ))) _ _)
      (famMin C.N ω C.I₂ C.G₂ C.F + (lag : EReal)) = _
    rw [hsecond, hf]
    exact congrArg (fun z : EReal => min z (v ω + (lag : EReal)))
      (pow_gain_shifted_famMin_pinCost μ N m t p lam i a ω)
  have hmPin (k b : ℤ) : Measurable (powPinCost μ N t p lam k b) := by
    have he : powPinCost μ N t p lam k b = fun ω =>
        famMin N ω {k} (fun x => p * x)
          (fun y => -(N * slopeCost μ t) - p * ((y : ℝ) - N * t) + lam * |(y : ℝ) - b|) :=
      funext fun ω => (pow_gain_famMin_pinCost μ N t p lam k b ω).symm
    rw [he]
    exact measurable_int_nomeet_famMin _ _ _ _
  have hmA : MeasurableSet A := int_pin_smallEvent_measurable μ N t p lam H i a
  have hmD : MeasurableSet D := int_pin_smallEvent_measurable μ N t p lam H 0 a
  have hfinite (ω : Config 1) (hω : ω ∈ E) :
      ((u ω).toReal : EReal) = u ω ∧ -H / 4 ≤ (u ω).toReal ∧ (u ω).toReal ≤ H / 4 ∧
      ((v ω).toReal : EReal) = v ω ∧ -H / 4 ≤ (v ω).toReal ∧ (v ω).toReal ≤ H / 4 := by
    obtain ⟨hu₁, hu₂, hu₃⟩ := pin_gain_finite_pin hω.1
    obtain ⟨hv₁, hv₂, hv₃⟩ := pin_gain_finite_pin hω.2
    exact ⟨hu₁, hu₂, hu₃, hv₁, hv₂, hv₃⟩
  obtain ⟨hmW, hW⟩ := int_nomeet_lagWitness_measure P C E (hmA.inter hmD) (by
    intro ω hω
    dsimp only
    rw [hfirst, hsecond]
    exact ⟨(hfinite ω hω).1, (hfinite ω hω).2.2.2.1⟩)
  have hWfacts {c : ℝ} {ω : Config 1} (hw : (c, ω) ∈ W) :
      c ∈ Ioc (-H) H ∧
      ∃ b : ℝ, -H + 2 ≤ b ∧ b ≤ H ∧ min (u ω) (v ω + (c : EReal)) = (b : EReal) := by
    have hw' : ω ∈ E ∧ ((u ω).toReal : EReal) = u ω ∧ ((v ω).toReal : EReal) = v ω ∧
        c ∈ Ioo ((u ω).toReal - (v ω).toReal + 1) ((u ω).toReal - (v ω).toReal + 2) := by
      simpa only [W, intNomeetLagWitness, mem_ofPred_eq, hfirst, hsecond] using hw
    obtain ⟨hu₁, hu₂, hu₃, hv₁, hv₂, hv₃⟩ := hfinite ω hw'.1
    have hlag := hw'.2.2.2
    refine ⟨⟨by linarith only [hu₂, hv₃, hlag.1, hH],
        by linarith only [hu₃, hv₂, hlag.2, hH]⟩,
      (u ω).toReal, by linarith only [hu₂, hH], by linarith only [hu₃, hH], ?_⟩
    have hle : u ω ≤ v ω + (c : EReal) := by
      rw [← hu₁, ← hv₁, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith only [hlag.1]
    exact (min_eq_left hle).trans hu₁.symm
  have hmT : MeasurableSet T := powSave_measurableSet_switch N (4 * m : ℝ) C.I₁ C.I₂ C.G₁ C.G₂ C.F
  have hmS : MeasurableSet S := (hmW.inter hmT).diff hB
  have hSsubset : S ⊆ Ioc (-H) H ×ˢ (univ : Set (Config 1)) :=
    fun z hz => ⟨(hWfacts hz.1.1).1, mem_univ z.2⟩
  have hSn : (J.prod P).real S = M.real S := by
    unfold J M Measure.real
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply hmS,
      inter_eq_left.mpr hSsubset]
  have hWfin : M W ≠ ⊤ := by rw [hW]; exact measure_ne_top P E
  have hBfin : M B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBmass
  have hTbad : M (W \ T) ≤ ENNReal.ofReal (1 / 10) := hSwitch
  have hm₁ := measureReal_inter_add_sdiff (μ := M) (s := W) hmT hWfin
  have hWTfin : M (W ∩ T) ≠ ⊤ :=
    ne_top_of_le_ne_top hWfin (measure_mono inter_subset_left)
  have hm₂ := measureReal_inter_add_sdiff (μ := M) (s := W ∩ T) hB hWTfin
  have hBW : M.real ((W ∩ T) ∩ B) ≤ M.real B := measureReal_mono inter_subset_right hBfin
  have hWreal : (0.9 : ℝ) ≤ M.real W := by
    unfold Measure.real
    rw [hW]
    exact pin_gain_inter_mass P hmD hi hzero
  have hmass : 1 / 2 ≤ (J.prod P).real S := by
    rw [hSn]
    change 1 / 2 ≤ M.real ((W ∩ T) \ B)
    linarith only [hm₁, hm₂, hBW, hWreal,
      pin_gain_measure_real_le (by norm_num) hBmass, pin_gain_measure_real_le (by norm_num) hTbad]
  refine int_pin_gain_clip_comparison P (by linarith only [hH]) hp₀ hδ x u v
    (hmPin _ _) (hmPin _ _) (hmPin _ _) L hL hbudget S hmS hmass
    (fun _ _ hz => (hWfacts hz.1.1).2) ?_
  filter_upwards [hCopy] with lag hl
  obtain ⟨copy, hm, he, hc⟩ := hl
  refine ⟨fun z => powFill (copy z.1) z.1 z.2, ⟨hm, he⟩, ?_⟩
  filter_upwards [hc] with ω hw
  refine ⟨fun ξ => ?_, fun hs => ?_⟩
  · dsimp only
    rw [← hNew, ← hOld]
    exact hw.1 ξ
  · simp_rw [← hNew, ← hOld]
    exact hw.2 hs.2 hs.1.2

end FPPLattice
