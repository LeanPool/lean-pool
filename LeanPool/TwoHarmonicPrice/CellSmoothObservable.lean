/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.CellAtomicBoundary
public import LeanPool.TwoHarmonicPrice.AtomicCellLimits
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The density-weighted physical scalar response along shrinking pulses -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ComplexConjugate

namespace C201.AppendixB.SmoothCell
open C201.TiltedCell C201.SpikeTransfer

theorem cell_phase_agrees (n : ℕ) (t : ℝ) : CellEnergy.phase (n : ℤ) t = Cell.phase n t := by
  simp [CellEnergy.phase, Cell.phase]

theorem phase_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (Cell.phase n) (Complex.I * (n : ℂ) * Cell.phase n t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
  unfold Cell.phase
  push_cast
  have he := (hd.const_mul (Complex.I * (n : ℂ))).cexp
  convert! he using 1
  all_goals ring_nf

@[simp]
theorem phase_zero (n : ℕ) : Cell.phase n 0 = 1 := by simp [Cell.phase]

@[simp]
theorem phase_norm (n : ℕ) (t : ℝ) : ‖Cell.phase n t‖ = 1 := by
  simp [Cell.phase, Complex.norm_exp, Complex.mul_re]

theorem phase_lipschitz_from_zero (n : ℕ) {d : ℝ} {t : ℝ} (ht : t ∈ Icc 0 d) :
    ‖Cell.phase n t - 1‖ ≤ (n : ℝ) * t := by
  have hc : ContinuousOn (Cell.phase n) (Icc 0 d) := fun s _ ↦
    (phase_hasDerivAt n s).continuousAt.continuousWithinAt
  have hd :
    ∀ s ∈ Ico 0 d,
      HasDerivWithinAt (Cell.phase n) (Complex.I * (n : ℂ) * Cell.phase n s) (Ici s) s :=
    fun s _ ↦ (phase_hasDerivAt n s).hasDerivWithinAt
  have hnorm : ∀ s ∈ Ico 0 d, ‖Complex.I * (n : ℂ) * Cell.phase n s‖ ≤ (n : ℝ) := by
    intro s _
    simp
  simpa [phase_zero] using norm_image_sub_le_of_norm_deriv_right_le_segment hc hd hnorm t ht

/-- The actual potential/forcing solution is the three-coordinate IVP with
phase initialized to one. The theorem preserves the endpoint derivatives. -/
theorem physical_matches_native (n : ℕ) {L m b : ℝ} {ρ : ℝ → ℝ} {f p : ℝ → ℂ}
    (hρ : ContinuousOn ρ (Icc 0 L))
    (h :
      CellEnergy.Solves m b (fun t ↦ ρ t + 0 * (n : ℝ) ^ 2) (fun t ↦ ρ t • Cell.phase n t) L f
        p)
    {U : ℝ → State} (hU0 : U 0 = liftPair (f 0, p 0) + phaseSeed)
    (hU : ∀ t ∈ Icc 0 L, HasDerivAt U (coefficient (cellA m b 0 n) (ρ t) (U t)) t) :
    EqOn U (fun t ↦ (f t, p t, Cell.phase n t)) (Icc 0 L) := by
  let A := fun t ↦ coefficient (cellA m b 0 n) (ρ t)
  let x : State := (f 0, p 0, 1)
  have hA (w : State) : ContinuousOn (fun t ↦ A t w) (Icc 0 L) := by
    change ContinuousOn (fun t ↦ cellA m b 0 n w + ρ t • cellJ w) _
    exact continuousOn_const.add (hρ.smul continuousOn_const)
  apply GlobalIVP.global_linear_ivp_unique A (fun _ ↦ 0) hA (z := x)
  · exact
      ⟨by simpa [x, phaseSeed] using hU0, fun t ht ↦ by
        simpa [A] using (hU t ht).hasDerivWithinAt⟩
  · refine ⟨by simp [x], fun t ht ↦ ?_⟩
    have hd := (h.1 t ht).prodMk ((h.2 t ht).prodMk (phase_hasDerivAt n t).hasDerivWithinAt)
    convert hd using 1
    rw [add_zero]
    change
      cellA m b 0 (n : ℤ) (f t, p t, Cell.phase n t) +
          ρ t • cellJ (f t, p t, Cell.phase n t) =
        _
    rw [cellODE_readback]
    simp only [Complex.real_smul, zero_mul, add_zero, Prod.mk.injEq, Int.cast_natCast,
      and_true]
    constructor
    · simp
    · push_cast
      ring

/-- The density-weighted scalar is the actual complex response in the unit clock. -/
def observable (n : ℕ) (L : ℝ) (ρ : ℝ → ℝ) (f : ℝ → ℂ) : ℂ :=
  (L : ℂ)⁻¹ * ∫ t in 0..L, ρ t • (f t * conj (Cell.phase n t))

private theorem integral_weighted_error {a b : ℝ} {ρ : ℝ → ℝ} {g : ℝ → ℂ} (hab : a ≤ b)
    (hρ : ContinuousOn ρ (Icc a b)) {C : ℝ} (hr : ∀ t ∈ Icc a b, 0 ≤ ρ t)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ C) : ‖∫ t in a..b, ρ t • g t‖ ≤ (∫ t in a..b, ρ t) * C := by
  rw [← intervalIntegral.integral_mul_const]
  apply
    intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall _)
      ((hρ.mul continuousOn_const).intervalIntegrable_of_Icc hab)
  intro t ht
  have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
  rw [norm_smul, Real.norm_of_nonneg (hr t ht')]
  exact mul_le_mul_of_nonneg_left (hg t ht') (hr t ht')

/-- The width bound keeps the first coordinate uniform inside the pulse.
The constant background contributes at most its vanishing mass. -/
theorem observable_error {n : ℕ} {m L u d r : ℝ} {ρ q : ℝ → ℝ}
    {U : ℝ → State} {f : ℝ → ℂ}
    (hL : 0 < L) (hd : d ∈ Icc 0 L)
    (hr : ∀ t ∈ Icc 0 L, 0 ≤ ρ t) (hρ : ContinuousOn ρ (Icc 0 L))
    (hρright : ∀ t ∈ Icc d L, ρ t = r)
    (hmass : (∫ t in 0..L, ρ t) = L) (hq0 : q 0 = 0)
    (hqder : ∀ t ∈ Icc 0 L, HasDerivAt q (ρ t) t)
    (hqbound : ∀ t ∈ Icc 0 L, |q t| ≤ L)
    (hU : ∀ t ∈ Icc 0 L,
      HasDerivAt U (coefficient (cellA m (Cell.drift m L u) 0 n) (ρ t) (U t)) t)
    (hf : ∀ t ∈ Icc 0 L, f t = (U t).1) :
    let S := pulseFactor L
    let C := pulseRate m (Cell.drift m L u) 0 n L
    let V := S * ‖U 0‖ * Real.exp (C * L)
    ‖observable n L ρ f - f 0‖ ≤
      (L : ℝ)⁻¹ * (L * ((C * V + ‖f 0‖ * n) * d) + (r * (L-d)) * (V + ‖f 0‖)) := by
  dsimp only
  let S := pulseFactor L
  let C := pulseRate m (Cell.drift m L u) 0 n L
  let V := S * ‖U 0‖ * Real.exp (C * L)
  let G := fun t ↦ f t * conj (Cell.phase n t) - f 0
  have hV : 0 ≤ V := by dsimp [V, S, pulseFactor]; positivity
  have hC : 0 ≤ C := by dsimp [C, pulseRate]; positivity
  have hδsub : Icc 0 d ⊆ Icc 0 L := fun t ht ↦ ⟨ht.1, ht.2.trans hd.2⟩
  have hrightsub : Icc d L ⊆ Icc 0 L := fun t ht ↦ ⟨hd.1.trans ht.1, ht.2⟩
  have hF t (ht : t ∈ Icc 0 L) :
      ‖f t‖ ≤ V ∧ ‖f t - f 0‖ ≤ C * V * t := by
    have hb := pulse_bounds (cellA m (Cell.drift m L u) 0 n) cellJ cellJ_nilpotent
      hL.le hL.le hq0 hqder hU hqbound t ht
    refine ⟨by simpa [hf t ht, V, C, S, pulseFactor, pulseRate] using
      (norm_fst_le (U t)).trans hb.1, ?_⟩
    rw [hf t ht, hf 0 ⟨le_rfl,hL.le⟩]
    have hh := (norm_fst_le (U t - shear cellJ (q t) (U 0))).trans hb.2
    convert hh using 1
    · simp
    · dsimp [V, C, S, pulseFactor, pulseRate]
      ring_nf
  have hGleft t (ht : t ∈ Icc 0 d) : ‖G t‖ ≤ (C * V + ‖f 0‖ * n) * d := by
    calc
      ‖G t‖ = ‖(f t - f 0) * conj (Cell.phase n t) + f 0 * conj (Cell.phase n t - 1)‖ := by
        congr 1
        dsimp [G]
        simp only [map_sub, map_one]
        ring
      _ ≤ ‖(f t - f 0) * conj (Cell.phase n t)‖ + ‖f 0 * conj (Cell.phase n t - 1)‖ :=
        norm_add_le _ _
      _ ≤ C * V * t + ‖f 0‖ * ((n : ℝ) * t) := by
        simp only [norm_mul, Complex.norm_conj, phase_norm, mul_one]
        exact add_le_add (hF t (hδsub ht)).2
          (mul_le_mul_of_nonneg_left (phase_lipschitz_from_zero n ht) (norm_nonneg _))
      _ ≤ (C * V + ‖f 0‖ * n) * d := by
        rw [show C * V * t + ‖f 0‖ * ((n : ℝ) * t) = (C * V + ‖f 0‖ * n) * t by ring]
        exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
  have hGright t (ht : t ∈ Icc d L) : ‖G t‖ ≤ V + ‖f 0‖ := by
    calc
      ‖G t‖ ≤ ‖f t * conj (Cell.phase n t)‖ + ‖f 0‖ := norm_sub_le _ _
      _ ≤ V + ‖f 0‖ := by simpa using add_le_add_right (hF t (hrightsub ht)).1 ‖f 0‖
  have hfc : ContinuousOn f (Icc 0 L) := by
    have hUc : ContinuousOn U (Icc 0 L) :=
      fun t ht ↦ (hU t ht).continuousAt.continuousWithinAt
    exact (continuous_fst.comp_continuousOn hUc).congr hf
  have hphase : Continuous (Cell.phase n) := by unfold Cell.phase; fun_prop
  have hGc : ContinuousOn (fun t ↦ ρ t • G t) (Icc 0 L) :=
    hρ.smul ((hfc.mul (Complex.continuous_conj.comp hphase).continuousOn).sub continuousOn_const)
  have hmassright : (∫ t in d..L, ρ t) = r * (L-d) := by
    rw [intervalIntegral.integral_congr (fun t ht ↦ hρright t (by
      simpa only [uIcc_of_le hd.2] using ht))]
    simp [mul_comm]
  have hmassleft : (∫ t in 0..d, ρ t) ≤ L := by
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      ((hρ.mono hδsub).intervalIntegrable_of_Icc (μ := volume) hd.1)
      ((hρ.mono hrightsub).intervalIntegrable_of_Icc (μ := volume) hd.2)
    have hn := intervalIntegral.integral_nonneg (μ := volume) hd.2 (fun t ht ↦ hr t (hrightsub ht))
    linarith
  have hleft := integral_weighted_error hd.1 (hρ.mono hδsub)
    (fun t ht ↦ hr t (hδsub ht)) hGleft
  have hright := integral_weighted_error hd.2 (hρ.mono hrightsub)
    (fun t ht ↦ hr t (hrightsub ht)) hGright
  rw [hmassright] at hright
  have hnorm : ‖∫ t in 0..L, ρ t • G t‖ ≤
      L * ((C * V + ‖f 0‖ * n) * d) + (r * (L-d)) * (V + ‖f 0‖) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hGc.mono hδsub).intervalIntegrable_of_Icc (μ := volume) hd.1)
      ((hGc.mono hrightsub).intervalIntegrable_of_Icc (μ := volume) hd.2)]
    exact (norm_add_le _ _).trans
      (add_le_add (hleft.trans (mul_le_mul_of_nonneg_right hmassleft
        (by have := hd.1; positivity))) hright)
  have hlinear : (∫ t in 0..L, ρ t • G t) =
      (∫ t in 0..L, ρ t • (f t * conj (Cell.phase n t))) - (L : ℂ) * f 0 := by
    simp only [G, smul_sub]
    have ha : IntervalIntegrable (fun t ↦ ρ t • (f t * conj (Cell.phase n t))) volume 0 L :=
      (hρ.smul (hfc.mul (Complex.continuous_conj.comp
        hphase).continuousOn)).intervalIntegrable_of_Icc hL.le
    have hb : IntervalIntegrable (fun t ↦ ρ t • f 0) volume 0 L :=
      (hρ.smul continuousOn_const).intervalIntegrable_of_Icc hL.le
    rw [intervalIntegral.integral_sub ha hb, intervalIntegral.integral_smul_const, hmass,
      Complex.real_smul]
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hdiff : observable n L ρ f - f 0 = (L : ℂ)⁻¹ * ∫ t in 0..L, ρ t • G t := by
    rw [hlinear, observable, mul_sub, ← mul_assoc, inv_mul_cancel₀ hLC, one_mul]
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL.le]
  exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hL.le)

end C201.AppendixB.SmoothCell
