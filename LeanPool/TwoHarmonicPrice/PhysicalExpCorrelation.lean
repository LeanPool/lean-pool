/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.PhysicalExpClock
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Physical exponential-lag correlation with the actual independent visible noise -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology MeasureTheory

namespace C201.AppendixB.PhysicalExp

open CellEnergy (phase)

theorem phase_add (n : ℤ) (a b : ℝ) : phase n (a + b) = phase n a * phase n b := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_norm (n : ℤ) (x : ℝ) : ‖phase n x‖ = 1 := by
  have h := CellEnergy.phase_normSq n x
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (phase n x)]

theorem phase_re (n : ℤ) (x : ℝ) : (phase n x).re = Real.cos ((n : ℝ) * x) := by
  simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- Integrate the literal independent visible Brownian coordinate at a fixed
operational date. The variance normalization gives the exact eps*n². -/
theorem relativePhase_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (B : IsPreBrownianReal W P) (n : ℤ) {eps : ℝ} (eps0 : 0 ≤ eps)
    (t : ℝ≥0) :
    (∫ ω, phase n (Real.sqrt (2 * eps) * W t ω) ∂P) =
      (Real.exp (-(eps * (n : ℝ) ^ 2 * (t : ℝ))) : ℂ) := by
  let z : ℂ := Complex.I * (((n : ℝ) * Real.sqrt (2 * eps) : ℝ) : ℂ)
  have laws := complexMGF_gaussianReal (B.hasLaw_eval t) z
  have sq : Real.sqrt (2 * eps) ^ 2 = 2 * eps := Real.sq_sqrt (by positivity)
  calc
    _ = complexMGF (W t) P z := by
      unfold complexMGF
      apply integral_congr_ae
      exact
        ae_of_all _ fun ω => by
          change
            Complex.exp (Complex.I * (((n : ℝ) * (Real.sqrt (2 * eps) * W t ω) : ℝ) : ℂ)) =
              Complex.exp (z * (W t ω : ℂ))
          apply congrArg Complex.exp
          unfold z
          push_cast
          ring
    _ = _ := by
      rw [laws, Complex.ofReal_zero, mul_zero, zero_add, Complex.ofReal_exp]
      congr 1
      unfold z
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, mul_pow, sq]
      push_cast
      ring

/-- When the visible coordinate is averaged at the original inverse date,
the common lift stays untouched and acquires just the Gaussian damping. -/
theorem relativePhase_at_date {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (B : IsPreBrownianReal W P) (n : ℤ) {eps : ℝ} (eps0 : 0 ≤ eps)
    (s d : ℝ) :
    (∫ ω, phase n (d + Real.sqrt (2 * eps) * W s.toNNReal ω) ∂P) =
      Real.exp (-(eps * (n : ℝ) ^ 2 * (s.toNNReal : ℝ))) • phase n d := by
  simp_rw [phase_add]
  rw [integral_const_mul, relativePhase_gaussian B n eps0, mul_comm, Complex.real_smul]

theorem clock_add_constant {Ω : Type*} {Y : ℝ → Ω → ℝ} (Yc : ∀ ω, Continuous (Y · ω))
    {ρ : ℝ → ℝ} (ρc : Continuous ρ) (a t : ℝ) (ω : Ω) :
    CellKilling.clock Y (fun x => ρ x + a) t ω = CellKilling.clock Y ρ t ω + a * t := by
  have iρ : IntervalIntegrable (fun r => ρ (Y r ω)) volume 0 t :=
    (ρc.comp (Yc ω)).intervalIntegrable 0 t
  have ia : IntervalIntegrable (fun _ : ℝ => a) volume 0 t :=
    continuous_const.intervalIntegrable 0 t
  change (∫ r in 0..t, ρ (Y r ω) + a) = (∫ r in 0..t, ρ (Y r ω)) + a * t
  rw [intervalIntegral.integral_add iρ ia, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_comm t a]

section Product

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable (Y : ℝ → Ω₁ → ℝ) (Yc : ∀ ω, Continuous (Y · ω))
variable (ρ : ℝ → ℝ) (ρc : Continuous ρ) {lo hi : ℝ}
variable (lo_pos : 0 < lo) (ρlo : ∀ x, lo ≤ ρ x) (ρhi : ∀ x, ρ x ≤ hi)
variable (W : ℝ≥0 → Ω₂ → ℝ) (eps y : ℝ)

/-- The actual real lifted displacement at physical lag h. The first path,
lag, and independent visible-noise path are the three product coordinates. -/
def physicalDisplacement (p : Ω₁ × ℝ × Ω₂) : ℝ :=
  let s := inverseDate Y Yc ρ ρc lo_pos ρlo ρhi p.1 p.2.1
  (Y s p.1 - y) + Real.sqrt (2 * eps) * W s.toNNReal p.2.2

include Yc in
private theorem measurable_random_date (s : Ω₁ × ℝ × Ω₂ → ℝ) (sm : Measurable s)
    (Ym : ∀ t, Measurable (Y t)) (Wm : ∀ t, Measurable (W t)) (Wc : ∀ ω, Continuous (W · ω)) :
    Measurable
      (fun p : Ω₁ × ℝ × Ω₂ =>
        (Y (s p) p.1 - y) + Real.sqrt (2 * eps) * W (s p).toNNReal p.2.2) := by
  have Yj : Measurable (fun p : ℝ × Ω₁ => Y p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable Yc Ym
  let Z (t : ℝ) (w : Ω₂) := W t.toNNReal w
  have Zc (w : Ω₂) : Continuous (Z · w) := (Wc w).comp continuous_real_toNNReal
  have Zm (t : ℝ) : Measurable (Z t) := Wm t.toNNReal
  have Zj : Measurable (fun p : ℝ × Ω₂ => Z p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable Zc Zm
  have left : Measurable (fun p : Ω₁ × ℝ × Ω₂ => (s p, p.1)) := sm.prodMk measurable_fst
  have right : Measurable (fun p : Ω₁ × ℝ × Ω₂ => (s p, p.2.2)) :=
    sm.prodMk (measurable_snd.comp measurable_snd)
  exact ((Yj.comp left).sub measurable_const).add (measurable_const.mul (Zj.comp right))

theorem physicalDisplacement_measurable (Ym : ∀ t, Measurable (Y t))
    (Wm : ∀ t, Measurable (W t)) (Wc : ∀ ω, Continuous (W · ω)) :
    Measurable (physicalDisplacement Y Yc ρ ρc lo_pos ρlo ρhi W eps y) := by
  let s (p : Ω₁ × ℝ × Ω₂) := inverseDate Y Yc ρ ρc lo_pos ρlo ρhi p.1 p.2.1
  have pack : Measurable (fun p : Ω₁ × ℝ × Ω₂ => (p.2.1, p.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have inverse_m :
    Measurable (fun p : ℝ × Ω₁ => inverseDate Y Yc ρ ρc lo_pos ρlo ρhi p.2 p.1) :=
    measurable_inverseDate Y Yc ρ ρc lo_pos ρlo ρhi Ym
  have sm : Measurable s := by simpa only [s, Function.comp_def] using inverse_m.comp pack
  unfold physicalDisplacement
  change
    Measurable
      (fun p : Ω₁ × ℝ × Ω₂ =>
        (Y (s p) p.1 - y) + Real.sqrt (2 * eps) * W (s p).toNNReal p.2.2)
  exact measurable_random_date Y Yc W eps y s sm Ym Wm Wc

variable (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)

/-- Genuine independent product experiment with Exp(1) as the physical lag. -/
def physicalCorrelation (n : ℤ) : ℝ :=
  ∫ p,
    Real.cos
      ((n : ℝ) *
        physicalDisplacement Y Yc ρ ρc lo_pos ρlo ρhi W eps y
          p) ∂P₁.prod ((expMeasure 1).prod P₂)

/-- Fubini integrates the independent visible coordinate, then the actual
Exp(1) clock is substituted by the original density clock. -/
theorem physicalCorrelation_eq_operational [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (Ym : ∀ t, Measurable (Y t)) (Wm : ∀ t, Measurable (W t)) (Wc : ∀ ω, Continuous (W · ω))
    (B : IsPreBrownianReal W P₂) (eps0 : 0 ≤ eps) (n : ℤ) :
    physicalCorrelation Y Yc ρ ρc lo_pos ρlo ρhi W eps y P₁ P₂ n =
      ((∫ ω,
            (∫ t in Ioi (0 : ℝ),
              CellKilling.survival Y (fun x => ρ x + eps * (n : ℝ) ^ 2) t ω •
                (ρ (Y t ω) • phase n (Y t ω)) ∂volume) ∂P₁) *
          phase n (-y)).re := by
  let E := expMeasure 1
  let : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure (by norm_num)
  let D := physicalDisplacement Y Yc ρ ρc lo_pos ρlo ρhi W eps y
  let A (ω : Ω₁) (h : ℝ) := inverseDate Y Yc ρ ρc lo_pos ρlo ρhi ω h
  let H (p : Ω₁ × ℝ × Ω₂) := phase n (D p)
  have hz : Continuous (phase n) := by unfold phase; fun_prop
  have Hm : Measurable H :=
    hz.measurable.comp
      (physicalDisplacement_measurable Y Yc ρ ρc lo_pos ρlo ρhi W eps y Ym Wm Wc)
  have Hi : Integrable H (P₁.prod (E.prod P₂)) :=
    Integrable.of_bound Hm.aestronglyMeasurable 1
      (ae_of_all _ fun p => (phase_norm n (D p)).le)
  have Hrow (ω : Ω₁) : Integrable (fun p : ℝ × Ω₂ => H (ω, p)) (E.prod P₂) :=
    Integrable.of_bound (Hm.comp measurable_prodMk_left).aestronglyMeasurable 1
      (ae_of_all _ fun p => (phase_norm n (D (ω, p))).le)
  have re_integral :
    physicalCorrelation Y Yc ρ ρc lo_pos ρlo ρhi W eps y P₁ P₂ n =
      (∫ p, H p ∂P₁.prod (E.prod P₂)).re := by
    change _ = Complex.reCLM (∫ p, H p ∂P₁.prod (E.prod P₂))
    rw [← Complex.reCLM.integral_comp_comm Hi]
    apply integral_congr_ae
    exact ae_of_all _ fun p => (phase_re n (D p)).symm
  have relative (ω : Ω₁) (h : ℝ) :
    (∫ w, H (ω, h, w) ∂P₂) =
      Real.exp (-(eps * (n : ℝ) ^ 2 * ((A ω h).toNNReal : ℝ))) • phase n (Y (A ω h) ω - y) :=
    relativePhase_at_date B n eps0 (A ω h) (Y (A ω h) ω - y)
  have clock_integral (ω : Ω₁) :
    (∫ h,
        Real.exp (-(eps * (n : ℝ) ^ 2 * ((A ω h).toNNReal : ℝ))) •
          phase n (Y (A ω h) ω - y) ∂E) =
      (∫ t in Ioi (0 : ℝ),
          CellKilling.survival Y (fun x => ρ x + eps * (n : ℝ) ^ 2) t ω •
            (ρ (Y t ω) • phase n (Y t ω)) ∂volume) *
        phase n (-y) := by
    let g (t : ℝ) := Real.exp (-(eps * (n : ℝ) ^ 2 * (t.toNNReal : ℝ))) • phase n (Y t ω - y)
    change (∫ h, g (A ω h) ∂E) = _
    rw [show
        (∫ h, g (A ω h) ∂E) =
          ∫ t in Ioi (0 : ℝ), Real.exp (-CellKilling.clock Y ρ t ω) • (ρ (Y t ω) • g t)
        from integral_inverseDate_expOne Y Yc ρ ρc lo_pos ρlo ρhi ω g,
      ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 ≤ t := (show 0 < t from ht).le
    dsimp only [g]
    rw [Real.coe_toNNReal t ht0, sub_eq_add_neg, phase_add, CellKilling.survival,
      clock_add_constant Yc ρc, neg_add_rev, Real.exp_add]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  rw [re_integral, integral_prod H Hi, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  exact
    ae_of_all _ fun ω => by
      change
        (∫ p : ℝ × Ω₂, H (ω, p) ∂E.prod P₂) =
          (∫ t in Ioi (0 : ℝ),
              CellKilling.survival Y (fun x => ρ x + eps * (n : ℝ) ^ 2) t ω •
                (ρ (Y t ω) • phase n (Y t ω)) ∂volume) *
            phase n (-y)
      rw [integral_prod _ (Hrow ω)]
      simp_rw [relative, clock_integral]

end Product

/-- Fixed-start correlation for the actual momentum solution on the real lift. -/
theorem nativePhysicalExpCorrelation {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {W₁ : ℝ≥0 → Ω₁ → ℝ} {W₂ : ℝ≥0 → Ω₂ → ℝ} (B₁ : IsPreBrownianReal W₁ P₁)
    (W₁m : ∀ r, Measurable (W₁ r)) (W₁c : ∀ ω, Continuous (W₁ · ω))
    (B₂ : IsPreBrownianReal W₂ P₂) (W₂m : ∀ r, Measurable (W₂ r))
    (W₂c : ∀ ω, Continuous (W₂ · ω)) {m b y eps : ℝ} (hm : 0 < m) (eps0 : 0 ≤ eps) (n : ℤ)
    (ρ : ℝ → ℝ) (ρc : Continuous ρ) {lo hi : ℝ} (lo_pos : 0 < lo) (ρlo : ∀ x, lo ≤ ρ x)
    (ρhi : ∀ x, ρ x ≤ hi) {f p : ℝ → ℂ} (hf : ∀ x, HasDerivAt f ((1 / m : ℝ) • p x) x)
    (hp :
      ∀ x,
        HasDerivAt p ((-b / m : ℝ) • p x + (ρ x + eps * (n : ℝ) ^ 2) • f x - ρ x • phase n x)
          x)
    {F C : ℝ} (F0 : 0 ≤ F) (fb : ∀ x, ‖f x‖ ≤ F) (C0 : 0 ≤ C)
    (f₂b :
      ∀ x,
        ‖(1 / m : ℝ) •
              ((-b / m : ℝ) • p x + (ρ x + eps * (n : ℝ) ^ 2) • f x - ρ x • phase n x)‖ ≤
          C) :
    physicalCorrelation (CellKilling.position W₁ m b y)
        (CellKilling.continuous_position_sample W₁c m b y) ρ ρc lo_pos ρlo ρhi W₂ eps y P₁ P₂
        n =
      (f y * phase n (-y)).re := by
  have Ym (t : ℝ) : Measurable (CellKilling.position W₁ m b y t) :=
    measurable_const.add (measurable_const.mul (W₁m _))
  rw [physicalCorrelation_eq_operational _ _ _ _ _ _ _ _ _ _ _ _ Ym W₂m W₂c B₂ eps0 n, ←
    CellKilling.nativeCellFourierResolvent (y := y) B₁ W₁m W₁c hm eps0 n ρ ρc lo_pos ρlo ρhi
      hf hp F0 fb C0 f₂b]

end C201.AppendixB.PhysicalExp
