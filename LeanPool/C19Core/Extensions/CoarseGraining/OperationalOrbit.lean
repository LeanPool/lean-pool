/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.AreaProfiles
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! LeanPool C19Core coarse-graining module. -/


@[expose] public section
namespace C19Core.CoarseGraining
open BigOperators LeanDirac Complex
noncomputable section

variable {Site : Type}

/- The scalar centered phase calculation is adapted from the balanced clock
in C19Core.Compatibility.Infinite, which predates Lean's module system. -/
/-- Exported C19Core declaration: centeredPhaseRateSq. -/
def centeredPhaseRateSq (h K : ℝ) : ℝ := K * (1-h^2*K/4)

/-- Exported C19Core declaration: harmonicPhaseStep. -/
def harmonicPhaseStep (h K : ℝ) : ℂ :=
  ⟨1-h^2*K/2, h*Real.sqrt (centeredPhaseRateSq h K)⟩

/-- Exported C19Core declaration: harmonicPhaseStep_laws. -/
theorem harmonicPhaseStep_laws (h K : ℝ) (hk : 0 ≤ centeredPhaseRateSq h K) :
    normSq (harmonicPhaseStep h K) = 1 ∧
      harmonicPhaseStep h K ^ 2 = ((2-h^2*K : ℝ) : ℂ)*harmonicPhaseStep h K-1 := by
  have hs := Real.sq_sqrt hk
  unfold centeredPhaseRateSq at hs
  constructor
  · change (1-h^2*K/2)*(1-h^2*K/2)+(h*_)*(h*_) = 1
    unfold centeredPhaseRateSq
    linear_combination h^2*hs
  · apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, harmonicPhaseStep, zero_mul, sub_zero]
      unfold centeredPhaseRateSq
      linear_combination -h^2*hs
    · simp [harmonicPhaseStep, sq, Complex.mul_im]
      ring

/-- Exported C19Core declaration: clockAmplitude. -/
def clockAmplitude (x h K : ℝ) (n : ℕ) : ℂ :=
  harmonicPhaseStep h K ^ n * (Real.sqrt x : ℝ)

/-- Exported C19Core declaration: clock_norm. -/
theorem clock_norm (x h K : ℝ) (n : ℕ) (hk : 0 ≤ centeredPhaseRateSq h K) :
    normSq (clockAmplitude x h K n) = normSq ((Real.sqrt x : ℝ) : ℂ) := by
  simp [clockAmplitude, map_pow, (harmonicPhaseStep_laws h K hk).1]

/-- Exported C19Core declaration: clock_recurrence. -/
theorem clock_recurrence (x h K : ℝ) (n : ℕ) (hk : 0 ≤ centeredPhaseRateSq h K) :
    clockAmplitude x h K (n+2) = 2*clockAmplitude x h K (n+1)-clockAmplitude x h K n +
      (h^2 : ℂ) * (-(K : ℂ)*clockAmplitude x h K (n+1)) := by
  simp only [clockAmplitude, pow_add, pow_one]
  rw [(harmonicPhaseStep_laws h K hk).2]
  push_cast
  ring

/-- The uniform polarization is read as a clock. The other polarization
carries a spatial phase. χ is perpendicular to both. -/
def calibrationLayer (u : Site → ℂ) (a b c : ℂ) : VectorLayer Site :=
  fun i => (![0, a, b * u i], ![c, 0, 0])

/-- Exported C19Core declaration: spectralRulerForce. -/
def spectralRulerForce (g : C19Lattice Site) (u : Site → ℂ) (i : Site) : ℂ :=
  ∑ n, (2 * c19Weight n : ℝ) • (u (g.neighbor i n) - u i)

/-- Exported C19Core declaration: clockRate. -/
def clockRate (p q s : ℝ) : ℝ := p+q+s

/-- Exported C19Core declaration: rulerRate. -/
def rulerRate (p q s D : ℝ) : ℝ := clockRate p q s + s*D/19^2

/-- Exported C19Core declaration: calibrationWell. -/
def calibrationWell (s : ℝ) : ℝ := 3*(s-19^2)^5/19^8

/-- Exported C19Core declaration: calibrationChiRate. -/
def calibrationChiRate (p q s D : ℝ) : ℝ := p+q+calibrationWell s+q*D/19^2

/-- Exported C19Core declaration: stencil_calibration. -/
private theorem stencil_calibration (g : C19Lattice Site) (u : Site → ℂ) (a b c : ℂ) (i : Site) :
    vectorStencil g (channels ∘ calibrationLayer u a b c) i =
      (![0, c*b*spectralRulerForce g u i, 0], 0) := by
  have hχ (j : Fin 3) :
      (vectorStencil g (channels ∘ calibrationLayer u a b c) i).2 j = 0 := by
    let eval : SiteVector →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ calibrationLayer u a b c) i) = 0
    simp [vectorStencil, map_sum, eval, channels, calibrationLayer]
  apply Prod.ext
  · funext j
    let eval : SiteVector →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ calibrationLayer u a b c) i) = _
    fin_cases j
    · simp [vectorStencil, map_sum, map_smul, map_sub, eval, channels,
        calibrationLayer, wedge, spectralRulerForce]
    · have hsum :
          (∑ n : C19Neighbor, (2 * (c19Weight n : ℂ)) *
            (c * (b * u (g.neighbor i n)) - c * (b * u i))) =
            c * b * ∑ n : C19Neighbor, 2 * (c19Weight n : ℂ) *
              (u (g.neighbor i n) - u i) := by
        calc
          _ = ∑ n, c * b *
              (2 * (c19Weight n : ℂ) * (u (g.neighbor i n) - u i)) := by
            apply Finset.sum_congr rfl
            intro n hn
            ring
          _ = _ := by rw [Finset.mul_sum]
      simpa [vectorStencil, map_sum, map_smul, map_sub, eval, channels,
        calibrationLayer, wedge, spectralRulerForce] using hsum
    · simp [vectorStencil, map_sum, map_smul, map_sub, eval, channels,
        calibrationLayer, wedge, spectralRulerForce]
  · funext j
    exact hχ j

/-- All three squared rates are consequences of the native force, including
the reciprocal loading of the χ phase by the traveling polarization. -/
theorem calibration_vector_force (g : C19Lattice Site) (u : Site → ℂ) (D : ℝ)
    (hu : ∀ i, normSq (u i) = 1)
    (hsp : ∀ i, spectralRulerForce g u i = -(D : ℂ) * u i)
    (a b c : ℂ) :
    vectorForce g (calibrationLayer u a b c) =
      calibrationLayer u (-(clockRate (normSq a) (normSq b) (normSq c) : ℝ) • a)
        (-(rulerRate (normSq a) (normSq b) (normSq c) D : ℝ) • b)
        (-(calibrationChiRate (normSq a) (normSq b) (normSq c) D : ℝ) • c) := by
  have hinner (z : ℂ) : star z * z = (normSq z : ℂ) := by
    simpa [mul_comm] using (Complex.mul_conj z)
  have hnorm (i : Site) : star (u i) * u i = 1 := by rw [hinner, hu]; norm_num
  funext i
  unfold vectorForce
  rw [stencil_calibration, hsp]
  have hp : density ![0, a, b*u i] = normSq a + normSq b := by
    simp [density, Fin.sum_univ_three, normSq_mul, hu]
  have hc : density ![c, 0, 0] = normSq c := by
    simp [density, Fin.sum_univ_three]
  have hbu : star b * star (u i) * b * u i = (normSq b : ℂ) := by
    calc
      _ = (star b*b)*(star (u i)*u i) := by ring
      _ = _ := by rw [hinner, hnorm, mul_one]
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [localForce, onsiteGradient, stateOfLayer, hp, hc, transportResponse, calibrationLayer,
      wedgeAdjoint, c3ScaleReal, Complex.real_smul, clockRate, rulerRate, calibrationChiRate,
      calibrationWell]
  · ring
  · simp only [starRingEnd_apply]
    linear_combination (-(D:ℂ)*b*u i/361)*(hinner c)
  · simp only [starRingEnd_apply]
    linear_combination (-(D:ℂ)*c/361)*hbu

/-- Exported C19Core declaration: calibrationHistory. -/
def calibrationHistory (u : Site → ℂ) (p q s D h : ℝ) (n : ℕ) : State Site :=
  stateOfLayer (calibrationLayer u (clockAmplitude p h (clockRate p q s) n)
    (clockAmplitude q h (rulerRate p q s D) n)
    (clockAmplitude s h (calibrationChiRate p q s D) n))

/-- Exported C19Core declaration: calibration_exact. -/
theorem calibration_exact [Fintype Site] (g : C19Lattice Site) (u : Site → ℂ)
    (p q s D h : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (hu : ∀ i, normSq (u i) = 1)
    (hsp : ∀ i, spectralRulerForce g u i = -(D : ℂ) * u i)
    (ht₁ : 0 ≤ centeredPhaseRateSq h (clockRate p q s))
    (ht₂ : 0 ≤ centeredPhaseRateSq h (rulerRate p q s D))
    (ht₃ : 0 ≤ centeredPhaseRateSq h (calibrationChiRate p q s D)) (n : ℕ) :
    LeanGauge.advance h (c19Bond g) (calibrationHistory u p q s D h n)
      (calibrationHistory u p q s D h (n+1)) =
        calibrationHistory u p q s D h (n+2) := by
  have hstep := native_vector_step g h (calibrationHistory u p q s D h n)
    (calibrationHistory u p q s D h (n+1))
  rw [← stateOfLayer_vectorLayer
    (LeanGauge.advance _ (c19Bond g) (calibrationHistory u p q s D h n)
      (calibrationHistory u p q s D h (n+1))), hstep]
  congr 1
  simp only [calibrationHistory, vectorLayer_stateOfLayer, calibration_vector_force g u D hu hsp,
    clock_norm _ _ _ _ ht₁, clock_norm _ _ _ _ ht₂, clock_norm _ _ _ _ ht₃,
    normSq_ofReal, ← sq, Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt hs]
  funext i
  simp only [two_nsmul]
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [calibrationLayer, Complex.real_smul,
      clock_recurrence _ _ _ n ht₁, clock_recurrence _ _ _ n ht₂, clock_recurrence _ _ _ n ht₃]
    <;> ring

/-- Exported C19Core declaration: axisAngle. -/
def axisAngle (N : ℕ) : ℝ := 2 * Real.pi / N

/-- Exported C19Core declaration: axisStencilRate. -/
def axisStencilRate (θ : ℝ) : ℝ := 24*(1-Real.cos θ)

/-- Exported C19Core declaration: axisWave. -/
def axisWave (N : ℕ) [NeZero N] (i : PeriodicCubicSite N) : ℂ :=
  ZMod.stdAddChar (i 0)

/-- Exported C19Core declaration: axisWave_norm. -/
theorem axisWave_norm (N : ℕ) [NeZero N] (i : PeriodicCubicSite N) :
    normSq (axisWave N i) = 1 := by
  rw [axisWave, ZMod.stdAddChar_apply, normSq_eq_norm_sq]
  simp

/-- Exported C19Core declaration: axisWave_neighbor. -/
theorem axisWave_neighbor (N : ℕ) [NeZero N] (i : PeriodicCubicSite N) (n : C19Neighbor) :
    axisWave N (periodicC19Neighbor N i n) =
      axisWave N i * Complex.exp (Complex.I * ((axisAngle N : ℝ) : ℂ) * (c19Coord 0 n : ℤ)) := by
  unfold axisWave periodicC19Neighbor
  rw [AddChar.map_add_eq_mul, ZMod.stdAddChar_coe]
  unfold axisAngle
  push_cast
  ring_nf

/-- Exported C19Core declaration: axis_offset_weights. -/
private theorem axis_offset_weights (d : ℤ) (hd : d = 1 ∨ d = -1) :
    ∑ n : C19Neighbor, (if c19Coord 0 n = d then c19Weight n else 0) = 6 := by
  rcases hd with rfl | rfl
  all_goals
    simp_rw [c19_weight_is_integer_weight]
    exact_mod_cast (show (∑ n : C19Neighbor,
      if c19Coord 0 n = _ then c19IntegerWeight n else 0) = 6 by decide)

/-- Exported C19Core declaration: periodic_axis_stencil. -/
private theorem periodic_axis_stencil (N : ℕ)
    (v : PeriodicCubicSite N → ℂ) (pitch : ℝ)
    (hv : ∀ i n, v (periodicC19Neighbor N i n) =
      v i * Complex.exp (Complex.I * (pitch : ℂ) * (c19Coord 0 n : ℤ)))
    (i : PeriodicCubicSite N) :
    spectralRulerForce (periodicC19Geometry N) v i = -(axisStencilRate pitch : ℝ) • v i := by
  let θ := (pitch : ℂ)
  let plus := Complex.exp (Complex.I*θ)-1
  let minus := Complex.exp (-(Complex.I*θ))-1
  have hterm (n : C19Neighbor) :
      Complex.exp (Complex.I*θ*(c19Coord 0 n : ℤ))-1 =
        (if c19Coord 0 n = 1 then plus else 0) +
          (if c19Coord 0 n = -1 then minus else 0) := by
    have hn : c19Coord 0 n = 1 ∨ c19Coord 0 n = -1 ∨ c19Coord 0 n = 0 := by
      fin_cases n <;> decide
    rcases hn with hn | hn | hn <;> simp [hn, plus, minus]
  have hsum :
      (∑ n : C19Neighbor, (c19Weight n : ℂ) *
        ((if c19Coord 0 n = 1 then plus else 0) + (if c19Coord 0 n = -1 then minus else 0))) =
        6*plus+6*minus := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · have hp := congrArg (fun x : ℝ => (x : ℂ)) (axis_offset_weights 1 (Or.inl rfl))
      push_cast at hp
      have he (n : C19Neighbor) : (c19Weight n : ℂ) *
          (if c19Coord 0 n = 1 then plus else 0) =
          (if c19Coord 0 n = 1 then (c19Weight n : ℂ) else 0) * plus := by
        split <;> simp
      simp_rw [he, ← Finset.sum_mul]
      simpa only [apply_ite, ofReal_zero] using congrArg (fun x : ℂ => x*plus) hp
    · have hm := congrArg (fun x : ℝ => (x : ℂ)) (axis_offset_weights (-1) (Or.inr rfl))
      push_cast at hm
      have he (n : C19Neighbor) : (c19Weight n : ℂ) *
          (if c19Coord 0 n = -1 then minus else 0) =
          (if c19Coord 0 n = -1 then (c19Weight n : ℂ) else 0) * minus := by
        split <;> simp
      simp_rw [he, ← Finset.sum_mul]
      simpa only [apply_ite, ofReal_zero] using congrArg (fun x : ℂ => x*minus) hm
  have htrig : 2*(6*plus+6*minus) = -(axisStencilRate pitch : ℝ) := by
    dsimp [plus, minus, θ, axisStencilRate]
    push_cast
    rw [mul_comm Complex.I]
    rw [show -((pitch : ℂ)*Complex.I) = (-(pitch : ℂ))*Complex.I by ring]
    rw [Complex.cos]
    ring
  unfold spectralRulerForce
  simp only [periodicC19Geometry, hv, Complex.real_smul]
  calc
    _ = 2*v i * (∑ n : C19Neighbor, (c19Weight n : ℂ) *
        (Complex.exp (Complex.I*θ*(c19Coord 0 n : ℤ))-1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by dsimp [θ]; push_cast; ring
    _ = _ := by
      simp_rw [hterm]
      rw [hsum, mul_right_comm (2:ℂ), htrig, ofReal_neg]

/-- Exported C19Core declaration: axisWave_stencil. -/
theorem axisWave_stencil (N : ℕ) [NeZero N] (i : PeriodicCubicSite N) :
    spectralRulerForce (periodicC19Geometry N) (axisWave N) i =
      -(axisStencilRate (axisAngle N) : ℝ) • axisWave N i :=
  periodic_axis_stencil N (axisWave N) (axisAngle N) (axisWave_neighbor N) i

/-- Exported C19Core declaration: axisWave_power_stencil. -/
theorem axisWave_power_stencil (N : ℕ) [NeZero N] (m : ℕ) (i : PeriodicCubicSite N) :
    spectralRulerForce (periodicC19Geometry N) (fun j => axisWave N j ^ m) i =
      -(axisStencilRate (m*axisAngle N) : ℝ) • axisWave N i ^ m := by
  apply periodic_axis_stencil
  intro j n
  rw [axisWave_neighbor, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- Exported C19Core declaration: axisWave_square_stencil. -/
theorem axisWave_square_stencil (N : ℕ) [NeZero N] (i : PeriodicCubicSite N) :
    spectralRulerForce (periodicC19Geometry N) (fun j => axisWave N j ^ 2) i =
      -(axisStencilRate (2*axisAngle N) : ℝ) • axisWave N i ^ 2 := by
  simpa using axisWave_power_stencil N 2 i


end
end C19Core.CoarseGraining
