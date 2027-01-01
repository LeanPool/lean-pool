/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19JeansInstability.Dispersion

/-! # Native time multipliers and density readout -/
@[expose] public section
namespace C19Jeans

open Complex C19Core.CoarseGraining
noncomputable section

/-- Radial and angular coordinates for each of the two live fields. -/
structure Components (F : Type) where
  /-- Matter amplitude variation, read by the matter density. -/
  matterRadial : F
  /-- Matter phase variation in the rotating frame. -/
  matterAngular : F
  /-- Regulator amplitude variation in its fixed direction. -/
  chiRadial : F
  /-- Regulator phase variation in its fixed direction. -/
  chiAngular : F

/-- Odd centered difference around the middle layer, before time rescaling. -/
def FirstDifference {F : Type} [AddGroup F] (u : ℕ → F) (n : ℕ) : F :=
  u (n+2) - u n

/-- Even centered second difference around the middle layer. -/
def SecondDifference {F : Type} [Ring F] (u : ℕ → F) (n : ℕ) : F :=
  u (n+2) - 2*u (n+1) + u n

/-- Four real rows of the centered time update in the rotating matter frame. -/
def RippleRows (b k : ℝ) (u : ℕ → Components ℝ) (n : ℕ) : Prop :=
  let a := fun n => (u n).matterRadial
  let s := fun n => (u n).matterAngular
  let c := fun n => (u n).chiRadial
  let e := fun n => (u n).chiAngular
  carrierCos b * SecondDifference a n - (carrier b).im * FirstDifference s n +
      timeStep^2 * ((matterSpatial b k + 2*occupation b)*a (n+1) + realMix b k*c (n+1)) = 0 ∧
  (carrier b).im * FirstDifference a n + carrierCos b * SecondDifference s n +
      timeStep^2 * (matterSpatial b k*s (n+1) + phaseMix b k*e (n+1)) = 0 ∧
  SecondDifference c n + timeStep^2 *
      ((chiSpatial b k + chiRadial b)*c (n+1) + realMix b k*a (n+1)) = 0 ∧
  SecondDifference e n + timeStep^2 *
      (chiSpatial b k*e (n+1) + phaseMix b k*s (n+1)) = 0

/-- Quadratic relation between a modal step ratio and its centered spectral parameter. -/
def MultiplierLaw (d : ℝ) (z : ℂ) : Prop :=
  z^2 = (2+(timeStep:ℂ)^2*(d:ℂ))*z-1

/-- Odd centered symbol evaluated on a step multiplier. -/
def temporalOdd (d : ℝ) (z : ℂ) : ℂ :=
  (2*z-2-(timeStep:ℂ)^2*(d:ℂ))/(timeStep:ℂ)^2

theorem timeStep_ne : (timeStep : ℂ) ≠ 0 := by norm_num [timeStep]

theorem odd_sq {d : ℝ} {z : ℂ} (hz : MultiplierLaw d z) :
    temporalOdd d z ^ 2 = ((d*(4/timeStep^2+d) : ℝ) : ℂ) := by
  unfold temporalOdd
  push_cast
  unfold MultiplierLaw at hz
  norm_num [timeStep] at hz ⊢
  linear_combination (4 * (19:ℂ)^4)*hz

theorem second_powers {d : ℝ} {z : ℂ} (hz : MultiplierLaw d z) (n : ℕ) :
    SecondDifference (fun j => z^j) n = (timeStep:ℂ)^2*(d:ℂ)*z^(n+1) := by
  unfold SecondDifference MultiplierLaw at *
  simp only [pow_add, pow_one]
  linear_combination z^n*hz

theorem first_powers {d : ℝ} {z : ℂ} (hz : MultiplierLaw d z) (n : ℕ) :
    FirstDifference (fun j => z^j) n = (timeStep:ℂ)^2*temporalOdd d z*z^(n+1) := by
  unfold FirstDifference temporalOdd MultiplierLaw at *
  simp only [pow_add, pow_one]
  norm_num [timeStep] at hz ⊢
  linear_combination -z^n*hz

/-- Larger positive real step ratio for a positive centered spectral parameter. -/
def realMultiplier (d : ℝ) : ℂ :=
  ((1+timeStep^2*d/2 + Real.sqrt ((1+timeStep^2*d/2)^2-1) : ℝ) : ℂ)

theorem real_multiplier_law {d : ℝ} (hd : 0 < d) :
    MultiplierLaw d (realMultiplier d) ∧ 1 < (realMultiplier d).re := by
  let a := 1+timeStep^2*d/2
  have ha : 1 < a := by
    dsimp [a]
    norm_num [timeStep]
    linarith
  have hs : 0 ≤ a^2-1 := by nlinarith [sq_nonneg (a-1)]
  have hsq := Real.sq_sqrt hs
  have he : 2+timeStep^2*d = 2*a := by dsimp [a]; ring
  constructor
  · unfold MultiplierLaw realMultiplier
    change ((a+Real.sqrt (a^2-1) : ℝ):ℂ)^2 =
      (2+(timeStep:ℂ)^2*(d:ℂ))*((a+Real.sqrt (a^2-1) : ℝ):ℂ)-1
    exact_mod_cast (show (a+Real.sqrt (a^2-1))^2 =
        (2+timeStep^2*d)*(a+Real.sqrt (a^2-1))-1 by
      rw [he]
      linear_combination hsq)
  · change 1 < a+Real.sqrt (a^2-1)
    linarith [Real.sqrt_nonneg (a^2-1)]

/-- Positive-phase unit-circle ratio in the short-wave witness band. -/
def unitMultiplier (d : ℝ) : ℂ := harmonicPhaseStep timeStep (-d)

theorem unit_multiplier_law {d : ℝ} (h₀ : -(1 / 2 : ℝ) < d) (h₁ : d < 0) :
    MultiplierLaw d (unitMultiplier d) ∧ normSq (unitMultiplier d) = 1 ∧
      (unitMultiplier d).re < 1 := by
  have hk : 0 ≤ centeredPhaseRateSq timeStep (-d) := by
    unfold centeredPhaseRateSq
    apply mul_nonneg (by linarith)
    norm_num [timeStep]
    linarith
  obtain ⟨hn, hl⟩ := harmonicPhaseStep_laws timeStep (-d) hk
  refine ⟨?_, hn, ?_⟩
  · unfold MultiplierLaw unitMultiplier
    push_cast at hl
    convert hl using 1; ring
  · change 1-timeStep^2*(-d)/2 < 1
    norm_num [timeStep]
    linarith

/-- Complexification of the four real linear rows, with normalized density coordinate. -/
def ModalRows (b k d : ℝ) (f : ℂ) (u : Components ℂ) : Prop :=
  let a := u.matterRadial
  let s := u.matterAngular
  let c := u.chiRadial
  let e := u.chiAngular
  ((carrierCos b*d + matterSpatial b k + 2*occupation b : ℝ):ℂ)*a -
      ((carrier b).im:ℂ)*f*s + (realMix b k : ℂ)*c = 0 ∧
  ((carrier b).im:ℂ)*f*a + ((carrierCos b*d + matterSpatial b k : ℝ):ℂ)*s +
      (phaseMix b k : ℂ)*e = 0 ∧
  (realMix b k : ℂ)*a + (radialDiagonal b k d : ℂ)*c = 0 ∧
  (phaseMix b k : ℂ)*s + (phaseDiagonal b k d : ℂ)*e = 0

/-- Density-normalized mode reconstructed from the two nonsingular regulator rows. -/
def eigenComponents (b k d : ℝ) (f : ℂ) : Components ℂ :=
  let s := -((carrier b).im:ℂ)*f*(phaseDiagonal b k d : ℂ)/(phaseMinor b k d : ℂ)
  ⟨1, s, -(realMix b k : ℂ)/(radialDiagonal b k d : ℂ),
    -(phaseMix b k : ℂ)*s/(phaseDiagonal b k d : ℂ)⟩

theorem modal_rows_of_det {b k d : ℝ} {z : ℂ} (hb : Background b)
    (hz : MultiplierLaw d z) (hdet : determinant b k d = 0)
    (hr : radialDiagonal b k d ≠ 0) (hp : phaseDiagonal b k d ≠ 0)
    (hm : phaseMinor b k d ≠ 0) :
    ModalRows b k d (temporalOdd d z) (eigenComponents b k d (temporalOdd d z)) := by
  let f := temporalOdd d z
  have hf : f^2 = ((d*(4/timeStep^2+d) : ℝ) : ℂ) := odd_sq hz
  have hi : (((carrier b).im:ℝ):ℂ)^2 = (carrierSinSq b : ℂ) := by
    exact_mod_cast carrier_im_sq hb
  have hu : (realMix b k : ℂ)^2 = ((occupation b*b*(2+gamma*k)^2 : ℝ):ℂ) := by
    exact_mod_cast realMix_sq hb k
  have hv : (phaseMix b k : ℂ)^2 = ((occupation b*b*(gamma*k)^2 : ℝ):ℂ) := by
    exact_mod_cast phaseMix_sq hb k
  have hc : ((determinant b k d : ℝ):ℂ) = 0 := by exact_mod_cast hdet
  have hr' : (radialDiagonal b k d : ℂ) ≠ 0 := by exact_mod_cast hr
  have hp' : (phaseDiagonal b k d : ℂ) ≠ 0 := by exact_mod_cast hp
  have hm' : (phaseMinor b k d : ℂ) ≠ 0 := by exact_mod_cast hm
  have hrad : (radialMinor b k d : ℂ) =
      ((carrierCos b*d + matterSpatial b k + 2*occupation b : ℝ):ℂ)*
        (radialDiagonal b k d:ℂ) - (realMix b k:ℂ)^2 := by
    rw [hu]
    unfold radialMinor
    push_cast
    ring
  have hphase : (phaseMinor b k d : ℂ) =
      ((carrierCos b*d + matterSpatial b k : ℝ):ℂ)*
        (phaseDiagonal b k d:ℂ) - (phaseMix b k:ℂ)^2 := by
    rw [hv]
    unfold phaseMinor
    push_cast
    ring
  have htime : (↑(carrier b).im : ℂ)^2*f^2 =
      ((carrierSinSq b * d * (4/timeStep^2+d) : ℝ):ℂ) := by
    rw [hi, hf]
    push_cast
    ring
  have hd : (radialMinor b k d:ℂ)*(phaseMinor b k d:ℂ) +
      (((↑(carrier b).im : ℂ)^2*f^2)*(radialDiagonal b k d:ℂ)*(phaseDiagonal b k d:ℂ)) = 0 := by
    rw [htime, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, ← ofReal_add]
    exact hc
  change ModalRows b k d f (eigenComponents b k d f)
  unfold ModalRows eigenComponents
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hr', hm']
    rw [hrad] at hd
    linear_combination hd
  · field_simp [hp', hm']
    rw [hphase]
    ring
  · field_simp [hr']; ring
  · field_simp [hp']; ring

/-- Real physical history obtained from a complexified modal solution. -/
def realHistory (z : ℂ) (u : Components ℂ) (n : ℕ) : Components ℝ :=
  ⟨(u.matterRadial*z^n).re, (u.matterAngular*z^n).re,
    (u.chiRadial*z^n).re, (u.chiAngular*z^n).re⟩

private theorem real_first {d : ℝ} {z : ℂ} (hz : MultiplierLaw d z) (u : ℂ) (n : ℕ) :
    FirstDifference (fun j => (u*z^j).re) n =
      ((timeStep:ℂ)^2*temporalOdd d z*u*z^(n+1)).re := by
  unfold FirstDifference
  rw [← Complex.sub_re]
  congr 1
  have h := first_powers hz n
  unfold FirstDifference at *
  linear_combination u*h

private theorem scalar_real (r : ℝ) (z : ℂ) :
    ((r:ℂ)*z).re = r*z.re := by simp [Complex.mul_re]

private theorem real_second {d : ℝ} {z : ℂ} (hz : MultiplierLaw d z) (u : ℂ) (n : ℕ) :
    SecondDifference (fun j => (u*z^j).re) n =
      ((timeStep:ℂ)^2*(d:ℂ)*u*z^(n+1)).re := by
  unfold SecondDifference
  rw [← show (2*u*z^(n+1)).re = 2*(u*z^(n+1)).re by
    rw [mul_assoc]; simp [Complex.mul_re, Complex.mul_im]]
  rw [← Complex.sub_re, ← Complex.add_re]
  congr 1
  have h := second_powers hz n
  unfold SecondDifference at h
  linear_combination u*h

theorem ripple_rows_of_modes {b k d : ℝ} {z : ℂ} {u : Components ℂ}
    (hz : MultiplierLaw d z) (hu : ModalRows b k d (temporalOdd d z) u) (n : ℕ) :
    RippleRows b k (realHistory z u) n := by
  obtain ⟨ha, hs, hc, he⟩ := hu
  unfold RippleRows realHistory
  dsimp only
  simp only [real_second hz, real_first hz]
  constructor
  · rw [← scalar_real, ← scalar_real, ← scalar_real, ← scalar_real,
      ← Complex.add_re, ← scalar_real, ← Complex.sub_re, ← Complex.add_re, ← Complex.zero_re]
    apply congrArg Complex.re
    push_cast at ha ⊢
    linear_combination (timeStep:ℂ)^2*z^(n+1)*ha
  constructor
  · rw [← scalar_real, ← scalar_real, ← scalar_real, ← scalar_real,
      ← Complex.add_re, ← Complex.add_re, ← scalar_real, ← Complex.add_re, ← Complex.zero_re]
    apply congrArg Complex.re
    push_cast at hs ⊢
    linear_combination (timeStep:ℂ)^2*z^(n+1)*hs
  constructor
  · rw [← scalar_real, ← scalar_real, ← Complex.add_re, ← scalar_real,
      ← Complex.add_re, ← Complex.zero_re]
    apply congrArg Complex.re
    unfold radialDiagonal at hc
    push_cast at hc ⊢
    linear_combination (timeStep:ℂ)^2*z^(n+1)*hc
  · rw [← scalar_real, ← scalar_real, ← Complex.add_re, ← scalar_real,
      ← Complex.add_re, ← Complex.zero_re]
    apply congrArg Complex.re
    unfold phaseDiagonal at he
    push_cast at he ⊢
    linear_combination (timeStep:ℂ)^2*z^(n+1)*he

end
end C19Jeans
