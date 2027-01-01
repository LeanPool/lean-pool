/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Superoscillation.CostBounds

/-! C19 superoscillation: GeneralProfile estimates. -/

@[expose] public section

open Complex C19Wigner C19Talbot

namespace Superoscillation
noncomputable section

/-- A prepared spectral coefficient for a selectable target frequency `a`.
The original twice-band-edge packet is the case `a = 2`. -/
def generalCoefficient (a : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℂ :=
  (((1 + a) / 2 : ℝ) : ℂ) ^ i.val *
    (((1 - a) / 2 : ℝ) : ℂ) ^ (N - i.val) *
      (N.choose i.val : ℂ)

/-- The same native band of integer harmonics, with a variable prepared
coefficient. The band itself does not depend on `a`. -/
def generalProfile (a : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  initialPacket (harmonic N) (generalCoefficient a N) (x / N)

/-- The two band-edge factors whose N-fold interference produces the
generalized profile. -/
def generalSeed (a u : ℝ) : ℂ :=
  (((1 + a) / 2 : ℝ) : ℂ) * unitPhase u +
    (((1 - a) / 2 : ℝ) : ℂ) * unitPhase (-u)

/-- The general profile is an exact power of two legal band-edge waves;
no high-frequency native Fourier component has been inserted. -/
theorem general_profile_eq_pow (a : ℝ) (N : ℕ) (x : ℝ) :
    generalProfile a N x = generalSeed a (x / N) ^ N := by
  unfold generalProfile initialPacket generalSeed
  rw [add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : i.val ≤ N := by omega
  change generalCoefficient a N i *
    unitPhase ((harmonic N i : ℝ) * (x / N)) = _
  rw [mul_pow, mul_pow, phase_pow, phase_pow]
  have hphase : (i.val : ℝ) * (x / N) +
      ((N - i.val : ℕ) : ℝ) * -(x / N) =
        (harmonic N i : ℝ) * (x / N) := by
    unfold harmonic
    push_cast [Nat.cast_sub hle]
    ring
  rw [← hphase, C19Talbot.unitPhase_add]
  unfold generalCoefficient
  ring

/-- At zero detector coordinate every prepared target has unit amplitude.
Its potentially large global norm must therefore come from elsewhere. -/
theorem general_profile_at_zero (a : ℝ) (N : ℕ) :
    generalProfile a N 0 = 1 := by
  rw [general_profile_eq_pow]
  simp only [zero_div]
  have hseed : generalSeed a 0 =
      (1 + (a : ℂ)) / 2 + (1 - (a : ℂ)) / 2 := by
    simp [generalSeed, unitPhase]
  rw [hseed]
  have h : (1 + (a : ℂ)) / 2 + (1 - (a : ℂ)) / 2 = 1 := by ring
  rw [h, one_pow]

/-- The original profile is recovered exactly, not merely in a limit. -/
theorem general_profile_two (N : ℕ) (x : ℝ) :
    generalProfile 2 N x = profile N x := by
  unfold generalProfile profile initialPacket generalCoefficient coefficient
  congr 1
  funext i
  norm_num

/-- The two legal band-edge phases agree with a target phase of slope `a`
through first order. The mismatch is explicitly quadratic in position. -/
theorem general_seed_error (a u : ℝ)
    (hu : |u| ≤ 1) (hau : |a * u| ≤ 1) :
    ‖generalSeed a u - unitPhase (a * u)‖ ≤
      (|(1 + a) / 2| + |(1 - a) / 2| + a^2) * u^2 := by
  let p : ℝ := (1 + a) / 2
  let q : ℝ := (1 - a) / 2
  have h₁ := phase_taylor hu
  have h₂ := phase_taylor (u := -u) (by simpa only [abs_neg] using hu)
  have h₃ := phase_taylor hau
  have hsplit : generalSeed a u - unitPhase (a*u) =
      (p : ℂ) * (unitPhase u - (1 + I * (u : ℂ))) +
      (q : ℂ) * (unitPhase (-u) - (1 + I * ((-u : ℝ) : ℂ))) -
      (unitPhase (a*u) - (1 + I * ((a*u : ℝ) : ℂ))) := by
    unfold generalSeed p q
    push_cast
    ring
  rw [hsplit]
  have hp : ‖(p : ℂ)‖ = |p| := by simp
  have hq : ‖(q : ℂ)‖ = |q| := by simp
  have hbound := (norm_sub_le
    ((p : ℂ) * (unitPhase u - (1 + I * (u : ℂ))) +
      (q : ℂ) * (unitPhase (-u) - (1 + I * ((-u : ℝ) : ℂ))))
    (unitPhase (a*u) - (1 + I * ((a*u : ℝ) : ℂ)))).trans
      (add_le_add_left
        (norm_add_le
          ((p : ℂ) * (unitPhase u - (1 + I * (u : ℂ))))
          ((q : ℂ) * (unitPhase (-u) - (1 + I * ((-u : ℝ) : ℂ))))) _)
  rw [norm_mul, norm_mul, hp, hq] at hbound
  have h₂' : ‖unitPhase (-u) - (1 + I * ((-u : ℝ) : ℂ))‖ ≤ u^2 := by
    nlinarith only [h₂]
  have h₃' : ‖unitPhase (a*u) - (1 + I * ((a*u : ℝ) : ℂ))‖ ≤ a^2*u^2 := by
    simpa only [mul_pow] using h₃
  have hposp : 0 ≤ |p| := abs_nonneg _
  have hposq : 0 ≤ |q| := abs_nonneg _
  have hsum : |p| * ‖unitPhase u - (1 + I * (u : ℂ))‖ +
      |q| * ‖unitPhase (-u) - (1 + I * ((-u : ℝ) : ℂ))‖ +
      ‖unitPhase (a*u) - (1 + I * ((a*u : ℝ) : ℂ))‖ ≤
        (|p| + |q| + a^2) * u^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hposp,
      mul_le_mul_of_nonneg_left h₂' hposq, h₃']
  exact hbound.trans (by simpa only [p, q] using hsum)

/-- Across a whole finite window, a bandlimited profile can mimic any
selected apparent frequency `a`, with a certified order-dependent error.
The actual native Fourier labels remain within the original unit band. -/
theorem general_short_ripple_bound (a : ℝ) {N : ℕ} (hN : 0 < N)
    {X x : ℝ} (_hX : 0 ≤ X) (hwindow : X ≤ (N : ℝ))
    (hfrequency : |a| * X ≤ (N : ℝ)) (hx : |x| ≤ X) :
    let D := (|(1 + a) / 2| + |(1 - a) / 2| + a^2) * X^2 / (N : ℝ)^2
    ‖generalProfile a N x - unitPhase (a*x)‖ ≤
      (N : ℝ) * D * Real.exp ((N : ℝ) * D) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  let u := x / (N : ℝ)
  let C := |(1 + a) / 2| + |(1 - a) / 2| + a^2
  let D := C * X^2 / (N : ℝ)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hden : 0 < (N : ℝ)^2 := pow_pos hp _
  have hu : |u| ≤ 1 := by
    dsimp [u]
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
    exact hx.trans hwindow
  have hau : |a*u| ≤ 1 := by
    dsimp [u]
    rw [abs_mul, abs_div, abs_of_pos hp]
    calc
      |a| * (|x| / (N : ℝ)) = (|a| * |x|) / (N : ℝ) := by ring
      _ ≤ 1 := (div_le_iff₀ hp).2
        (by simpa only [one_mul] using
          (mul_le_mul_of_nonneg_left hx (abs_nonneg a)).trans hfrequency)
  have hXX : x^2 ≤ X^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hseed : ‖generalSeed a u - unitPhase (a*u)‖ ≤ D := by
    have htarget : C * u^2 ≤ D := by
      dsimp [D, u]
      rw [div_pow]
      calc
        C * (x^2 / (N : ℝ)^2) = C * x^2 / (N : ℝ)^2 := by ring
        _ ≤ C * X^2 / (N : ℝ)^2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hXX hC) hden.le
    exact (general_seed_error a u hu hau).trans htarget
  have hpow := power_error hD (unitPhase_norm _) hseed N
  have hphase : unitPhase (a*u)^N = unitPhase (a*x) := by
    rw [phase_pow]
    congr 1
    dsimp [u]
    field_simp
  rw [hphase] at hpow
  rw [general_profile_eq_pow]
  exact hpow

/-- Any prescribed finite detector window and target frequency admits one
finite preparation order whose entire local profile has the requested
uniform accuracy. The target may lie outside the legal native band. -/
theorem exists_general_profile_budget (a X : ℝ) (_hX : 0 ≤ X)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ X ≤ (N : ℝ) ∧ |a| * X ≤ (N : ℝ) ∧
      let D := (|(1 + a) / 2| + |(1 - a) / 2| + a^2) * X^2 / (N : ℝ)^2
      (N : ℝ) * D * Real.exp ((N : ℝ) * D) < η := by
  let C := |(1 + a) / 2| + |(1 - a) / 2| + a^2
  let Q := C * X^2
  let d := min 1 (η / Real.exp 1)
  have hQ : 0 ≤ Q := by dsimp [Q, C]; positivity
  have hd : 0 < d := lt_min zero_lt_one (div_pos hη (Real.exp_pos _))
  obtain ⟨N, hNbig⟩ := exists_nat_gt (max 1 (max X (max (|a| * X) (Q/d))))
  have hp : (0 : ℝ) < N :=
    lt_trans zero_lt_one ((le_max_left _ _).trans_lt hNbig)
  have hN : 0 < N := by exact_mod_cast hp
  have hwindow : X ≤ (N : ℝ) :=
    ((le_max_left X (max (|a| * X) (Q/d))).trans
      (le_max_right (1 : ℝ) _)).trans hNbig.le
  have hfrequency : |a| * X ≤ (N : ℝ) :=
    ((le_max_left (|a| * X) (Q/d)).trans
      (le_max_right X _)).trans
        ((le_max_right (1 : ℝ) _).trans hNbig.le)
  have hsmall : Q / (N : ℝ) < d := by
    apply (div_lt_iff₀ hp).2
    rw [mul_comm d (N : ℝ)]
    apply (div_lt_iff₀ hd).1
    exact (((le_max_right (|a| * X) (Q/d)).trans
      (le_max_right X _)).trans
        (le_max_right (1 : ℝ) _)).trans_lt hNbig
  refine ⟨N, hN, hwindow, hfrequency, ?_⟩
  have hscale : (N : ℝ) * (C * X^2 / (N : ℝ)^2) = Q / (N : ℝ) := by
    dsimp [Q]
    field_simp [hp.ne']
  have hExp : Real.exp (Q / (N : ℝ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (hsmall.le.trans (min_le_left _ _))
  have hEta : Q / (N : ℝ) < η / Real.exp 1 :=
    hsmall.trans_le (min_le_right _ _)
  have hProd : (Q / (N : ℝ)) * Real.exp (Q / (N : ℝ)) < η :=
    (mul_le_mul_of_nonneg_left hExp (div_nonneg hQ hp.le)).trans_lt
      ((lt_div_iff₀ (Real.exp_pos _)).1 hEta)
  dsimp only
  rw [hscale]
  exact hProd

/-- The budget theorem controls the entire local profile, not only a
sampled point. -/
theorem exists_general_short_ripple_profile (a X : ℝ) (hX : 0 ≤ X)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ X ≤ (N : ℝ) ∧ |a| * X ≤ (N : ℝ) ∧
      ∀ x : ℝ, |x| ≤ X →
        ‖generalProfile a N x - unitPhase (a*x)‖ < η := by
  obtain ⟨N, hN, hwindow, hfrequency, hbudget⟩ :=
    exists_general_profile_budget a X hX hη
  refine ⟨N, hN, hwindow, hfrequency, fun x hx => ?_⟩
  exact (general_short_ripple_bound a hN hX hwindow hfrequency hx).trans_lt hbudget

end
end Superoscillation
