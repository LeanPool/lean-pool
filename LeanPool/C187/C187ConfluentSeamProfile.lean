/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteGaussianDerivatives
public import LeanPool.C187.C187InterpolatedSeamDensity

/-! # Confluent seam profile -/

@[expose] public section

open scoped BigOperators Nat

namespace C187.PassB

noncomputable section

theorem harmonicMehlerAxis_ground_density {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (x y : ℝ) :
    harmonicMehlerAxis ω t x y * Real.exp (-ω / 2 * y ^ 2) =
      Real.exp (-ω * t / 2 - ω * x ^ 2 / 2) *
        singleMehlerDensity (Mehler.scale ω t) (y - Mehler.drift ω t * x) := by
  let s := Mehler.scale ω t
  let q := Mehler.drift ω t
  let σ := Real.sqrt s
  let z := (y - q * x) / σ
  have hs : 0 < s := Mehler.scale_pos hω ht
  have hσ : 0 < σ := Real.sqrt_pos.mpr hs
  have hSub : q * x + σ * z = y := by
    unfold z
    field_simp [hσ.ne']
    ring
  have h := harmonicMehlerAxis_ground_subst hω ht x z
  change harmonicMehlerAxis ω t x (q*x+σ*z) * Real.exp (-ω / 2 * (q*x+σ*z)^2) =
    Real.exp (-ω * t / 2 - ω * x ^ 2 / 2) / (σ * Real.sqrt (2 * Real.pi)) *
      hermiteMehlerGaussian z at h
  rw [hSub] at h
  rw [h]
  unfold singleMehlerDensity
  change Real.exp (-ω * t / 2 - ω * x ^ 2 / 2) / (σ * Real.sqrt (2 * Real.pi)) *
      Real.exp (-z^2/2) =
    Real.exp (-ω * t / 2 - ω * x ^ 2 / 2) *
      (Real.exp (-((y-q*x)^2)/(2*s)) / (σ * Real.sqrt (2 * Real.pi)))
  have hsq : σ ^ 2 = s := Real.sq_sqrt hs.le
  rw [show -z^2/2 = -((y-q*x)^2)/(2*s) by
    unfold z
    rw [div_pow, hsq]
    ring]
  ring

theorem harmonicMehlerAxis_transverse_density {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (x y : ℝ) :
    normalizedHermiteOrbital ω 0 y *
      (harmonicMehlerAxis ω t x y / normalizedHermiteOrbital ω 0 x) =
      Real.exp (-ω * t / 2) * singleMehlerDensity (Mehler.scale ω t) (y - Mehler.drift ω t *
          x) := by
  let C := (ω / Real.pi) ^ (1 / 4 : ℝ)
  have hC : C ≠ 0 := (Real.rpow_pos_of_pos (div_pos hω Real.pi_pos) _).ne'
  rw [normalizedHermiteOrbital_ground_eq_transverse ω hω,
    normalizedHermiteOrbital_ground_eq_transverse ω hω]
  unfold transverseOscillatorOrbital
  change C * Real.exp (-ω * y^2/2) *
    (harmonicMehlerAxis ω t x y / (C * Real.exp (-ω * x^2/2))) = _
  have hrew : -ω*y^2/2 = -ω/2*y^2 := by ring
  rw [hrew, show C * Real.exp (-ω / 2 * y ^ 2) *
      (harmonicMehlerAxis ω t x y / (C * Real.exp (-ω * x ^ 2 / 2))) =
      (harmonicMehlerAxis ω t x y * Real.exp (-ω / 2 * y ^ 2)) /
        Real.exp (-ω * x ^ 2 / 2) by
    field_simp [hC, Real.exp_ne_zero]]
  rw [harmonicMehlerAxis_ground_density hω ht, sub_eq_add_neg, Real.exp_add]
  field_simp [Real.exp_ne_zero]

/-- The real-space confluent profile, with the derivative acting on the
single-particle Gaussian. The spectator Gaussian is factored out. -/
def confluentSeamProfile (n : ℕ) (ωx ωy t ξ ay by_ : ℝ) (r : ℝ × ℝ) : ℝ :=
  (oscillatorSlaterConstant ωx (n + 1) *
    Real.exp (-ωx * ξ^2 / 2) *
    (Mehler.scale ωx t / Mehler.drift ωx t)^n) *
  (iteratedDeriv n (singleMehlerDensity (Mehler.scale ωx t)) (r.1 - Mehler.drift ωx t * ξ) *
    (singleMehlerDensity (Mehler.scale ωy t) (r.2 - Mehler.drift ωy t * by_) -
      singleMehlerDensity (Mehler.scale ωy t) (r.2 - Mehler.drift ωy t * ay)))

theorem seamDensityFromCoefficients_eq_confluentProfile {n : ℕ} {ωx ωy t : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (ht : 0 < t) (ξ ay by_ : ℝ)
    (c : Fin (n + 1) → ℝ)
    (hc : ∀ z, (∑ j, c j * normalizedHermiteOrbital ωx j z) =
      (-1) ^ n * (Real.sqrt ((n + 1).factorial : ℝ) * oscillatorSlaterConstant ωx (n + 1)) *
        Real.exp (-ωx * z ^ 2 / 2) * (z - ξ) ^ n) (r : ℝ × ℝ) :
    seamDensityFromCoefficients ωx ωy t ξ ay by_ c r =
      confluentSeamProfile n ωx ωy t ξ ay by_ r := by
  let A := (-1 : ℝ)^n * (Real.sqrt ((n + 1).factorial : ℝ) * oscillatorSlaterConstant ωx (n + 1))
  let T := Real.exp (t * (ωx / 2 + ωy / 2))
  let Eₓ := Real.exp (-ωx * t / 2 - ωx * ξ^2 / 2)
  let Eᵧ := Real.exp (-ωy * t / 2)
  let s := Mehler.scale ωx t
  let q := Mehler.drift ωx t
  let σ := Real.sqrt s
  let x := r.1 - q * ξ
  let δ := singleMehlerDensity (Mehler.scale ωy t) (r.2 - Mehler.drift ωy t * by_) -
    singleMehlerDensity (Mehler.scale ωy t) (r.2 - Mehler.drift ωy t * ay)
  have hs : 0 < s := Mehler.scale_pos hx ht
  have hσ : 0 < σ := Real.sqrt_pos.mpr hs
  have hq : 0 < q := Real.exp_pos _
  have hsq : σ^2 = s := Real.sq_sqrt hs.le
  have he j : Real.exp (t * planarOccupiedEnergy ωx ωy j) =
      T * Real.exp (t * (j : ℝ) * ωx) := by
    unfold T planarOccupiedEnergy
    rw [← Real.exp_add]
    congr 1
    ring
  have hb := backward_occupied_expansion_eq_inverseMonomial hx ht ξ A c
    (fun z => by convert hc z using 1; unfold A; ring_nf) r.1
  have hsum : (∑ j, c j * Real.exp (t * planarOccupiedEnergy ωx ωy j) *
      normalizedHermiteOrbital ωx j r.1) =
      T * (A * (inverseMehlerMonomial ωx t ξ n r.1 * Real.exp (-ωx / 2 * r.1 ^ 2))) := by
    simp_rw [he, mul_left_comm (c _) T, mul_assoc T, ← Finset.mul_sum, hb]
  have hY : normalizedHermiteOrbital ωy 0 r.2 *
      (harmonicMehlerAxis ωy t by_ r.2 / normalizedHermiteOrbital ωy 0 by_ -
        harmonicMehlerAxis ωy t ay r.2 / normalizedHermiteOrbital ωy 0 ay) = Eᵧ * δ := by
    rw [mul_sub, harmonicMehlerAxis_transverse_density hy ht by_ r.2,
      harmonicMehlerAxis_transverse_density hy ht ay r.2, ← mul_sub]
  have hX := harmonicMehlerAxis_ground_density hx ht ξ r.1
  have hRod := iteratedDeriv_singleMehlerDensity_eq_hermite n hs x
  have hT : T * Eₓ * Eᵧ = Real.exp (-ωx * ξ ^ 2 / 2) := by
    unfold T Eₓ Eᵧ
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hpow : (-1 : ℝ)^n * (σ/q)^n = (s/q)^n * (-σ⁻¹)^n := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    rw [← hsq, pow_two]
    field_simp [hσ.ne', hq.ne']
  let C := oscillatorSlaterConstant ωx (n+1)
  let h := mehlerHermiteValue n (x / σ)
  unfold seamDensityFromCoefficients
  rw [hsum]
  calc
    _ = ((harmonicMehlerAxis ωx t ξ r.1 * Real.exp (-ωx / 2 * r.1 ^ 2)) *
        (normalizedHermiteOrbital ωy 0 r.2 *
          (harmonicMehlerAxis ωy t by_ r.2 / normalizedHermiteOrbital ωy 0 by_ -
            harmonicMehlerAxis ωy t ay r.2 / normalizedHermiteOrbital ωy 0 ay))) *
        (T * (A / Real.sqrt ((n+1).factorial : ℝ)) * inverseMehlerMonomial ωx t ξ n r.1) := by ring
    _ = (C * Real.exp (-ωx * ξ^2/2)) *
        (((-1 : ℝ)^n * (σ/q)^n) * h * singleMehlerDensity s x * δ) := by
      rw [hX, hY]
      change (Eₓ * singleMehlerDensity s x * (Eᵧ * δ)) *
        (T * (A / Real.sqrt ((n+1).factorial : ℝ)) * ((σ/q)^n * h)) = _
      have hA : A / Real.sqrt ((n+1).factorial : ℝ) = (-1 : ℝ)^n * C := by
        unfold A C
        field_simp [show Real.sqrt ((n+1).factorial : ℝ) ≠ 0 by positivity]
      rw [hA, ← hT]
      ring
    _ = confluentSeamProfile n ωx ωy t ξ ay by_ r := by
      rw [hpow]
      unfold confluentSeamProfile
      change _ = (C * Real.exp (-ωx * ξ^2/2) * (s/q)^n) *
        (iteratedDeriv n (singleMehlerDensity s) x * δ)
      rw [hRod]
      ring

end

end C187.PassB
