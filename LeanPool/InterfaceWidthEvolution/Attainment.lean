/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.InterfaceWidthEvolution.Evolution

/-! # Attainment: spike train, steady mode, alternating mode

The attenuation factors are BounceInterface's static
filter, reused by import in `Basic`; they are not read
off that formula here but attained by iterating the
layer step on explicit streams. That attainment, with
train sum, train energy, and modes, is the headline. A single incident spike produces a reflected
train whose peak is attenuated by `1 / (1 + q)`, whose
amplitude sum is the full sharp amplitude, and whose
energy is attenuated by `1 / (1 + 2 * q)`. A steady stream
is attained with no attenuation at a quantitative rate. An
alternating stream, the shortest wavelength the step can
carry, attains a periodic orbit attenuated by
`1 / (1 + 2 * q)`. Candidate only.
-/

namespace LeanPool.InterfaceWidthEvolution

public section

/-- Incident spike: amplitude `A` at step `0`, then quiet. -/
@[expose] def spike (A : Rat) : Nat → Rat :=
  fun t => if t = 0 then A else 0

/-- Alternating sign, the shortest-wavelength stream. -/
@[expose] def altSign : Nat → Rat
  | 0 => 1
  | t + 1 => -altSign t

theorem spike_zero (A : Rat) : spike A 0 = A := by
  simp [spike]

theorem spike_succ (A : Rat) (t : Nat) :
    spike A (t + 1) = 0 := by
  simp [spike]

theorem altSign_succ (t : Nat) :
    altSign (t + 1) = -altSign t := rfl

theorem altSign_sq (t : Nat) :
    altSign t * altSign t = 1 := by
  induction t with
  | zero => simp [altSign]
  | succ k ih =>
    rw [altSign_succ]
    grind

theorem altSign_abs (t : Nat) : absR (altSign t) = 1 := by
  have h1 := altSign_sq t
  have h2 : absR (altSign t) * absR (altSign t) = 1 := by
    rw [absR_sq]; exact h1
  have h3 := absR_nonneg (altSign t)
  by_cases h4 : absR (altSign t) ≤ 1
  · by_cases h5 : absR (altSign t) = 1
    · exact h5
    · exfalso
      have h6 : absR (altSign t) * absR (altSign t)
          < 1 * 1 := by
        have h7 : 0 < (1 - absR (altSign t))
            * (1 + absR (altSign t)) :=
          Rat.mul_pos (by grind) (by grind)
        grind
      grind
  · exfalso
    have h6 : 1 * 1
        < absR (altSign t) * absR (altSign t) := by
      have h7 : 0 < (absR (altSign t) - 1)
          * (absR (altSign t) + 1) :=
        Rat.mul_pos (by grind) (by grind)
      grind
    grind

theorem sumR_ext {f g : Nat → Rat}
    (h : ∀ t, f t = g t) (n : Nat) :
    sumR f n = sumR g n := by
  induction n with
  | zero => simp only [sumR_zero]
  | succ k ih =>
    rw [sumR_succ, sumR_succ, ih, h k]

/-- Quantitative decay of the retention power: at width
parameter `q`, after `t` steps the retained fraction is at
most `q / (q + t)`. This is the attainment rate.
-/
theorem powR_retention_le {q : Rat} (hq : 0 < q)
    (t : Nat) :
    powR (retention q) t ≤ q / (q + t) := by
  induction t with
  | zero =>
    rw [powR_zero]
    have e0 : (((0 : Nat)) : Rat) = 0 := rfl
    rw [e0]
    have h1 : q / (q + 0) = 1 := by
      have hq' : q ≠ 0 := by grind
      grind
    rw [h1]
    grind
  | succ k ih =>
    have hk : (0 : Rat) ≤ k := nat_cast_nonneg k
    have hcast : (((k + 1 : Nat)) : Rat) = (k : Rat) + 1 := by
      simp
    rw [powR_succ, hcast]
    have h1 : retention q * powR (retention q) k
        ≤ retention q * (q / (q + k)) := by
      have h2 : 0 ≤ retention q
          * (q / (q + k) - powR (retention q) k) :=
        Rat.mul_nonneg
          (retention_nonneg (by grind)) (by grind)
      grind
    have h2 : retention q * (q / (q + k))
        ≤ q / (q + (k + 1)) := by
      have e1 : retention q * (q / (q + k))
          = (q * q) / ((1 + q) * (q + k)) := by
        simp only [retention]
        have ha : (1 + q) ≠ 0 := by grind
        have hb : (q + (k : Rat)) ≠ 0 := by grind
        grind
      rw [e1]
      apply div_le_div_of_cross_le
        (Rat.mul_pos (by grind) (by grind)) (by grind)
      have h3 : 0 ≤ q * (k : Rat) :=
        Rat.mul_nonneg (by grind) hk
      have e2 : q * ((1 + q) * (q + k))
          = q * q * (q + (k + 1)) + q * k := by
        grind
      grind
    grind

/-! ## Spike attainment -/

theorem evolve_spike {q : Rat} (hq : 0 ≤ q)
    (A : Rat) (t : Nat) :
    evolve q (spike A) 0 (t + 1)
      = atten q * powR (retention q) t * A := by
  induction t with
  | zero =>
    rw [evolve_succ_retention hq, evolve_zero,
      spike_zero, powR_zero]
    grind
  | succ k ih =>
    have h1 : evolve q (spike A) 0 (k + 1 + 1)
        = retention q * evolve q (spike A) 0 (k + 1)
          + atten q * spike A (k + 1) :=
      evolve_succ_retention hq (spike A) 0 (k + 1)
    rw [h1, ih, spike_succ, powR_succ]
    grind

theorem reflected_spike {zL zR q : Rat} (hq : 0 ≤ q)
    (A : Rat) (t : Nat) :
    reflected zL zR q (spike A) 0 t
      = reflCoeff zL zR * atten q
        * powR (retention q) t * A := by
  simp only [reflected]
  rw [evolve_spike hq]
  grind

theorem transmitted_spike {zL zR q : Rat} (hq : 0 ≤ q)
    (A : Rat) (t : Nat) :
    transmitted zL zR q (spike A) 0 t
      = transCoeff zL zR * atten q
        * powR (retention q) t * A := by
  simp only [transmitted]
  rw [evolve_spike hq]
  grind

theorem reflected_spike_peak {zL zR q : Rat}
    (hq : 0 ≤ q) (A : Rat) :
    reflected zL zR q (spike A) 0 0
      = atten q * (reflCoeff zL zR * A) := by
  rw [reflected_spike hq, powR_zero]
  grind

theorem transmitted_spike_peak {zL zR q : Rat}
    (hq : 0 ≤ q) (A : Rat) :
    transmitted zL zR q (spike A) 0 0
      = atten q * (transCoeff zL zR * A) := by
  rw [transmitted_spike hq, powR_zero]
  grind

theorem reflected_spike_abs {zL zR q : Rat}
    (hq : 0 ≤ q) (A : Rat) (t : Nat) :
    absR (reflected zL zR q (spike A) 0 t)
      = atten q * powR (retention q) t
        * absR (reflCoeff zL zR * A) := by
  rw [reflected_spike hq]
  have e1 : reflCoeff zL zR * atten q
        * powR (retention q) t * A
      = (atten q * powR (retention q) t)
        * (reflCoeff zL zR * A) := by grind
  rw [e1, absR_mul,
    absR_of_nonneg (Rat.mul_nonneg
      (by have h := atten_pos hq; grind)
      (powR_nonneg (retention_nonneg hq) t))]

theorem reflected_spike_abs_le_peak {zL zR q : Rat}
    (hq : 0 ≤ q) (A : Rat) (t : Nat) :
    absR (reflected zL zR q (spike A) 0 t)
      ≤ atten q * absR (reflCoeff zL zR * A) := by
  rw [reflected_spike_abs hq]
  have h1 : powR (retention q) t ≤ 1 :=
    powR_le_one (retention_nonneg hq)
      (by have h := retention_lt_one hq; grind) t
  have h2 : 0 ≤ atten q * (1 - powR (retention q) t)
      * absR (reflCoeff zL zR * A) :=
    Rat.mul_nonneg
      (Rat.mul_nonneg
        (by have h := atten_pos hq; grind) (by grind))
      (absR_nonneg _)
  grind

theorem reflected_spike_abs_lt_sharp {zL zR q : Rat}
    (hq : 0 < q) {A : Rat}
    (hA : reflCoeff zL zR * A ≠ 0) (t : Nat) :
    absR (reflected zL zR q (spike A) 0 t)
      < absR (reflCoeff zL zR * A) := by
  have h1 : absR (reflected zL zR q (spike A) 0 t)
      ≤ atten q * absR (reflCoeff zL zR * A) :=
    reflected_spike_abs_le_peak (by grind) A t
  have h2 : atten q * absR (reflCoeff zL zR * A)
      < absR (reflCoeff zL zR * A) := by
    have h3 : 0 < (1 - atten q)
        * absR (reflCoeff zL zR * A) :=
      Rat.mul_pos (by
        have h := atten_lt_one hq; grind)
        (absR_pos_of_ne hA)
    grind
  grind

theorem reflected_spike_sign {zL zR q : Rat}
    (hq : 0 < q) {A : Rat} (hA : 0 < A) (t : Nat) :
    (0 < reflected zL zR q (spike A) 0 t
      ↔ 0 < reflCoeff zL zR)
    ∧ (reflected zL zR q (spike A) 0 t < 0
      ↔ reflCoeff zL zR < 0) := by
  rw [reflected_spike (by grind)]
  have hpos : 0 < atten q * powR (retention q) t * A :=
    Rat.mul_pos
      (Rat.mul_pos (atten_pos (by grind))
        (powR_pos (retention_pos hq) t)) hA
  constructor
  · constructor
    · intro h
      by_cases hc : 0 < reflCoeff zL zR
      · exact hc
      · exfalso
        have h1 : reflCoeff zL zR * atten q
            * powR (retention q) t * A ≤ 0 := by
          have e1 : reflCoeff zL zR * atten q
                * powR (retention q) t * A
              = reflCoeff zL zR
                * (atten q * powR (retention q) t
                  * A) := by grind
          rw [e1]
          have h2 := mul_nonpos_of_nonneg_of_nonpos
            (by grind : (0 : Rat)
              ≤ atten q * powR (retention q) t * A)
            (by grind : reflCoeff zL zR ≤ 0)
          grind
        grind
    · intro h
      have e1 : reflCoeff zL zR * atten q
            * powR (retention q) t * A
          = reflCoeff zL zR
            * (atten q * powR (retention q) t * A) := by
        grind
      rw [e1]
      exact Rat.mul_pos h hpos
  · constructor
    · intro h
      by_cases hc : reflCoeff zL zR < 0
      · exact hc
      · exfalso
        have h1 : 0 ≤ reflCoeff zL zR * atten q
            * powR (retention q) t * A := by
          have e1 : reflCoeff zL zR * atten q
                * powR (retention q) t * A
              = reflCoeff zL zR
                * (atten q * powR (retention q) t
                  * A) := by grind
          rw [e1]
          exact Rat.mul_nonneg (by grind) (by grind)
        grind
    · intro h
      have e1 : reflCoeff zL zR * atten q
            * powR (retention q) t * A
          = reflCoeff zL zR
            * (atten q * powR (retention q) t * A) := by
        grind
      rw [e1]
      have h2 := mul_nonpos_of_nonneg_of_nonpos
        (by grind : (0 : Rat)
          ≤ atten q * powR (retention q) t * A)
        (by grind : reflCoeff zL zR ≤ 0)
      have h3 : reflCoeff zL zR
          * (atten q * powR (retention q) t * A)
          ≠ 0 := by
        intro hc
        cases Rat.mul_eq_zero.mp hc with
        | inl h4 => grind
        | inr h4 => grind
      grind

/-! ## Train sums -/

theorem reflected_train_sum {zL zR q : Rat}
    (hq : 0 ≤ q) (A : Rat) (n : Nat) :
    sumR (fun t => reflected zL zR q (spike A) 0 t) n
      = reflCoeff zL zR * A
        * (1 - powR (retention q) n) := by
  have h1 : sumR (fun t => reflected zL zR q
        (spike A) 0 t) n
      = sumR (fun t => (reflCoeff zL zR * atten q * A)
          * powR (retention q) t) n := by
    apply sumR_ext
    intro t
    rw [reflected_spike hq]
    grind
  rw [h1, sumR_scale,
    sumR_powR (by
      have h := retention_lt_one hq; grind) n,
    one_sub_retention hq]
  have h2 : atten q ≠ 0 := by
    have h := atten_pos hq; grind
  grind

theorem transmitted_train_sum {zL zR q : Rat}
    (hq : 0 ≤ q) (A : Rat) (n : Nat) :
    sumR (fun t => transmitted zL zR q (spike A) 0 t) n
      = transCoeff zL zR * A
        * (1 - powR (retention q) n) := by
  have h1 : sumR (fun t => transmitted zL zR q
        (spike A) 0 t) n
      = sumR (fun t => (transCoeff zL zR * atten q * A)
          * powR (retention q) t) n := by
    apply sumR_ext
    intro t
    rw [transmitted_spike hq]
    grind
  rw [h1, sumR_scale,
    sumR_powR (by
      have h := retention_lt_one hq; grind) n,
    one_sub_retention hq]
  have h2 : atten q ≠ 0 := by
    have h := atten_pos hq; grind
  grind

theorem reflected_train_sum_abs_le {zL zR q : Rat}
    (hq : 0 ≤ q) (A : Rat) (n : Nat) :
    absR (sumR (fun t => reflected zL zR q
        (spike A) 0 t) n)
      ≤ absR (reflCoeff zL zR * A) := by
  rw [reflected_train_sum hq, absR_mul]
  have h1 : absR (1 - powR (retention q) n) ≤ 1 := by
    have h2 : powR (retention q) n ≤ 1 :=
      powR_le_one (retention_nonneg hq)
        (by have h := retention_lt_one hq; grind) n
    have h3 : 0 ≤ powR (retention q) n :=
      powR_nonneg (retention_nonneg hq) n
    rw [absR_of_nonneg (by grind)]
    grind
  have h4 := absR_nonneg (reflCoeff zL zR * A)
  have h5 : 0 ≤ (1 - absR (1 - powR (retention q) n))
      * absR (reflCoeff zL zR * A) :=
    Rat.mul_nonneg (by grind) h4
  grind

/-! ## Train energy -/

theorem spike_outgoing_energy_step {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q)
    (A : Rat) (t : Nat) :
    reflected zL zR q (spike A) 0 t
        * reflected zL zR q (spike A) 0 t / zL
      + transmitted zL zR q (spike A) 0 t
          * transmitted zL zR q (spike A) 0 t / zR
      = (atten q * atten q) * powR
          (retention q * retention q) t
        * (A * A / zL) := by
  have h1 : reflected zL zR q (spike A) 0 t
        * reflected zL zR q (spike A) 0 t / zL
      + transmitted zL zR q (spike A) 0 t
          * transmitted zL zR q (spike A) 0 t / zR
      = outFlux zL zR (evolve q (spike A) 0 (t + 1)) := by
    simp only [reflected, transmitted, outFlux]
  rw [h1, outFlux_eq hL hR, evolve_spike hq]
  have h2 : powR (retention q) t
        * powR (retention q) t
      = powR (retention q * retention q) t :=
    powR_sq _ _
  have hz : zL ≠ 0 := by grind
  grind

theorem spike_train_energy {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q)
    (A : Rat) (n : Nat) :
    sumR (fun t => reflected zL zR q (spike A) 0 t
          * reflected zL zR q (spike A) 0 t / zL
        + transmitted zL zR q (spike A) 0 t
            * transmitted zL zR q (spike A) 0 t / zR) n
      = energyAtten q * (A * A / zL)
        * (1 - powR (retention q * retention q) n) := by
  have h1 : sumR (fun t => reflected zL zR q
          (spike A) 0 t
          * reflected zL zR q (spike A) 0 t / zL
        + transmitted zL zR q (spike A) 0 t
            * transmitted zL zR q (spike A) 0 t / zR) n
      = sumR (fun t => ((atten q * atten q)
            * (A * A / zL))
          * powR (retention q * retention q) t) n := by
    apply sumR_ext
    intro t
    rw [spike_outgoing_energy_step hL hR hq]
    grind
  have hlam : retention q * retention q ≠ 1 := by
    have h2 : retention q * retention q < 1 := by
      have h3 := retention_nonneg hq
      have h4 := retention_lt_one hq
      have h5 : 0 < (1 - retention q)
          * (1 + retention q) :=
        Rat.mul_pos (by grind) (by grind)
      grind
    grind
  rw [h1, sumR_scale, sumR_powR hlam n]
  have h6 := atten_sq_div_one_sub_retention_sq hq
  have h7 : (1 - retention q * retention q) ≠ 0 := by
    grind
  grind

theorem spike_reflected_energy {zL zR q : Rat}
    (hL : 0 < zL) (_hR : 0 < zR) (hq : 0 ≤ q)
    (A : Rat) (n : Nat) :
    sumR (fun t => reflected zL zR q (spike A) 0 t
          * reflected zL zR q (spike A) 0 t / zL) n
      = energyAtten q * reflFrac zL zR * (A * A / zL)
        * (1 - powR (retention q * retention q) n) := by
  have h1 : sumR (fun t => reflected zL zR q
          (spike A) 0 t
          * reflected zL zR q (spike A) 0 t / zL) n
      = sumR (fun t => ((atten q * atten q)
            * (reflFrac zL zR * (A * A / zL)))
          * powR (retention q * retention q) t) n := by
    apply sumR_ext
    intro t
    rw [reflected_spike hq]
    simp only [reflFrac]
    have h2 : powR (retention q) t
          * powR (retention q) t
        = powR (retention q * retention q) t :=
      powR_sq _ _
    have hz : zL ≠ 0 := by grind
    grind
  have hlam : retention q * retention q ≠ 1 := by
    have h2 : retention q * retention q < 1 := by
      have h3 := retention_nonneg hq
      have h4 := retention_lt_one hq
      have h5 : 0 < (1 - retention q)
          * (1 + retention q) :=
        Rat.mul_pos (by grind) (by grind)
      grind
    grind
  rw [h1, sumR_scale, sumR_powR hlam n]
  have h6 := atten_sq_div_one_sub_retention_sq hq
  have h7 : (1 - retention q * retention q) ≠ 0 := by
    grind
  grind

theorem spike_train_energy_le {zL zR q : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (hq : 0 ≤ q)
    (A : Rat) (n : Nat) :
    sumR (fun t => reflected zL zR q (spike A) 0 t
          * reflected zL zR q (spike A) 0 t / zL
        + transmitted zL zR q (spike A) 0 t
            * transmitted zL zR q (spike A) 0 t / zR) n
      ≤ energyAtten q * (A * A / zL) := by
  rw [spike_train_energy hL hR hq]
  have h1 : powR (retention q * retention q) n ≤ 1 :=
    powR_le_one
      (Rat.mul_nonneg (retention_nonneg hq)
        (retention_nonneg hq))
      (by
        have h3 := retention_nonneg hq
        have h4 := retention_lt_one hq
        have h5 : 0 ≤ (1 - retention q)
            * (1 + retention q) :=
          Rat.mul_nonneg (by grind) (by grind)
        grind) n
  have h2 : 0 ≤ energyAtten q * (A * A / zL) :=
    Rat.mul_nonneg
      (by have h := energyAtten_pos hq; grind)
      (div_nonneg_of_nonneg_of_pos (sq_nonneg A) hL)
  have h3 : 0 ≤ energyAtten q * (A * A / zL)
      * powR (retention q * retention q) n :=
    Rat.mul_nonneg h2
      (powR_nonneg
        (Rat.mul_nonneg (retention_nonneg hq)
          (retention_nonneg hq)) n)
  grind

/-! ## Steady mode attainment -/

theorem evolve_const_fixed {q : Rat} (hq : 0 ≤ q)
    (A : Rat) (t : Nat) :
    evolve q (fun _ => A) A t = A := by
  induction t with
  | zero => simp only [evolve_zero]
  | succ k ih =>
    rw [evolve_succ, ih]
    exact stepLayer_fixed hq A

theorem evolve_const {q : Rat} (hq : 0 ≤ q)
    (A x0 : Rat) (t : Nat) :
    evolve q (fun _ => A) x0 t
      = A + powR (retention q) t * (x0 - A) := by
  have h1 := evolve_sub_same_stream hq (fun _ => A)
    x0 A t
  rw [evolve_const_fixed hq] at h1
  grind

theorem evolve_const_zero_start {q : Rat} (hq : 0 ≤ q)
    (A : Rat) (t : Nat) :
    evolve q (fun _ => A) 0 t
      = (1 - powR (retention q) t) * A := by
  rw [evolve_const hq]
  grind

theorem steady_reflected_error {zL zR q : Rat}
    (hq : 0 ≤ q) (A x0 : Rat) (t : Nat) :
    reflected zL zR q (fun _ => A) x0 t
      - reflCoeff zL zR * A
      = reflCoeff zL zR * powR (retention q) (t + 1)
        * (x0 - A) := by
  simp only [reflected]
  rw [evolve_const hq]
  grind

theorem steady_error_abs_le {zL zR q : Rat}
    (hq : 0 < q) (A x0 : Rat) (t : Nat) :
    absR (reflected zL zR q (fun _ => A) x0 t
        - reflCoeff zL zR * A)
      ≤ q / (q + (t + 1 : Nat))
        * absR (reflCoeff zL zR * (x0 - A)) := by
  rw [steady_reflected_error (by grind)]
  have e1 : reflCoeff zL zR * powR (retention q) (t + 1)
        * (x0 - A)
      = powR (retention q) (t + 1)
        * (reflCoeff zL zR * (x0 - A)) := by grind
  rw [e1, absR_mul,
    absR_of_nonneg (powR_nonneg
      (retention_nonneg (by grind)) _)]
  have h1 := powR_retention_le hq (t + 1)
  have h2 := absR_nonneg (reflCoeff zL zR * (x0 - A))
  have h3 : 0 ≤ (q / (q + ((t + 1 : Nat) : Rat))
      - powR (retention q) (t + 1))
      * absR (reflCoeff zL zR * (x0 - A)) :=
    Rat.mul_nonneg (by grind) h2
  grind

/-! ## Alternating mode attainment -/

/-- The attained periodic orbit state for an alternating
stream of amplitude `A`.
-/
@[expose] def altOrbit (q A : Rat) (t : Nat) : Rat :=
  -energyAtten q * altSign t * A

theorem altOrbit_step {q : Rat} (hq : 0 ≤ q)
    (A : Rat) (t : Nat) :
    stepLayer q (altOrbit q A t) (altSign t * A)
      = altOrbit q A (t + 1) := by
  simp only [altOrbit, altSign_succ, stepLayer,
    energyAtten]
  have h1 : (1 + q) ≠ 0 := one_add_q_ne hq
  have h2 : (1 + 2 * q) ≠ 0 := by grind
  grind

theorem evolve_alt_orbit {q : Rat} (hq : 0 ≤ q)
    (A : Rat) (t : Nat) :
    evolve q (fun s => altSign s * A)
        (altOrbit q A 0) t
      = altOrbit q A t := by
  induction t with
  | zero => simp only [evolve_zero]
  | succ k ih =>
    rw [evolve_succ, ih]
    exact altOrbit_step hq A k

theorem evolve_alt_general {q : Rat} (hq : 0 ≤ q)
    (A x0 : Rat) (t : Nat) :
    evolve q (fun s => altSign s * A) x0 t
      = altOrbit q A t
        + powR (retention q) t * (x0 - altOrbit q A 0) := by
  have h1 := evolve_sub_same_stream hq
    (fun s => altSign s * A) x0 (altOrbit q A 0) t
  rw [evolve_alt_orbit hq] at h1
  grind

theorem alt_reflected_orbit {zL zR q : Rat}
    (hq : 0 ≤ q) (A : Rat) (t : Nat) :
    reflected zL zR q (fun s => altSign s * A)
        (altOrbit q A 0) t
      = energyAtten q
        * (reflCoeff zL zR * (altSign t * A)) := by
  simp only [reflected]
  rw [evolve_alt_orbit hq]
  simp only [altOrbit, altSign_succ]
  grind

theorem alt_reflected_abs {zL zR q : Rat}
    (hq : 0 ≤ q) (A : Rat) (t : Nat) :
    absR (reflected zL zR q (fun s => altSign s * A)
        (altOrbit q A 0) t)
      = energyAtten q * absR (reflCoeff zL zR * A) := by
  rw [alt_reflected_orbit hq, absR_mul,
    absR_of_nonneg
      (by have h := energyAtten_pos hq; grind)]
  have e1 : reflCoeff zL zR * (altSign t * A)
      = altSign t * (reflCoeff zL zR * A) := by grind
  rw [e1, absR_mul, altSign_abs]
  grind

theorem alt_reflected_abs_lt_sharp {zL zR q : Rat}
    (hq : 0 < q) {A : Rat}
    (hA : reflCoeff zL zR * A ≠ 0) (t : Nat) :
    absR (reflected zL zR q (fun s => altSign s * A)
        (altOrbit q A 0) t)
      < absR (reflCoeff zL zR * A) := by
  rw [alt_reflected_abs (by grind)]
  have h1 : 0 < (1 - energyAtten q)
      * absR (reflCoeff zL zR * A) :=
    Rat.mul_pos (by
      have h := energyAtten_lt_one hq; grind)
      (absR_pos_of_ne hA)
  grind

/-! ## Main declarations -/

theorem peak_reflection_attenuation :
    ∀ {zL zR q : Rat} (_hq : 0 ≤ q) (A : Rat)
      (t : Nat),
      evolve q (spike A) 0 (t + 1)
          = atten q * powR (retention q) t * A
        ∧ reflected zL zR q (spike A) 0 0
          = atten q * (reflCoeff zL zR * A)
        ∧ transmitted zL zR q (spike A) 0 0
          = atten q * (transCoeff zL zR * A)
        ∧ absR (reflected zL zR q (spike A) 0 t)
          = atten q * powR (retention q) t
            * absR (reflCoeff zL zR * A)
        ∧ absR (reflected zL zR q (spike A) 0 t)
          ≤ atten q * absR (reflCoeff zL zR * A)
        ∧ (0 < q → reflCoeff zL zR * A ≠ 0
          → absR (reflected zL zR q (spike A) 0 t)
            < absR (reflCoeff zL zR * A)) := by
  intro zL zR q hq A t
  exact ⟨evolve_spike hq A t,
    reflected_spike_peak hq A,
    transmitted_spike_peak hq A,
    reflected_spike_abs hq A t,
    reflected_spike_abs_le_peak hq A t,
    fun hq' hA => reflected_spike_abs_lt_sharp hq' hA t⟩

theorem train_amplitude_sum_preserved :
    ∀ {zL zR q : Rat} (_hq : 0 ≤ q) (A : Rat)
      (n : Nat),
      sumR (fun t => reflected zL zR q (spike A) 0 t) n
          = reflCoeff zL zR * A
            * (1 - powR (retention q) n)
        ∧ sumR (fun t => transmitted zL zR q
              (spike A) 0 t) n
          = transCoeff zL zR * A
            * (1 - powR (retention q) n)
        ∧ absR (sumR (fun t => reflected zL zR q
              (spike A) 0 t) n)
          ≤ absR (reflCoeff zL zR * A) := by
  intro zL zR q hq A n
  exact ⟨reflected_train_sum hq A n,
    transmitted_train_sum hq A n,
    reflected_train_sum_abs_le hq A n⟩

theorem reflected_energy_attenuation :
    ∀ {zL zR q : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (_hq : 0 ≤ q) (A : Rat) (n : Nat),
      sumR (fun t => reflected zL zR q (spike A) 0 t
              * reflected zL zR q (spike A) 0 t / zL
            + transmitted zL zR q (spike A) 0 t
                * transmitted zL zR q (spike A) 0 t
                / zR) n
          = energyAtten q * (A * A / zL)
            * (1 - powR (retention q * retention q) n)
        ∧ sumR (fun t => reflected zL zR q (spike A) 0 t
              * reflected zL zR q (spike A) 0 t / zL) n
          = energyAtten q * reflFrac zL zR
            * (A * A / zL)
            * (1 - powR (retention q * retention q) n)
        ∧ sumR (fun t => reflected zL zR q (spike A) 0 t
              * reflected zL zR q (spike A) 0 t / zL
            + transmitted zL zR q (spike A) 0 t
                * transmitted zL zR q (spike A) 0 t
                / zR) n
          ≤ energyAtten q * (A * A / zL) := by
  intro zL zR q hL hR hq A n
  exact ⟨spike_train_energy hL hR hq A n,
    spike_reflected_energy hL hR hq A n,
    spike_train_energy_le hL hR hq A n⟩

theorem steady_mode_attained :
    ∀ {zL zR q : Rat} (_hq : 0 ≤ q) (A x0 : Rat)
      (t : Nat),
      stepLayer q A A = A
        ∧ evolve q (fun _ => A) A t = A
        ∧ evolve q (fun _ => A) x0 t
          = A + powR (retention q) t * (x0 - A)
        ∧ evolve q (fun _ => A) 0 t
          = (1 - powR (retention q) t) * A
        ∧ reflected zL zR q (fun _ => A) x0 t
            - reflCoeff zL zR * A
          = reflCoeff zL zR
            * powR (retention q) (t + 1) * (x0 - A)
        ∧ (0 < q
          → absR (reflected zL zR q (fun _ => A) x0 t
              - reflCoeff zL zR * A)
            ≤ q / (q + (t + 1 : Nat))
              * absR (reflCoeff zL zR * (x0 - A))) := by
  intro zL zR q hq A x0 t
  exact ⟨stepLayer_fixed hq A,
    evolve_const_fixed hq A t,
    evolve_const hq A x0 t,
    evolve_const_zero_start hq A t,
    steady_reflected_error hq A x0 t,
    fun hq' => steady_error_abs_le hq' A x0 t⟩

theorem oscillatory_mode_attenuated :
    ∀ {zL zR q : Rat} (_hq : 0 ≤ q) (A x0 : Rat)
      (t : Nat),
      evolve q (fun s => altSign s * A)
            (altOrbit q A 0) t
          = altOrbit q A t
        ∧ evolve q (fun s => altSign s * A) x0 t
          = altOrbit q A t
            + powR (retention q) t
              * (x0 - altOrbit q A 0)
        ∧ reflected zL zR q (fun s => altSign s * A)
              (altOrbit q A 0) t
          = energyAtten q
            * (reflCoeff zL zR * (altSign t * A))
        ∧ absR (reflected zL zR q
              (fun s => altSign s * A)
              (altOrbit q A 0) t)
          = energyAtten q
            * absR (reflCoeff zL zR * A)
        ∧ (0 < q → reflCoeff zL zR * A ≠ 0
          → absR (reflected zL zR q
                (fun s => altSign s * A)
                (altOrbit q A 0) t)
            < absR (reflCoeff zL zR * A)) := by
  intro zL zR q hq A x0 t
  exact ⟨evolve_alt_orbit hq A t,
    evolve_alt_general hq A x0 t,
    alt_reflected_orbit hq A t,
    alt_reflected_abs hq A t,
    fun hq' hA => alt_reflected_abs_lt_sharp hq' hA t⟩

end

end LeanPool.InterfaceWidthEvolution
