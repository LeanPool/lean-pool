/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CoupledWaveReflection.Interface

/-! # Attainment: explicit evolved states
The BounceInterface coefficients are attained by the evolution. A steady two-sided
stream is a fixed point of the coupled step carrying exactly the interface
outgoing amplitudes. An incident spike starting `n` sites from the interface
is iterated through the coupled evolution: it arrives after exactly `n` steps,
and after `n + 1 + k` steps the evolved state is a reflected spike of
amplitude `reflCoeff zL zR * A` at left site `k` together with a transmitted
spike of amplitude `transCoeff zL zR * A` at right site `k`, with no other
signal anywhere. A general incident profile attains the same ratios site by
site. Candidate model only.
Kai wrote most Lean proofs. Joe Bolle led the research, design, and review.
-/

namespace LeanPool.CoupledWaveReflection

public section

/-! ## Steady stream attainment -/
theorem step_steadyState {zL zR : Rat}
    (_h : zL + zR ≠ 0) (a d : Rat) : step zL zR (steadyState zL zR a d)
      = steadyState zL zR a d := by
  apply WaveState.ext_fields <;> intro i
  · rfl
  · cases i with
    | zero => rfl
    | succ i => rfl
  · cases i with
    | zero => rfl
    | succ i => rfl
  · rfl

theorem evolve_steadyState {zL zR : Rat}
    (h : zL + zR ≠ 0) (a d : Rat) : ∀ t : Nat,
      evolve zL zR t (steadyState zL zR a d) = steadyState zL zR a d := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve_succ, ih, step_steadyState h]

theorem steady_pressure {zL zR : Rat}
    (h : zL + zR ≠ 0) (a d : Rat) (i j : Nat) :
    pressureL (steadyState zL zR a d) i
      = pressureR (steadyState zL zR a d) j := by
  simp only [pressureL, pressureR, steadyState]
  have := out_pressure_match h a d
  grind

theorem steady_velocity {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d : Rat) (i j : Nat) :
    velocityL zL (steadyState zL zR a d) i
      = velocityR zR (steadyState zL zR a d) j := by
  simp only [velocityL, velocityR, steadyState]
  exact out_velocity_match hL hR a d

theorem steady_flux {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (a d : Rat) (i j : Nat) :
    fluxL zL (steadyState zL zR a d) i
      = fluxR zR (steadyState zL zR a d) j := by
  simp only [fluxL, fluxR, steadyState]
  exact scattering_flux hL hR a d

/-! ## Spike packet attainment -/
/-- Reflected plus transmitted spikes, nothing else:
left-going spike `B` at left site `k`, right-going spike `C` at right site
`k`.
-/
@[expose] def reflectedState (B C : Rat) (k : Nat) : WaveState where
  lr := fun _ => 0
  ll := deltaAt B k
  rr := deltaAt C k
  rl := fun _ => 0

theorem step_spike_succ {zL zR : Rat}
    (_h : zL + zR ≠ 0) (A : Rat) (n : Nat) :
    step zL zR (spikeState A (n + 1)) = spikeState A n := by
  apply WaveState.ext_fields <;> intro i
  · rw [step_lr]
    by_cases hi : i = n
    · subst hi; simp only [spikeState, deltaAt]
    · have h1 : i + 1 ≠ n + 1 := by omega
      simp only [spikeState, deltaAt, hi, h1]
  · cases i with
    | zero =>
      rw [step_ll_zero]
      have h1 : (spikeState A (n + 1)).lr 0 = 0 := by
        simp only [spikeState, deltaAt]; grind
      rw [h1]
      simp only [spikeState, outL]; grind
    | succ i => rfl
  · cases i with
    | zero =>
      rw [step_rr_zero]
      have h1 : (spikeState A (n + 1)).lr 0 = 0 := by
        simp only [spikeState, deltaAt]; grind
      rw [h1]
      simp only [spikeState, outR]; grind
    | succ i => rfl
  · rfl

theorem step_spike_zero {zL zR : Rat}
    (h : zL + zR ≠ 0) (A : Rat) : step zL zR (spikeState A 0)
      = reflectedState (reflCoeff zL zR * A)
          (transCoeff zL zR * A) 0 := by
  apply WaveState.ext_fields <;> intro i
  · rw [step_lr]
    simp only [spikeState, reflectedState, deltaAt]; grind
  · cases i with
    | zero =>
      rw [step_ll_zero]
      have h1 : (spikeState A 0).lr 0 = A := by
        simp only [spikeState, deltaAt]; grind
      rw [h1]
      simp only [spikeState, reflectedState, deltaAt]
      exact outL_one_sided h A
    | succ i =>
      rw [step_ll_succ]
      simp only [spikeState, reflectedState, deltaAt]; grind
  · cases i with
    | zero =>
      rw [step_rr_zero]
      have h1 : (spikeState A 0).lr 0 = A := by
        simp only [spikeState, deltaAt]; grind
      rw [h1]
      simp only [spikeState, reflectedState, deltaAt]
      exact outR_one_sided h A
    | succ i =>
      rw [step_rr_succ]
      simp only [spikeState, reflectedState, deltaAt]; grind
  · rfl

theorem step_reflectedState {zL zR : Rat}
    (_h : zL + zR ≠ 0) (B C : Rat) (k : Nat) :
    step zL zR (reflectedState B C k) = reflectedState B C (k + 1) := by
  apply WaveState.ext_fields <;> intro i
  · rfl
  · cases i with
    | zero =>
      rw [step_ll_zero]
      simp only [reflectedState, deltaAt, outL]; grind
    | succ i =>
      rw [step_ll_succ]
      by_cases hi : i = k
      · subst hi; simp only [reflectedState, deltaAt]
      · have h1 : i + 1 ≠ k + 1 := by omega
        simp only [reflectedState, deltaAt, hi, h1]
  · cases i with
    | zero =>
      rw [step_rr_zero]
      simp only [reflectedState, deltaAt, outR]; grind
    | succ i =>
      rw [step_rr_succ]
      by_cases hi : i = k
      · subst hi; simp only [reflectedState, deltaAt]
      · have h1 : i + 1 ≠ k + 1 := by omega
        simp only [reflectedState, deltaAt, hi, h1]
  · rfl

/-- Before arrival the spike simply translates toward the
interface, one site per step, with no outgoing signal. Induction on the
starting distance.
-/
theorem evolve_spike_before {zL zR : Rat}
    (h : zL + zR ≠ 0) (A : Rat) : ∀ n t : Nat, t ≤ n →
      evolve zL zR t (spikeState A n) = spikeState A (n - t) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have : t = 0 := by omega
    subst this; rfl
  | succ n ih =>
    intro t ht
    cases t with
    | zero => simp [evolve_zero]
    | succ t =>
      have h1 : evolve zL zR (t + 1) (spikeState A (n + 1)) = evolve zL zR t
              (step zL zR (spikeState A (n + 1))) := by
        have h2 := evolve_add zL zR (spikeState A (n + 1))
          1 t
        simp only [evolve_one] at h2
        rw [show 1 + t = t + 1 by omega] at h2
        exact h2
      rw [h1, step_spike_succ h, ih t (by omega)]
      congr 1
      omega

theorem evolve_reflectedState {zL zR : Rat}
    (h : zL + zR ≠ 0) (B C : Rat) : ∀ k : Nat,
      evolve zL zR k (reflectedState B C 0) = reflectedState B C k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [evolve_succ, ih, step_reflectedState h]

/-- The attained scattering state: after `n + 1 + k` steps
the incident spike has become exactly the reflected and transmitted spikes at
site `k` on each side.
-/
theorem evolve_spike_after {zL zR : Rat}
    (h : zL + zR ≠ 0) (A : Rat) (n k : Nat) :
    evolve zL zR (n + 1 + k) (spikeState A n)
      = reflectedState (reflCoeff zL zR * A)
          (transCoeff zL zR * A) k := by
  have h1 : evolve zL zR (n + 1 + k) (spikeState A n) = evolve zL zR k
          (evolve zL zR (n + 1) (spikeState A n)) :=
    evolve_add zL zR _ (n + 1) k
  have h2 : evolve zL zR (n + 1) (spikeState A n)
      = reflectedState (reflCoeff zL zR * A)
          (transCoeff zL zR * A) 0 := by
    rw [evolve_succ, evolve_spike_before h A n n (by omega)]
    simp only [Nat.sub_self]
    exact step_spike_zero h A
  rw [h1, h2, evolve_reflectedState h]

theorem spike_arrival_exact {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) {A : Rat} (hA : A ≠ 0)
    (n : Nat) : (∀ t, t ≤ n → (∀ i, (evolve zL zR t (spikeState A n)).ll i = 0)
          ∧ ∀ j, (evolve zL zR t (spikeState A n)).rr j = 0)
      ∧ (evolve zL zR (n + 1) (spikeState A n)).rr 0 = transCoeff zL zR * A
      ∧ (evolve zL zR (n + 1) (spikeState A n)).rr 0 ≠ 0
      ∧ (evolve zL zR (n + 1) (spikeState A n)).ll 0 = reflCoeff zL zR * A := by
  have h : zL + zR ≠ 0 := by grind
  have hafter := evolve_spike_after h A n 0
  simp only [Nat.add_zero] at hafter
  refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
  · rw [evolve_spike_before h A n t ht]
    exact ⟨fun i => rfl, fun j => rfl⟩
  · rw [hafter]; simp only [reflectedState, deltaAt]; grind
  · rw [hafter]
    simp only [reflectedState, deltaAt]
    have ht := (transCoeff_bounds hL hR).1
    intro hzero
    cases Rat.mul_eq_zero.mp hzero with
    | inl h1 => grind
    | inr h1 => exact hA h1
  · rw [hafter]; simp only [reflectedState, deltaAt]; grind

/-- General incident profile: the outgoing amplitude at
site `i` after `m + 1 + i` steps is the reflection coefficient times the
profile value that started at site `m`, and likewise for transmission. Every
-/
theorem packet_profile_attained {zL zR : Rat}
    (h : zL + zR ≠ 0) (f : Nat → Rat) (m i : Nat) :
    (evolve zL zR (m + 1 + i) (packetState f)).ll i = reflCoeff zL zR * f m
      ∧ (evolve zL zR (m + 1 + i) (packetState f)).rr i
          = transCoeff zL zR * f m := by
  rw [evolve_ll_outgoing, evolve_rr_outgoing]
  constructor
  · have h1 : (packetState f).lr m = f m := rfl
    have h2 : (packetState f).rl m = 0 := rfl
    rw [h1, h2]
    exact outL_one_sided h _
  · have h1 : (packetState f).lr m = f m := rfl
    have h2 : (packetState f).rl m = 0 := rfl
    rw [h1, h2]
    exact outR_one_sided h _

theorem matched_packet_transparent {z : Rat}
    (hz : 0 < z) (A : Rat) (n k : Nat) :
    evolve z z (n + 1 + k) (spikeState A n) = reflectedState 0 A k := by
  have h : z + z ≠ 0 := by grind
  rw [evolve_spike_after h]
  have h1 : reflCoeff z z = 0 := (reflCoeff_eq_zero_iff hz hz).mpr rfl
  have h2 : transCoeff z z = 1 := (transCoeff_eq_one_iff hz hz).mpr rfl
  rw [h1, h2]
  simp

/-! ## Packet energy before and after -/
theorem segSum_zero_of_forall {f : Nat → Rat} :
    ∀ n : Nat, (∀ i, i < n → f i = 0) → segSum f n = 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hf
    rw [segSum_succ, ih (fun i hi => hf i (by omega)), hf n (by omega)]
    grind

theorem segEnergy_spike {zL zR : Rat} (A : Rat) (n : Nat) :
    segEnergy zL zR (spikeState A n) (n + 1) = A * A / zL := by
  simp only [segEnergy, segSum_succ]
  have hleft : segSum (densityL zL (spikeState A n)) n = 0 := by
    apply segSum_zero_of_forall
    intro i hi
    simp only [densityL, spikeState, deltaAt, ite_eq_right (show i ≠ n by omega)]; grind
  have hright : segSum (densityR zR (spikeState A n)) n = 0 := by
    apply segSum_zero_of_forall
    intro j _
    simp only [densityR, spikeState]; grind
  rw [hleft, hright]
  simp only [densityL, densityR, spikeState, deltaAt]; grind

theorem segEnergy_reflected {zL zR : Rat}
    (B C : Rat) (k : Nat) : segEnergy zL zR (reflectedState B C k) (k + 1)
      = B * B / zL + C * C / zR := by
  simp only [segEnergy, segSum_succ]
  have hleft : segSum (densityL zL (reflectedState B C k)) k = 0 := by
    apply segSum_zero_of_forall
    intro i hi
    simp only [densityL, reflectedState, deltaAt, ite_eq_right (show i ≠ k by omega)]; grind
  have hright : segSum (densityR zR (reflectedState B C k)) k = 0 := by
    apply segSum_zero_of_forall
    intro j hj
    simp only [densityR, reflectedState, deltaAt, ite_eq_right (show j ≠ k by omega)]; grind
  rw [hleft, hright]
  simp only [densityL, densityR, reflectedState, deltaAt]; grind

/-- Packet energy is conserved through the scattering:
the attained reflected plus transmitted spike energy equals the incident spike
energy, in segments containing each.
-/
theorem packet_energy_conserved {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (A : Rat) (n k : Nat) : segEnergy zL zR
        (evolve zL zR (n + 1 + k) (spikeState A n)) (k + 1)
      = segEnergy zL zR (spikeState A n) (n + 1) := by
  have h : zL + zR ≠ 0 := by grind
  rw [evolve_spike_after h, segEnergy_reflected, segEnergy_spike]
  have hfp := flux_partition hL hR A
  rw [outL_one_sided h, outR_one_sided h] at hfp
  exact hfp

/-! ## Main declarations: attainment -/
/-- Main: steady-mode attainment. The steady two-sided
stream is a fixed point of the coupled evolution, pressure and velocity agree
-/
theorem steady_mode_attained : ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (a d : Rat) (t i j : Nat), step zL zR (steadyState zL zR a d)
          = steadyState zL zR a d ∧ evolve zL zR t (steadyState zL zR a d)
            = steadyState zL zR a d ∧ pressureL (steadyState zL zR a d) i
            = pressureR (steadyState zL zR a d) j
        ∧ velocityL zL (steadyState zL zR a d) i
            = velocityR zR (steadyState zL zR a d) j
        ∧ fluxL zL (steadyState zL zR a d) i
            = fluxR zR (steadyState zL zR a d) j
        ∧ (steadyState zL zR a 0).ll 0 = reflCoeff zL zR * a
        ∧ (steadyState zL zR a 0).rr 0 = transCoeff zL zR * a := by
  intro zL zR hL hR a d t i j
  have h : zL + zR ≠ 0 := by grind
  refine ⟨step_steadyState h a d, evolve_steadyState h a d t,
    steady_pressure h a d i j, steady_velocity hL hR a d i j,
    steady_flux hL hR a d i j, ?_, ?_⟩
  · show outL zL zR a 0 = reflCoeff zL zR * a
    exact outL_one_sided h a
  · show outR zL zR a 0 = transCoeff zL zR * a
    exact outR_one_sided h a

/-- Main: packet reflection and transmission attained by
explicit evolved states. The spike translates without outgoing signal until
-/
theorem packet_reflection_attained :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (A : Rat) (n k : Nat), (∀ t, t ≤ n → evolve zL zR t (spikeState A n)
            = spikeState A (n - t)) ∧ evolve zL zR (n + 1 + k) (spikeState A n)
            = reflectedState (reflCoeff zL zR * A)
                (transCoeff zL zR * A) k ∧ (∀ f : Nat → Rat, ∀ m i : Nat,
            (evolve zL zR (m + 1 + i) (packetState f)).ll i
                = reflCoeff zL zR * f m ∧ (evolve zL zR (m + 1 + i)
                    (packetState f)).rr i = transCoeff zL zR * f m)
        ∧ segEnergy zL zR
              (evolve zL zR (n + 1 + k) (spikeState A n))
              (k + 1) = segEnergy zL zR (spikeState A n) (n + 1) ∧ (A ≠ 0 →
            (evolve zL zR (n + 1) (spikeState A n)).rr 0
              ≠ 0) := by
  intro zL zR hL hR A n k
  have h : zL + zR ≠ 0 := by grind
  exact ⟨fun t ht => evolve_spike_before h A n t ht,
    evolve_spike_after h A n k, fun f m i => packet_profile_attained h f m i,
    packet_energy_conserved hL hR A n k,
    fun hA => (spike_arrival_exact hL hR hA n).2.2.1⟩

end

end LeanPool.CoupledWaveReflection
