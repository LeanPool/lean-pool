/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ColdFrontEvolution.Basic

/-!
# Cold-front attainment by specialization

Every dynamical statement here is the corresponding
`CoupledWaveReflection` result at `zL = 1`, `zR = c * q`:
matching, propagation, reversibility, segment balance,
packet and steady-state attainment are reused, not
re-proved. The one additional corollary is the
prescribed dense-side amplitude attaining a target
outgoing light amplitude, from the shared two-sided map.
-/

namespace LeanPool.ColdFrontEvolution

public section

open LeanPool.CoupledWaveReflection

private theorem scatteringInvolution {z : Rat} (denominator : 1 + z ≠ 0) (a d : Rat) :
    outL 1 z (outL 1 z a d) (outR 1 z a d) = a
    ∧ outR 1 z (outL 1 z a d) (outR 1 z a d) = d := by
  unfold outL outR
  constructor <;> grind

private theorem frontInvStep_step {z : Rat} (denominator : 1 + z ≠ 0) (s : WaveState) :
    invStep 1 z (step 1 z s) = s := by
  have h := scatteringInvolution denominator (s.lr 0) (s.rl 0)
  apply WaveState.ext_fields <;> intro i
  · cases i with
    | zero => simpa only [invStep_lr_zero, step_ll_zero, step_rr_zero] using h.1
    | succ i => rfl
  · rfl
  · rfl
  · cases i with
    | zero => simpa only [invStep_rl_zero, step_ll_zero, step_rr_zero] using h.2
    | succ i => rfl

private theorem frontStep_invStep {z : Rat} (denominator : 1 + z ≠ 0) (s : WaveState) :
    step 1 z (invStep 1 z s) = s := by
  have h := scatteringInvolution denominator (s.ll 0) (s.rr 0)
  apply WaveState.ext_fields <;> intro i
  · rfl
  · cases i with
    | zero => simpa only [step_ll_zero, invStep_lr_zero, invStep_rl_zero] using h.1
    | succ i => rfl
  · cases i with
    | zero => simpa only [step_rr_zero, invStep_lr_zero, invStep_rl_zero] using h.2
    | succ i => rfl
  · rfl

private theorem frontInvEvolve_evolve {z : Rat} (denominator : 1 + z ≠ 0)
    (s : WaveState) (t : Nat) : invEvolve 1 z t (evolve 1 z t s) = s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have oneFirst : evolve 1 z (t + 1) s = evolve 1 z t (step 1 z s) := by
      rw [Nat.add_comm t 1, evolve_add, evolve_one]
    rw [oneFirst]
    change invStep 1 z (invEvolve 1 z t (evolve 1 z t (step 1 z s))) = s
    rw [ih, frontInvStep_step denominator]

/-- **Main: linearity and reversibility**, specialized. -/
theorem front_evolution_linear_reversible :
    ∀ {c q : Rat}, 1 + c * q ≠ 0 →
      ∀ (s u : LeanPool.CoupledWaveReflection.WaveState)
        (k : Rat) (t : Nat),
      frontEvolve c q t
          (LeanPool.CoupledWaveReflection.addState s u)
        = LeanPool.CoupledWaveReflection.addState
            (frontEvolve c q t s) (frontEvolve c q t u)
        ∧ frontEvolve c q t
            (LeanPool.CoupledWaveReflection.scaleState k s)
          = LeanPool.CoupledWaveReflection.scaleState k
              (frontEvolve c q t s)
        ∧ frontEvolve c q t
            LeanPool.CoupledWaveReflection.zeroState
          = LeanPool.CoupledWaveReflection.zeroState
        ∧ LeanPool.CoupledWaveReflection.invStep 1 (c * q)
            (frontStep c q s) = s
        ∧ frontStep c q
            (LeanPool.CoupledWaveReflection.invStep 1 (c * q) s)
          = s
        ∧ frontInvEvolve c q t (frontEvolve c q t s) = s := by
  intro c q denominator s u k t
  unfold frontEvolve frontStep frontInvEvolve
  exact ⟨evolve_addState denominator s u t, evolve_scaleState denominator k s t,
    evolve_zeroState denominator t, frontInvStep_step denominator s,
    frontStep_invStep denominator s, frontInvEvolve_evolve denominator s t⟩

/-- **Main: finite propagation and exact outgoing
fields**, specialized. No outgoing signal before
arrival. -/
theorem front_finite_propagation :
    ∀ (c q : Rat)
      (s : LeanPool.CoupledWaveReflection.WaveState) {N : Nat},
      LeanPool.CoupledWaveReflection.BoundedSupport s N →
      ∀ t : Nat,
      LeanPool.CoupledWaveReflection.BoundedSupport
          (frontEvolve c q t s) (N + t)
        ∧ (∀ i, (frontEvolve c q t s).lr i = s.lr (i + t))
        ∧ (∀ j, (frontEvolve c q t s).rl j = s.rl (j + t))
        ∧ (∀ m i, (frontEvolve c q (m + 1 + i) s).ll i
            = frontOutLight c q (s.lr m) (s.rl m))
        ∧ (∀ m j, (frontEvolve c q (m + 1 + j) s).rr j
            = frontOutDense c q (s.lr m) (s.rl m))
        ∧ ((∀ i, i < t → s.lr i = 0)
            → (∀ i, i < t → s.rl i = 0)
            → (∀ i, s.ll i = 0) → (∀ i, s.rr i = 0)
            → (∀ i, (frontEvolve c q t s).ll i = 0)
              ∧ ∀ j, (frontEvolve c q t s).rr j = 0) := by
  intro c q s N hN t
  unfold frontEvolve frontOutLight frontOutDense
  exact LeanPool.CoupledWaveReflection.finite_propagation_arrival
    s hN t

private theorem shiftedEnergy (z : Rat) (incoming outgoing : Nat → Rat)
    (boundary : Rat) (n : Nat) :
    segSum (fun i => ((incoming (i + 1)) ^ 2 +
      (match i with | 0 => boundary | j + 1 => outgoing j) ^ 2) / z) (n + 1) -
      segSum (fun i => ((incoming i) ^ 2 + (outgoing i) ^ 2) / z) (n + 1) =
    (incoming (n + 1)) ^ 2 / z - (outgoing n) ^ 2 / z +
      boundary ^ 2 / z - (incoming 0) ^ 2 / z := by
  simp only [add_div, segSum_add]
  rw [segSum_shift (fun i => (incoming i) ^ 2 / z)]
  have outgoingSum :
      segSum (fun i => (match i with | 0 => boundary | j + 1 => outgoing j) ^ 2 / z)
        (n + 1) = boundary ^ 2 / z + segSum (fun j => (outgoing j) ^ 2 / z) n := by
    rw [← segSum_cons (boundary ^ 2 / z) (fun j => (outgoing j) ^ 2 / z) n]
    congr 1
    funext i
    cases i <;> rfl
  rw [outgoingSum, segSum_succ (fun i => (incoming i) ^ 2 / z) (n + 1),
    segSum_succ (fun i => (outgoing i) ^ 2 / z) n]
  grind

/-- The algebraic segment balance holds whenever
the dense-side impedance and the scattering denominator are nonzero. -/
theorem frontSegmentEnergy_step {c q : Rat}
    (impedance : c * q ≠ 0) (denominator : 1 + c * q ≠ 0) (s : WaveState) (n : Nat) :
    segEnergy 1 (c * q) (frontStep c q s) (n + 1) - segEnergy 1 (c * q) s (n + 1) =
      (s.lr (n + 1)) ^ 2 - (s.ll n) ^ 2 +
        ((s.rl (n + 1)) ^ 2 - (s.rr n) ^ 2) / (c * q) := by
  have left := shiftedEnergy 1 s.lr s.ll (outL 1 (c * q) (s.lr 0) (s.rl 0)) n
  have right := shiftedEnergy (c * q) s.rl s.rr (outR 1 (c * q) (s.lr 0) (s.rl 0)) n
  have scatter :
      outL 1 (c * q) (s.lr 0) (s.rl 0) ^ 2 +
        outR 1 (c * q) (s.lr 0) (s.rl 0) ^ 2 / (c * q) =
      (s.lr 0) ^ 2 + (s.rl 0) ^ 2 / (c * q) := by
    unfold outL outR
    grind
  unfold frontStep segEnergy densityL densityR
  have rightDensity : ∀ (u : WaveState) i, (u.rr i * u.rr i + u.rl i * u.rl i) =
      (u.rl i * u.rl i + u.rr i * u.rr i) := fun _ _ => add_comm _ _
  simp only [rightDensity]
  simp only [pow_two] at left right scatter ⊢
  change
    (segSum (fun i => (s.lr (i + 1) * s.lr (i + 1) +
      (match i with | 0 => outL 1 (c * q) (s.lr 0) (s.rl 0) | j + 1 => s.ll j) *
      (match i with | 0 => outL 1 (c * q) (s.lr 0) (s.rl 0) | j + 1 => s.ll j)) / 1) (n + 1) +
    segSum (fun i => (s.rl (i + 1) * s.rl (i + 1) +
      (match i with | 0 => outR 1 (c * q) (s.lr 0) (s.rl 0) | j + 1 => s.rr j) *
      (match i with | 0 => outR 1 (c * q) (s.lr 0) (s.rl 0) | j + 1 => s.rr j)) / (c * q))
      (n + 1)) -
    (segSum (fun i => (s.lr i * s.lr i + s.ll i * s.ll i) / 1) (n + 1) +
      segSum (fun i => (s.rl i * s.rl i + s.rr i * s.rr i) / (c * q)) (n + 1)) = _
  grind

/-- **Main: segment energy balance**, specialized; the
interface contributes nothing. -/
theorem front_segment_energy_balance :
    ∀ {c q : Rat}, c * q ≠ 0 → 1 + c * q ≠ 0 →
      ∀ (s : LeanPool.CoupledWaveReflection.WaveState)
        (n : Nat),
      LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
          (frontStep c q s) (n + 1)
        - LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
            s (n + 1)
      = (s.lr (n + 1) * s.lr (n + 1)) / 1
          + (s.rl (n + 1) * s.rl (n + 1)) / (c * q)
          - (s.ll n * s.ll n) / 1
          - (s.rr n * s.rr n) / (c * q)
        ∧ (0 < c * q → 0 ≤ LeanPool.CoupledWaveReflection.segEnergy
            1 (c * q) s n
        ∧ (∀ {N : Nat},
            LeanPool.CoupledWaveReflection.BoundedSupport s N →
            ∀ t : Nat, N + t ≤ n →
            LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
                (frontEvolve c q t s) (n + 1)
              = LeanPool.CoupledWaveReflection.segEnergy
                  1 (c * q) s (n + 1))
        ∧ (∀ {N : Nat},
            LeanPool.CoupledWaveReflection.BoundedSupport s N →
            ∀ k : Nat,
            LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
                s (N + 1 + k)
              = LeanPool.CoupledWaveReflection.segEnergy
                  1 (c * q) s (N + 1))) := by
  intro c q impedance denominator s n
  refine ⟨?_, ?_⟩
  · have h := frontSegmentEnergy_step impedance denominator s n
    simp only [pow_two, div_one, sub_div] at h ⊢
    grind
  · intro positive
    unfold frontEvolve
    exact (LeanPool.CoupledWaveReflection.segment_energy_balance (by grind) positive s n).2

/-- **Main: unique pressure and velocity matching**,
specialized. -/
theorem front_interface_matching_unique :
    ∀ {c q : Rat}, 0 < c * q →
      ∀ (a d : Rat)
        (s : LeanPool.CoupledWaveReflection.WaveState),
      a + frontOutLight c q a d = frontOutDense c q a d + d
        ∧ (a - frontOutLight c q a d) / 1
            = (frontOutDense c q a d - d) / (c * q)
        ∧ (∀ b e : Rat, a + b = e + d →
            (a - b) / 1 = (e - d) / (c * q) →
            b = frontOutLight c q a d
              ∧ e = frontOutDense c q a d)
        ∧ s.lr 0 + (frontStep c q s).ll 0
            = (frontStep c q s).rr 0 + s.rl 0
        ∧ (s.lr 0 - (frontStep c q s).ll 0) / 1
            = ((frontStep c q s).rr 0 - s.rl 0) / (c * q) := by
  intro c q hz a d s
  unfold frontOutLight frontOutDense frontStep
  exact LeanPool.CoupledWaveReflection.interface_continuity_unique
    (by grind) hz a d s

private theorem frontPacket_after (c q A : Rat) (n k : Nat) :
    frontEvolve c q (n + 1 + k) (spikeState A n) =
      reflectedState (reflCoeff 1 (c * q) * A) (transCoeff 1 (c * q) * A) k := by
  unfold frontEvolve
  by_cases denominator : 1 + c * q ≠ 0
  · exact evolve_spike_after denominator A n k
  · have exceptional : c * q = -1 := by grind
    rw [exceptional]
    have reflectZero : reflCoeff 1 (-1) = 0 := by
      simp [reflCoeff, LeanPool.BounceInterface.reflect, LeanPool.BounceInterface.bounce]
    have transmitZero : transCoeff 1 (-1) = 0 := by
      simp [transCoeff, LeanPool.BounceInterface.transmit]
    rw [reflectZero, transmitZero, zero_mul]
    apply WaveState.ext_fields <;> intro i
    · rw [evolve_lr]
      simp [spikeState, reflectedState, deltaAt, show i + (n + 1 + k) ≠ n by omega]
    · by_cases past : n + 1 + k ≤ i
      · rw [evolve_ll_of_le _ _ _ past]
        simp [spikeState, reflectedState, deltaAt]
      · have time : n + 1 + k = (n + k - i) + 1 + i := by omega
        rw [time, evolve_ll_outgoing]
        simp [outL, reflectedState, deltaAt]
    · by_cases past : n + 1 + k ≤ i
      · rw [evolve_rr_of_le _ _ _ past]
        simp [spikeState, reflectedState, deltaAt]
      · have time : n + 1 + k = (n + k - i) + 1 + i := by omega
        rw [time, evolve_rr_outgoing]
        simp [outR, reflectedState, deltaAt]
    · rw [evolve_rl]
      rfl

private theorem frontPacket_energy {c q : Rat} (positive : 0 < c * q) (A : Rat) (n k : Nat) :
    let state := frontEvolve c q (n + 1 + k) (spikeState A n)
    (state.ll k) ^ 2 = reflCoeff 1 (c * q) ^ 2 * A ^ 2
      ∧ (state.rr k) ^ 2 / (c * q) =
          transCoeff 1 (c * q) ^ 2 / (c * q) * A ^ 2
      ∧ reflCoeff 1 (c * q) ^ 2 + transCoeff 1 (c * q) ^ 2 / (c * q) = 1
      ∧ ∀ N : Nat, k < N → segEnergy 1 (c * q) state N = A ^ 2 := by
  dsimp only
  rw [frontPacket_after]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [reflectedState, deltaAt]
    grind
  · simp only [reflectedState, deltaAt]
    grind
  · have partition := reflFrac_add_transFrac (zL := 1) (by grind) positive
    simp only [reflFrac, transFrac, reflCoeff, transCoeff, LeanPool.BounceInterface.reflectedEnergy,
      LeanPool.BounceInterface.transmittedEnergy, one_div] at partition ⊢
    grind
  · intro N covers
    have support : BoundedSupport
        (reflectedState (reflCoeff 1 (c * q) * A) (transCoeff 1 (c * q) * A) k) k := by
      intro i hi
      simp [reflectedState, deltaAt, ne_of_gt hi]
    have extent : N = k + 1 + (N - (k + 1)) := by omega
    have conservation := packet_energy_conserved (zL := 1) (by grind) positive A n k
    have packet := frontPacket_after c q A n k
    unfold frontEvolve at packet
    rw [packet, segEnergy_spike] at conservation
    conv_lhs => rw [extent]
    rw [segEnergy_stable support, conservation]
    grind

/-- **Main: packet attainment**, specialized, with the
evolved ratio identified. -/
theorem front_packet_reflection_attainment :
    ∀ (c q A : Rat) (n k : Nat),
      let state := frontEvolve c q (n + 1 + k) (LeanPool.CoupledWaveReflection.spikeState A n)
      state = LeanPool.CoupledWaveReflection.reflectedState
          (LeanPool.CoupledWaveReflection.reflCoeff 1 (c * q) * A)
          (LeanPool.CoupledWaveReflection.transCoeff 1 (c * q) * A) k
        ∧ evolvedRatio c q = LeanPool.BounceInterface.rFromZRatio (c * q)
        ∧ (0 < c * q →
          (∀ t, t ≤ n →
              frontEvolve c q t (LeanPool.CoupledWaveReflection.spikeState A n) =
                LeanPool.CoupledWaveReflection.spikeState A (n - t))
          ∧ (∀ f : Nat → Rat, ∀ m i : Nat,
              (frontEvolve c q (m + 1 + i) (LeanPool.CoupledWaveReflection.packetState f)).ll i =
                LeanPool.CoupledWaveReflection.reflCoeff 1 (c * q) * f m
              ∧ (frontEvolve c q (m + 1 + i) (LeanPool.CoupledWaveReflection.packetState f)).rr i =
                LeanPool.CoupledWaveReflection.transCoeff 1 (c * q) * f m)
          ∧ LeanPool.CoupledWaveReflection.segEnergy 1 (c * q) state (k + 1) =
              LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
                (LeanPool.CoupledWaveReflection.spikeState A n) (n + 1)
          ∧ (state.ll k) ^ 2 = LeanPool.CoupledWaveReflection.reflCoeff 1 (c * q) ^ 2 * A ^ 2
          ∧ (state.rr k) ^ 2 / (c * q) =
              LeanPool.CoupledWaveReflection.transCoeff 1 (c * q) ^ 2 / (c * q) * A ^ 2
          ∧ LeanPool.CoupledWaveReflection.reflCoeff 1 (c * q) ^ 2 +
              LeanPool.CoupledWaveReflection.transCoeff 1 (c * q) ^ 2 / (c * q) = 1
          ∧ ∀ N : Nat, k < N →
              LeanPool.CoupledWaveReflection.segEnergy 1 (c * q) state N = A ^ 2) := by
  intro c q A n k
  refine ⟨frontPacket_after c q A n k, evolvedRatio_eq c q, ?_⟩
  intro positive
  have h := packet_reflection_attained (zL := 1) (zR := c * q) (by grind) positive A n k
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, frontPacket_energy positive A n k⟩


/-- **Main: steady-stream attainment**, specialized. -/
theorem front_steady_stream_attainment :
    ∀ {c q : Rat}, 0 < c * q →
      ∀ (a d : Rat) (t i j : Nat),
      frontStep c q
          (LeanPool.CoupledWaveReflection.steadyState
            1 (c * q) a d)
        = LeanPool.CoupledWaveReflection.steadyState
            1 (c * q) a d
        ∧ frontEvolve c q t
            (LeanPool.CoupledWaveReflection.steadyState
              1 (c * q) a d)
          = LeanPool.CoupledWaveReflection.steadyState
              1 (c * q) a d
        ∧ LeanPool.CoupledWaveReflection.pressureL
            (LeanPool.CoupledWaveReflection.steadyState
              1 (c * q) a d) i
          = LeanPool.CoupledWaveReflection.pressureR
              (LeanPool.CoupledWaveReflection.steadyState
                1 (c * q) a d) j
        ∧ LeanPool.CoupledWaveReflection.velocityL 1
            (LeanPool.CoupledWaveReflection.steadyState
              1 (c * q) a d) i
          = LeanPool.CoupledWaveReflection.velocityR (c * q)
              (LeanPool.CoupledWaveReflection.steadyState
                1 (c * q) a d) j
        ∧ LeanPool.CoupledWaveReflection.fluxL 1
            (LeanPool.CoupledWaveReflection.steadyState
              1 (c * q) a d) i
          = LeanPool.CoupledWaveReflection.fluxR (c * q)
              (LeanPool.CoupledWaveReflection.steadyState
                1 (c * q) a d) j
        ∧ (LeanPool.CoupledWaveReflection.steadyState
            1 (c * q) a 0).ll 0
          = LeanPool.CoupledWaveReflection.reflCoeff
              1 (c * q) * a
        ∧ (LeanPool.CoupledWaveReflection.steadyState
            1 (c * q) a 0).rr 0
          = LeanPool.CoupledWaveReflection.transCoeff
              1 (c * q) * a := by
  intro c q hz a d t i j
  unfold frontStep frontEvolve
  exact LeanPool.CoupledWaveReflection.steady_mode_attained
    (by grind) hz a d t i j

/-- **Main: prescribed-target attainment.** The explicit
dense-side amplitude attains any prescribed outgoing
light target `Y`, as a steady stream; exact
cancellation `Y = 0` is included, so vanishing
reflection alone does not prove matching. This is the
additional corollary of the shared two-sided map. -/
theorem target_reflection_attainment :
    ∀ {c q : Rat}, 0 < c * q →
      ∀ (A Y : Rat), ∃ D : Rat,
      D = ((1 + c * q) * Y - (c * q - 1) * A) / 2
        ∧ frontOutLight c q A D = Y
        ∧ (∀ t : Nat,
            (frontEvolve c q t
              (LeanPool.CoupledWaveReflection.steadyState
                1 (c * q) A D)).ll 0 = Y)
        ∧ (Y = 0 → D = -(c * q - 1) * A / 2) := by
  intro c q hz A Y
  refine ⟨((1 + c * q) * Y - (c * q - 1) * A) / 2, rfl, ?_, ?_, ?_⟩
  · unfold frontOutLight
      LeanPool.CoupledWaveReflection.outL
    grind
  · intro t
    have h :=
      LeanPool.CoupledWaveReflection.steady_mode_attained
        (zL := 1) (zR := c * q) (by grind) hz A
        (((1 + c * q) * Y - (c * q - 1) * A) / 2) t 0 0
    unfold frontEvolve
    rw [h.2.1]
    unfold LeanPool.CoupledWaveReflection.steadyState
      LeanPool.CoupledWaveReflection.outL
    grind
  · intro hY
    rw [hY]; grind

/-- **Main: sign of the attained reflection** decided
by `c * q` against `1`. -/
theorem reflection_sign_attainment :
    ∀ {c q : Rat}, 0 < c * q →
      (0 < evolvedRatio c q ↔ 1 < c * q)
        ∧ (evolvedRatio c q < 0 ↔ c * q < 1)
        ∧ (evolvedRatio c q = 0 ↔ c * q = 1) := by
  intro c q hz
  rw [evolvedRatio_eq_refl]
  refine ⟨LeanPool.CoupledWaveReflection.reflCoeff_pos_iff
      (by grind) hz,
    LeanPool.CoupledWaveReflection.reflCoeff_neg_iff
      (by grind) hz, ?_⟩
  constructor
  · intro h
    exact ((LeanPool.CoupledWaveReflection.reflCoeff_eq_zero_iff
      (by grind) hz).mp h).symm
  · intro h
    exact (LeanPool.CoupledWaveReflection.reflCoeff_eq_zero_iff
      (by grind) hz).mpr h.symm

end

end LeanPool.ColdFrontEvolution
