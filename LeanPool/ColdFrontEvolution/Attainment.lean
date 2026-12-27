/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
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

/-- **Main: linearity and reversibility**, specialized. -/
theorem front_evolution_linear_reversible :
    ∀ {c q : Rat}, 0 < c → 0 < q →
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
  intro c q hc hq s u k t
  unfold frontEvolve frontStep frontInvEvolve
  exact LeanPool.CoupledWaveReflection.evolution_linear_reversible
    (by grind) (Rat.mul_pos hc hq) s u k t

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

/-- **Main: segment energy balance**, specialized; the
interface contributes nothing. -/
theorem front_segment_energy_balance :
    ∀ {c q : Rat}, 0 < c → 0 < q →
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
        ∧ 0 ≤ LeanPool.CoupledWaveReflection.segEnergy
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
                  1 (c * q) s (N + 1)) := by
  intro c q hc hq s n
  unfold frontStep frontEvolve
  exact LeanPool.CoupledWaveReflection.segment_energy_balance
    (by grind) (Rat.mul_pos hc hq) s n

/-- **Main: unique pressure and velocity matching**,
specialized. -/
theorem front_interface_matching_unique :
    ∀ {c q : Rat}, 0 < c → 0 < q →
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
  intro c q hc hq a d s
  unfold frontOutLight frontOutDense frontStep
  exact LeanPool.CoupledWaveReflection.interface_continuity_unique
    (by grind) (Rat.mul_pos hc hq) a d s

/-- **Main: packet attainment**, specialized, with the
evolved ratio identified. -/
theorem front_packet_reflection_attainment :
    ∀ {c q : Rat}, 0 < c → 0 < q →
      ∀ (A : Rat) (n k : Nat),
      (∀ t, t ≤ n →
          frontEvolve c q t
              (LeanPool.CoupledWaveReflection.spikeState A n)
            = LeanPool.CoupledWaveReflection.spikeState
                A (n - t))
        ∧ frontEvolve c q (n + 1 + k)
            (LeanPool.CoupledWaveReflection.spikeState A n)
          = LeanPool.CoupledWaveReflection.reflectedState
              (LeanPool.CoupledWaveReflection.reflCoeff
                1 (c * q) * A)
              (LeanPool.CoupledWaveReflection.transCoeff
                1 (c * q) * A) k
        ∧ (∀ f : Nat → Rat, ∀ m i : Nat,
            (frontEvolve c q (m + 1 + i)
                (LeanPool.CoupledWaveReflection.packetState
                  f)).ll i
              = LeanPool.CoupledWaveReflection.reflCoeff
                  1 (c * q) * f m
            ∧ (frontEvolve c q (m + 1 + i)
                (LeanPool.CoupledWaveReflection.packetState
                  f)).rr i
              = LeanPool.CoupledWaveReflection.transCoeff
                  1 (c * q) * f m)
        ∧ LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
            (frontEvolve c q (n + 1 + k)
              (LeanPool.CoupledWaveReflection.spikeState A n))
            (k + 1)
          = LeanPool.CoupledWaveReflection.segEnergy 1 (c * q)
              (LeanPool.CoupledWaveReflection.spikeState A n)
              (n + 1)
        ∧ evolvedRatio c q
            = LeanPool.BounceInterface.rFromZRatio (c * q) := by
  intro c q hc hq A n k
  have h :=
    LeanPool.CoupledWaveReflection.packet_reflection_attained
      (zL := 1) (zR := c * q) (by grind)
      (Rat.mul_pos hc hq) A n k
  unfold frontEvolve
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, evolvedRatio_eq c q⟩

/-- **Main: steady-stream attainment**, specialized. -/
theorem front_steady_stream_attainment :
    ∀ {c q : Rat}, 0 < c → 0 < q →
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
  intro c q hc hq a d t i j
  unfold frontStep frontEvolve
  exact LeanPool.CoupledWaveReflection.steady_mode_attained
    (by grind) (Rat.mul_pos hc hq) a d t i j

/-- **Main: prescribed-target attainment.** The explicit
dense-side amplitude attains any prescribed outgoing
light target `Y`, as a steady stream; exact
cancellation `Y = 0` is included, so vanishing
reflection alone does not prove matching. This is the
additional corollary of the shared two-sided map. -/
theorem target_reflection_attainment :
    ∀ {c q : Rat}, 0 < c → 0 < q →
      ∀ (A Y : Rat), ∃ D : Rat,
      D = ((1 + c * q) * Y - (c * q - 1) * A) / 2
        ∧ frontOutLight c q A D = Y
        ∧ (∀ t : Nat,
            (frontEvolve c q t
              (LeanPool.CoupledWaveReflection.steadyState
                1 (c * q) A D)).ll 0 = Y)
        ∧ (Y = 0 → D = -(c * q - 1) * A / 2) := by
  intro c q hc hq A Y
  have hz : (0 : Rat) < c * q := Rat.mul_pos hc hq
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
    ∀ {c q : Rat}, 0 < c → 0 < q →
      (0 < evolvedRatio c q ↔ 1 < c * q)
        ∧ (evolvedRatio c q < 0 ↔ c * q < 1)
        ∧ (evolvedRatio c q = 0 ↔ c * q = 1) := by
  intro c q hc hq
  have hz : (0 : Rat) < c * q := Rat.mul_pos hc hq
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
