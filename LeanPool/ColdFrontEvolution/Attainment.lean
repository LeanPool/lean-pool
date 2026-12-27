/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ColdFrontEvolution.Interface

/-!
# Cold-front evolution: attainment

Candidate model only. Claims only what Lean proves.

Attainment means an explicit initial state whose iterated evolution is computed exactly
and exhibits the claimed reflected and transmitted amplitudes. A packet starting `n`
sites out arrives after exactly `n` steps and after `n + 1 + k` steps the evolved state
is exactly the reflected spike `R * A` and transmitted spike `T * A` at site `k`, with
no other field anywhere. General profiles attain the same ratios site by site. A steady
two-sided stream is a fixed point with continuous pressure, velocity, and flux. Any
prescribed outgoing target is attained by an explicit dense-side incoming amplitude, and
exact cancellation of the reflection is attained at an explicit amplitude. Sign of the
attained reflection is characterised exactly.
-/

namespace LeanPool.ColdFrontEvolution

public section

/--
**Main: packet reflection attainment.** A spike of amplitude `A` starting `n` sites out
on the light side, evolved for `n + 1 + k` steps, is exactly the reflected spike `R * A`
at light site `k` and the transmitted spike `T * A` at dense site `k`, with both
incoming fields identically zero and no outgoing amplitude at any other site. The
coefficients are attained by the evolution, not read off a formula.
-/
theorem packet_reflection_attainment : ∀ (p : FrontParams) (n k : Nat) (A : Rat),
    (∀ i : Nat, (evolve p (spikeState n A) (n + 1 + k)).lightOut i
        = if i = k then reflectCoeff (impedance p) * A
          else 0) ∧ (∀ j : Nat, (evolve p (spikeState n A) (n + 1 + k)).denseOut j
        = if j = k then transmitCoeff (impedance p) * A
          else 0) ∧ (∀ i : Nat, (evolve p (spikeState n A) (n + 1 + k)).lightIn i = 0)
    ∧ (∀ j : Nat, (evolve p (spikeState n A) (n + 1 + k)).denseIn j = 0) := by
  intro p n k A
  have ht : k < n + 1 + k := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = k
    · rw [hi]
      rw [evolve_lightOut_of_lt p _ ht]
      have e1 : n + 1 + k - 1 - k = n := by omega
      rw [e1]
      unfold spikeState outLight
      grind
    · by_cases hit : i < n + 1 + k
      · rw [evolve_lightOut_of_lt p _ hit]
        have hidx : n + 1 + k - 1 - i ≠ n := by omega
        unfold spikeState outLight
        grind
      · have hi2 : n + 1 + k ≤ i := by omega
        rw [evolve_lightOut_of_le p _ hi2]
        unfold spikeState
        grind
  · intro j
    by_cases hj : j = k
    · rw [hj]
      rw [evolve_denseOut_of_lt p _ ht]
      have e1 : n + 1 + k - 1 - k = n := by omega
      rw [e1]
      unfold spikeState outDense
      grind
    · by_cases hjt : j < n + 1 + k
      · rw [evolve_denseOut_of_lt p _ hjt]
        have hidx : n + 1 + k - 1 - j ≠ n := by omega
        unfold spikeState outDense
        grind
      · have hj2 : n + 1 + k ≤ j := by omega
        rw [evolve_denseOut_of_le p _ hj2]
        unfold spikeState
        grind
  · intro i
    rw [evolve_lightIn]
    unfold spikeState
    grind
  · intro j
    rw [evolve_denseIn]
    unfold spikeState
    rfl

/--
Dense-side packet attainment: a spike from the dense side attains the cross amplitude on
the light side and the sign-flipped reflection `-R * D` back into the dense side.
-/
theorem dense_packet_attainment (p : FrontParams)
    (n k : Nat) (D : Rat) : (evolve p (denseSpikeState n D)
        (n + 1 + k)).lightOut k = crossCoeff (impedance p) * D
    ∧ (evolve p (denseSpikeState n D)
        (n + 1 + k)).denseOut k = -reflectCoeff (impedance p) * D := by
  have ht : k < n + 1 + k := by omega
  have e1 : n + 1 + k - 1 - k = n := by omega
  constructor
  · rw [evolve_lightOut_of_lt p _ ht, e1]
    unfold denseSpikeState outLight
    grind
  · rw [evolve_denseOut_of_lt p _ ht, e1]
    unfold denseSpikeState outDense
    grind

/--
General profile attainment: an arbitrary incoming profile `f` on the light side, evolved
`t` steps, has reflected field `R * f (t - 1 - k)` and transmitted field `T * f (t - 1 -
k)` at every reached site `k`. The packet is the special case, not the mechanism.
-/
theorem profile_attainment (p : FrontParams)
    (f : Nat → Rat) {t k : Nat} (hk : k < t) : (evolve p (profileState f) t).lightOut k
        = reflectCoeff (impedance p) * f (t - 1 - k)
    ∧ (evolve p (profileState f) t).denseOut k
        = transmitCoeff (impedance p) * f (t - 1 - k) := by
  constructor
  · rw [evolve_lightOut_of_lt p _ hk]
    unfold profileState outLight
    grind
  · rw [evolve_denseOut_of_lt p _ hk]
    unfold profileState outDense
    grind

/--
**Main: packet energy split attainment.** The attained reflected and transmitted spikes
carry exactly the reflected and transmitted fractions of the incident energy `A^2`, the
two fractions sum to the whole, and the segment energy of the evolved state, in any
segment containing site `k`, equals the incident segment energy exactly.
-/
theorem packet_energy_split : ∀ {p : FrontParams} (_hz : 0 < impedance p)
      (n k : Nat) (A : Rat), (evolve p (spikeState n A) (n + 1 + k)).lightOut k
        * (evolve p (spikeState n A)
            (n + 1 + k)).lightOut k = reflectCoeff (impedance p)
          * reflectCoeff (impedance p) * (A * A)
    ∧ ((evolve p (spikeState n A) (n + 1 + k)).denseOut k * (evolve p (spikeState n A)
            (n + 1 + k)).denseOut k) / impedance p = (transmitCoeff (impedance p)
          * transmitCoeff (impedance p) / impedance p) * (A * A)
    ∧ reflectCoeff (impedance p) * reflectCoeff (impedance p)
        + transmitCoeff (impedance p) * transmitCoeff (impedance p) / impedance p = 1
    ∧ ∀ N : Nat, k < N → n < N → segmentEnergy p
          (evolve p (spikeState n A) (n + 1 + k)) N = A * A := by
  intro p hz n k A
  have h := packet_reflection_attainment p n k A
  have hk1 := h.1 k
  have hk2 := h.2.1 k
  simp only [ite_eq_left] at hk1 hk2
  refine ⟨by rw [hk1]; grind, by rw [hk2]; grind, (energy_fractions_partition hz).1, ?_⟩
  intro N hkN _
  rw [segmentEnergy_eq]
  have hsum : ∀ (g : Nat → Rat) (c : Rat), (∀ i, g i = if i = k then c else 0) →
      sumTo (fun i => g i * g i) N = c * c := by
    intro g c hg
    have hgen : ∀ m, sumTo (fun i => g i * g i) m = if k < m then c * c else 0 := by
      intro m
      induction m with
      | zero =>
        show (0 : Rat) = if k < 0 then c * c else 0
        grind
      | succ m ih =>
        show sumTo (fun i => g i * g i) m + g m * g m
            = if k < m + 1 then c * c else 0
        rw [ih, hg m]
        by_cases hm : m = k
        · subst hm
          grind
        · grind
    rw [hgen N]
    grind
  have hzero : ∀ g : Nat → Rat, (∀ i, g i = 0) → sumTo (fun i => g i * g i) N = 0 := by
    intro g hg
    exact sumTo_eq_zero_of_forall
      (fun i => by rw [hg i]; grind) N
  rw [hzero _ h.2.2.1, hsum _ _ h.1, hsum _ _ h.2.1, hzero _ h.2.2.2]
  have hpart := (energy_fractions_partition hz).1
  grind

/--
**Main: steady stream attainment.** The constant two-sided stream with incoming
amplitudes `A` and `D` and outgoing fields at the interface output is a fixed point of
the evolution at every step count, with continuous pressure, velocity, and flux across
the front at site `0`.
-/
theorem steady_stream_attainment : ∀ {p : FrontParams} (_hz : 0 < impedance p)
      (A D : Rat) (t : Nat), evolve p (steadyState (impedance p) A D) t
        = steadyState (impedance p) A D
    ∧ pressureLight (steadyState (impedance p) A D) 0
        = pressureDense (steadyState (impedance p) A D) 0
    ∧ velocityLight (steadyState (impedance p) A D) 0 = velocityDense (impedance p)
            (steadyState (impedance p) A D) 0
    ∧ fluxLight (steadyState (impedance p) A D) 0 = fluxDense (impedance p)
            (steadyState (impedance p) A D) 0 := by
  intro p hz A D t
  have hstep : step p (steadyState (impedance p) A D)
      = steadyState (impedance p) A D := by
    apply FrontState.ext_fields <;> intro i
    · rfl
    · cases i with
      | zero => rfl
      | succ k => rfl
    · cases i with
      | zero => rfl
      | succ k => rfl
    · rfl
  have hevolve : ∀ t : Nat, evolve p (steadyState (impedance p) A D) t
        = steadyState (impedance p) A D := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      unfold evolve
      rw [ih, hstep]
  refine ⟨hevolve t, ?_, ?_, ?_⟩
  · unfold pressureLight pressureDense steadyState
    exact out_pressure_match (by grind) A D
  · unfold velocityLight velocityDense steadyState
    exact out_velocity_match (by grind) (by grind) A D
  · unfold fluxLight fluxDense steadyState
    exact interface_flux_continuous (by grind)
      (by grind) A D

/--
**Main: target reflection attainment.** For any prescribed outgoing light-side target
`Y` and any incoming light amplitude `A`, the explicit dense-side incoming amplitude `D
= ((z + 1) * Y - (z - 1) * A) / 2` attains `Y` exactly, both as a steady stream fixed by
the evolution and as the interface output. In particular exact cancellation `Y = 0` is
attained at `D = -(z - 1) * A / 2`, so a vanishing reflection does not by itself prove
matching when a dense-side stream is present.
-/
theorem target_reflection_attainment : ∀ {z : Rat} (_hz : 0 < z) (A Y : Rat), ∃ D : Rat,
      D = ((z + 1) * Y - (z - 1) * A) / 2 ∧ outLight z A D = Y
      ∧ ∀ p : FrontParams, impedance p = z → ∀ t : Nat,
        (evolve p (steadyState z A D) t).lightOut 0 = Y := by
  intro z hz A Y
  refine ⟨((z + 1) * Y - (z - 1) * A) / 2, rfl, ?_, ?_⟩
  · unfold outLight reflectCoeff LeanPool.BounceInterface.rFromZRatio crossCoeff
    grind
  · intro p hp t
    have h := steady_stream_attainment
      (p := p) (by rw [hp]; exact hz) A
      (((z + 1) * Y - (z - 1) * A) / 2) t
    rw [hp] at h
    rw [h.1]
    unfold steadyState outLight reflectCoeff LeanPool.BounceInterface.rFromZRatio crossCoeff
    grind

/--
Cancellation amplitude, singled out: the dense-side stream that exactly cancels the
reflection of `A`.
-/
theorem reflection_cancellation {z : Rat}
    (hz : 0 < z) (A : Rat) : outLight z A (-(z - 1) * A / 2) = 0 := by
  have h := target_reflection_attainment hz A 0
  obtain ⟨D, hD, hY, -⟩ := h
  have e1 : D = -(z - 1) * A / 2 := by
    rw [hD]; grind
  rw [e1] at hY
  exact hY

/--
**Main: sign of the attained reflection.** For a positive incident packet, the attained
reflected amplitude is positive iff `z > 1`, negative iff `z < 1`, and zero iff `z = 1`,
at every attained site and step count of the form `n + 1 + k`. Sign is a property of the
evolved state, decided by the impedance ratio alone.
-/
theorem reflection_sign_attainment : ∀ {p : FrontParams} (_hz : 0 < impedance p)
      (n k : Nat) {A : Rat} (_hA : 0 < A), (0 < (evolve p (spikeState n A)
          (n + 1 + k)).lightOut k ↔ 1 < impedance p) ∧ ((evolve p (spikeState n A)
          (n + 1 + k)).lightOut k < 0 ↔ impedance p < 1) ∧ ((evolve p (spikeState n A)
          (n + 1 + k)).lightOut k = 0 ↔ impedance p = 1) := by
  intro p hz n k A hA
  have h := (packet_reflection_attainment p n k A).1 k
  rw [h]; simp only [ite_eq_left]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hpos
      by_cases hz1 : 1 < impedance p
      · exact hz1
      · have hle : reflectCoeff (impedance p) ≤ 0 :=
          (reflect_nonpos_iff hz).mpr (by grind)
        have := mul_nonpos_of_nonneg_of_nonpos
          (show (0 : Rat) ≤ A by grind) hle
        grind
    · intro hz1
      exact Rat.mul_pos ((reflect_pos_iff hz).mpr hz1) hA
  · constructor
    · intro hneg
      by_cases hz1 : impedance p < 1
      · exact hz1
      · have hge : 0 ≤ reflectCoeff (impedance p) :=
          (reflect_nonneg_iff hz).mpr (by grind)
        have := Rat.mul_nonneg hge
          (show (0 : Rat) ≤ A by grind)
        grind
    · intro hz1
      have hneg := mul_neg_of_pos_of_neg hA
        ((reflect_neg_iff hz).mpr hz1)
      grind
  · constructor
    · intro hzero
      have hR : reflectCoeff (impedance p) = 0 := by
        cases Rat.mul_eq_zero.mp hzero with
        | inl h1 =>
          exact h1
        | inr h1 => grind
      exact (reflect_zero_iff hz).mp hR
    · intro hz1
      have hR : reflectCoeff (impedance p) = 0 :=
        (reflect_zero_iff hz).mpr hz1
      rw [hR]
      grind

/--
Attainment is not unique: the steady stream and the packet both attain reflected
amplitude `R * A`, in genuinely different states when `A ≠ 0` (the steady incoming field
is `A` everywhere, the attained packet incoming field is zero everywhere).
-/
theorem attainment_nonunique {p : FrontParams}
    (A : Rat) (hA : A ≠ 0) (n k : Nat) : (steadyState (impedance p) A 0).lightOut 0
        = reflectCoeff (impedance p) * A ∧ (evolve p (spikeState n A)
          (n + 1 + k)).lightOut k = reflectCoeff (impedance p) * A
    ∧ (steadyState (impedance p) A 0).lightIn 0
        ≠ (evolve p (spikeState n A)
            (n + 1 + k)).lightIn 0 := by
  have h := packet_reflection_attainment p n k A
  refine ⟨?_, ?_, ?_⟩
  · unfold steadyState outLight
    grind
  · have hk := h.1 k
    grind
  · have h0 := h.2.2.1 0
    unfold steadyState
    rw [h0]
    exact hA

end

end LeanPool.ColdFrontEvolution
