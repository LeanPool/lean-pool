/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CoupledWaveReflection.Basic

/-! # Evolution of the coupled system
The step is deterministic, linear, and reversible (`invStep` undoes
it; the scattering law is an involution). Incoming amplitudes are
pure shifts: a packet `n` sites away arrives after exactly `n`
steps, no outgoing signal before step `n + 1`. Segment energy
changes by exactly far-edge boundary terms; the interface
contributes nothing. Candidate model only.
Kai wrote most Lean proofs. Joe Bolle led the research, design, and review. -/

namespace LeanPool.CoupledWaveReflection

public section

/-! ## Reversibility -/
theorem invStep_step {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (s : WaveState) :
    invStep zL zR (step zL zR s) = s := by
  apply WaveState.ext_fields <;> intro i
  · cases i with
    | zero =>
      simp only [invStep_lr_zero, step_ll_zero, step_rr_zero]
      exact outL_out hL hR _ _
    | succ i => rfl
  · rfl
  · rfl
  · cases i with
    | zero =>
      simp only [invStep_rl_zero, step_ll_zero, step_rr_zero]
      exact outR_out hL hR _ _
    | succ i => rfl

theorem step_invStep {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (s : WaveState) :
    step zL zR (invStep zL zR s) = s := by
  apply WaveState.ext_fields <;> intro i
  · rfl
  · cases i with
    | zero =>
      simp only [step_ll_zero, invStep_lr_zero, invStep_rl_zero]
      exact outL_out hL hR _ _
    | succ i => rfl
  · cases i with
    | zero =>
      simp only [step_rr_zero, invStep_lr_zero, invStep_rl_zero]
      exact outR_out hL hR _ _
    | succ i => rfl
  · rfl

/-- Iterated inverse evolution. -/
@[expose] def invEvolve (zL zR : Rat) : Nat → WaveState → WaveState
  | 0, s => s
  | t + 1, s => invStep zL zR (invEvolve zL zR t s)

theorem invEvolve_step {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (x : WaveState) : ∀ t : Nat,
      invEvolve zL zR t (step zL zR x) = step zL zR (invEvolve zL zR t x) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show invStep zL zR
        (invEvolve zL zR t (step zL zR x))
      = step zL zR (invStep zL zR (invEvolve zL zR t x))
    rw [ih, invStep_step hL hR, step_invStep hL hR]

theorem invEvolve_evolve {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (s : WaveState) : ∀ t : Nat,
      invEvolve zL zR t (evolve zL zR t s) = s := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show invStep zL zR
        (invEvolve zL zR t
          (step zL zR (evolve zL zR t s))) = s
    rw [invEvolve_step hL hR, ih]
    exact invStep_step hL hR s

/-! ## Superposition through iterated evolution -/
theorem evolve_zeroState {zL zR : Rat}
    : ∀ t : Nat, evolve zL zR t zeroState = zeroState := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve_succ, ih, step_zeroState]

theorem evolve_addState {zL zR : Rat}
    (s u : WaveState) : ∀ t : Nat,
      evolve zL zR t (addState s u) = addState (evolve zL zR t s)
            (evolve zL zR t u) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve_succ, ih, step_addState, evolve_succ, evolve_succ]

theorem evolve_scaleState {zL zR : Rat}
    (k : Rat) (s : WaveState) : ∀ t : Nat,
      evolve zL zR t (scaleState k s) = scaleState k (evolve zL zR t s) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve_succ, ih, step_scaleState, evolve_succ]

/-! ## Explicit field formulas under evolution
Incoming fields are pure shifts toward the interface. Outgoing fields are
shifts away, with the value at site `i` after `m + 1 + i` steps equal to the
interface outgoing amplitude produced from the incoming amplitudes that
started at site `m`. These formulas are the attainment engine: they say
exactly which evolved state carries which amplitude.
-/

theorem evolve_lr (zL zR : Rat) (s : WaveState) : ∀ (t i : Nat),
      (evolve zL zR t s).lr i = s.lr (i + t) := by
  intro t
  induction t with
  | zero => intro i; simp [evolve_zero]
  | succ t ih =>
    intro i
    rw [evolve_succ, step_lr, ih]
    congr 1
    omega

theorem evolve_rl (zL zR : Rat) (s : WaveState) : ∀ (t j : Nat),
      (evolve zL zR t s).rl j = s.rl (j + t) := by
  intro t
  induction t with
  | zero => intro j; simp [evolve_zero]
  | succ t ih =>
    intro j
    rw [evolve_succ, step_rl, ih]
    congr 1
    omega

theorem evolve_ll_shift (zL zR : Rat) (s : WaveState) : ∀ (t i : Nat),
      (evolve zL zR t s).ll (i + t) = s.ll i := by
  intro t
  induction t with
  | zero => intro i; simp [evolve_zero]
  | succ t ih =>
    intro i
    have h : i + (t + 1) = (i + t) + 1 := by omega
    rw [h, evolve_succ, step_ll_succ, ih]

theorem evolve_rr_shift (zL zR : Rat) (s : WaveState) : ∀ (t j : Nat),
      (evolve zL zR t s).rr (j + t) = s.rr j := by
  intro t
  induction t with
  | zero => intro j; simp [evolve_zero]
  | succ t ih =>
    intro j
    have h : j + (t + 1) = (j + t) + 1 := by omega
    rw [h, evolve_succ, step_rr_succ, ih]

/-- The outgoing left amplitude at site `i` after
`m + 1 + i` steps is exactly the interface output produced from the incoming
amplitudes that started at site `m`: it was produced at step `m + 1` and then
-/
theorem evolve_ll_outgoing (zL zR : Rat) (s : WaveState) : ∀ (m i : Nat),
      (evolve zL zR (m + 1 + i) s).ll i = outL zL zR (s.lr m) (s.rl m) := by
  intro m i
  induction i with
  | zero =>
    have h : m + 1 + 0 = m + 1 := by omega
    rw [h, evolve_succ, step_ll_zero, evolve_lr, evolve_rl]
    simp
  | succ i ih =>
    have h : m + 1 + (i + 1) = (m + 1 + i) + 1 := by
      omega
    rw [h, evolve_succ, step_ll_succ, ih]

theorem evolve_rr_outgoing (zL zR : Rat) (s : WaveState) : ∀ (m j : Nat),
      (evolve zL zR (m + 1 + j) s).rr j = outR zL zR (s.lr m) (s.rl m) := by
  intro m j
  induction j with
  | zero =>
    have h : m + 1 + 0 = m + 1 := by omega
    rw [h, evolve_succ, step_rr_zero, evolve_lr, evolve_rl]
    simp
  | succ j ih =>
    have h : m + 1 + (j + 1) = (m + 1 + j) + 1 := by
      omega
    rw [h, evolve_succ, step_rr_succ, ih]

theorem evolve_ll_of_le (zL zR : Rat) (s : WaveState)
    {t i : Nat} (h : t ≤ i) : (evolve zL zR t s).ll i = s.ll (i - t) := by
  have h1 := evolve_ll_shift zL zR s t (i - t)
  rw [show i - t + t = i by omega] at h1
  exact h1

theorem evolve_rr_of_le (zL zR : Rat) (s : WaveState)
    {t j : Nat} (h : t ≤ j) : (evolve zL zR t s).rr j = s.rr (j - t) := by
  have h1 := evolve_rr_shift zL zR s t (j - t)
  rw [show j - t + t = j by omega] at h1
  exact h1

/-! ## Finite propagation and support -/
theorem step_bounded {zL zR : Rat} {s : WaveState}
    {N : Nat} (hs : BoundedSupport s N) :
    BoundedSupport (step zL zR s) (N + 1) := by
  intro i hi
  obtain ⟨b1, _, _, b4⟩ := hs (i + 1) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [step_lr]; exact b1
  · cases i with
    | zero => omega
    | succ i =>
      rw [step_ll_succ]
      exact (hs i (by omega)).2.1
  · cases i with
    | zero => omega
    | succ i =>
      rw [step_rr_succ]
      exact (hs i (by omega)).2.2.1
  · rw [step_rl]; exact b4

theorem evolve_bounded {zL zR : Rat} {s : WaveState}
    {N : Nat} (hs : BoundedSupport s N) : ∀ t : Nat,
      BoundedSupport (evolve zL zR t s) (N + t) := by
  intro t
  induction t with
  | zero =>
    simp only [evolve_zero]
    have h : N + 0 = N := by omega
    rw [h]; exact hs
  | succ t ih =>
    rw [evolve_succ]
    have h : N + (t + 1) = (N + t) + 1 := by omega
    rw [h]
    exact step_bounded ih

/-- No outgoing signal before arrival: if both incoming
fields vanish on sites below `t` and both outgoing fields start at zero, then
after `t` steps the outgoing fields are still zero everywhere. A packet
-/
theorem no_outgoing_before_arrival
    {zL zR : Rat} {s : WaveState} {t : Nat}
    (hlr : ∀ i, i < t → s.lr i = 0)
    (hrl : ∀ i, i < t → s.rl i = 0)
    (hll : ∀ i, s.ll i = 0)
    (hrr : ∀ i, s.rr i = 0) : (∀ i, (evolve zL zR t s).ll i = 0)
      ∧ ∀ j, (evolve zL zR t s).rr j = 0 := by
  constructor
  · intro i
    by_cases hi : t ≤ i
    · rw [evolve_ll_of_le zL zR s hi, hll]
    · have h := evolve_ll_outgoing zL zR s (t - 1 - i) i
      rw [show t - 1 - i + 1 + i = t by omega] at h
      rw [h, hlr _ (by omega), hrl _ (by omega)]
      simp only [outL]; grind
  · intro j
    by_cases hj : t ≤ j
    · rw [evolve_rr_of_le zL zR s hj, hrr]
    · have h := evolve_rr_outgoing zL zR s (t - 1 - j) j
      rw [show t - 1 - j + 1 + j = t by omega] at h
      rw [h, hlr _ (by omega), hrl _ (by omega)]
      simp only [outR]; grind

/-! ## Segment energy balance
One step changes the energy of the segment of `n + 1` sites on each side by
exactly four boundary terms at the far edges: incoming energy entering the
segment from beyond the edge, minus outgoing energy leaving it. The interface
terms cancel by `scattering_energy`: the interface neither creates nor
destroys energy, at every step of the evolution.
-/

private theorem shifted_segment_sum
    (incoming outgoing shifted : Nat → Rat) (n : Nat)
    (hshift : ∀ i, shifted (i + 1) = outgoing i) :
    segSum (fun i => incoming (i + 1) + shifted i) (n + 1)
      = segSum (fun i => incoming i + outgoing i) (n + 1)
        + incoming (n + 1) - outgoing n + (shifted 0 - incoming 0) := by
  have hcons : segSum shifted (n + 1) = shifted 0 + segSum outgoing n := by
    rw [← segSum_cons]
    apply congrArg (fun f => segSum f (n + 1))
    funext i
    cases i with
    | zero => rfl
    | succ i => exact hshift i
  rw [segSum_add, segSum_add, segSum_shift, hcons,
    segSum_succ incoming (n + 1), segSum_succ outgoing n]
  grind

theorem segEnergy_step {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (s : WaveState)
    (n : Nat) : segEnergy zL zR (step zL zR s) (n + 1)
      - segEnergy zL zR s (n + 1) = (s.lr (n + 1) * s.lr (n + 1)) / zL
        + (s.rl (n + 1) * s.rl (n + 1)) / zR
        - (s.ll n * s.ll n) / zL
        - (s.rr n * s.rr n) / zR := by
  have hscat := scattering_energy hL hR (s.lr 0) (s.rl 0)
  have left := shifted_segment_sum
    (fun i => s.lr i * s.lr i / zL) (fun i => s.ll i * s.ll i / zL)
    (fun i => (step zL zR s).ll i * (step zL zR s).ll i / zL) n
    (fun i => by rw [step_ll_succ])
  have right := shifted_segment_sum
    (fun i => s.rl i * s.rl i / zR) (fun i => s.rr i * s.rr i / zR)
    (fun i => (step zL zR s).rr i * (step zL zR s).rr i / zR) n
    (fun i => by rw [step_rr_succ])
  simp only [step_ll_zero, Rat.div_def, Rat.add_comm] at left
  simp only [step_rr_zero, Rat.div_def, Rat.add_comm] at right
  unfold segEnergy densityL densityR
  simp only [step_lr, step_rl, Rat.div_def, Rat.add_mul, Rat.add_comm]
  rw [left, right]
  grind

/-- Zero boundary terms give exact conservation for the
step: nothing enters from beyond the segment edge and no outgoing amplitude
sits at the edge site.
-/
theorem segEnergy_step_conserved {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) (s : WaveState)
    (n : Nat)
    (h1 : s.lr (n + 1) = 0) (h2 : s.rl (n + 1) = 0)
    (h3 : s.ll n = 0) (h4 : s.rr n = 0) :
    segEnergy zL zR (step zL zR s) (n + 1) = segEnergy zL zR s (n + 1) := by
  have h := segEnergy_step hL hR s n
  rw [h1, h2, h3, h4] at h
  simp at h
  grind

/-- Energy conservation through iterated evolution: a
segment of `n + 1` sites per side that strictly contains the support for the
whole duration conserves energy exactly, by induction on the number of steps.
-/
theorem segEnergy_evolve_conserved {zL zR : Rat}
    (hL : 0 < zL) (hR : 0 < zR) {s : WaveState}
    {N n : Nat} (hs : BoundedSupport s N) : ∀ t : Nat, N + t ≤ n →
      segEnergy zL zR (evolve zL zR t s) (n + 1)
        = segEnergy zL zR s (n + 1) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hn
    rw [evolve_succ, segEnergy_step_conserved hL hR _ n ?_ ?_ ?_ ?_,
      ih (by omega)]
    · rw [evolve_lr]
      exact (hs (n + 1 + t) (by omega)).1
    · rw [evolve_rl]
      exact (hs (n + 1 + t) (by omega)).2.2.2
    · rw [evolve_ll_of_le zL zR s (by omega)]
      exact (hs (n - t) (by omega)).2.1
    · rw [evolve_rr_of_le zL zR s (by omega)]
      exact (hs (n - t) (by omega)).2.2.1

/-- Segment energy of a state supported inside the segment
is independent of the segment size once the segment contains the support:
enlarging the segment adds only zero density. Induction on the enlargement.
-/
theorem segEnergy_stable {zL zR : Rat}
    {s : WaveState} {N : Nat}
    (hs : BoundedSupport s N) : ∀ k : Nat, segEnergy zL zR s (N + 1 + k)
        = segEnergy zL zR s (N + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h : N + 1 + (k + 1) = (N + 1 + k) + 1 := by omega
    rw [h]
    have hexp : segEnergy zL zR s (N + 1 + k + 1)
        = segEnergy zL zR s (N + 1 + k) + densityL zL s (N + 1 + k)
          + densityR zR s (N + 1 + k) := by
      simp only [segEnergy, segSum_succ]; grind
    rw [hexp, ih]
    obtain ⟨a1, a2, a3, a4⟩ := hs (N + 1 + k) (by omega)
    simp only [densityL, densityR, a1, a2, a3, a4]
    grind

/-! ## Main declarations: evolution -/
/-- Main: the coupled evolution is linear and reversible.
Superposition and scaling hold through iterated steps, the zero state is
-/
theorem evolution_linear_reversible :
    ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (s u : WaveState) (k : Rat) (t : Nat), evolve zL zR t (addState s u)
          = addState (evolve zL zR t s)
              (evolve zL zR t u) ∧ evolve zL zR t (scaleState k s)
            = scaleState k (evolve zL zR t s)
        ∧ evolve zL zR t zeroState = zeroState
        ∧ invStep zL zR (step zL zR s) = s ∧ step zL zR (invStep zL zR s) = s
        ∧ invEvolve zL zR t (evolve zL zR t s) = s := by
  intro zL zR hL hR s u k t
  have hsum : zL + zR ≠ 0 := by grind
  exact ⟨evolve_addState s u t, evolve_scaleState k s t,
    evolve_zeroState t, invStep_step hL hR s, step_invStep hL hR s,
    invEvolve_evolve hL hR s t⟩

/-- Main: finite propagation and arrival. Support expands
at most one site per step, incoming fields are pure shifts, outgoing fields
-/
theorem finite_propagation_arrival : ∀ {zL zR : Rat} (s : WaveState) {N : Nat}
      (_hs : BoundedSupport s N) (t : Nat),
      BoundedSupport (evolve zL zR t s) (N + t)
        ∧ (∀ i, (evolve zL zR t s).lr i = s.lr (i + t))
        ∧ (∀ j, (evolve zL zR t s).rl j = s.rl (j + t))
        ∧ (∀ m i, (evolve zL zR (m + 1 + i) s).ll i
            = outL zL zR (s.lr m) (s.rl m))
        ∧ (∀ m j, (evolve zL zR (m + 1 + j) s).rr j
            = outR zL zR (s.lr m) (s.rl m)) ∧ ((∀ i, i < t → s.lr i = 0)
            → (∀ i, i < t → s.rl i = 0) → (∀ i, s.ll i = 0)
            → (∀ i, s.rr i = 0) → (∀ i, (evolve zL zR t s).ll i = 0)
              ∧ ∀ j, (evolve zL zR t s).rr j = 0) := by
  intro zL zR s N hs t
  exact ⟨evolve_bounded hs t, evolve_lr zL zR s t,
    evolve_rl zL zR s t, evolve_ll_outgoing zL zR s, evolve_rr_outgoing zL zR s,
    fun a b c d => no_outgoing_before_arrival a b c d⟩

/-- Main: segment energy balance and conservation. One step
changes segment energy by exactly the far-edge boundary terms, the interface
-/
theorem segment_energy_balance : ∀ {zL zR : Rat} (_hL : 0 < zL) (_hR : 0 < zR)
      (s : WaveState) (n : Nat), segEnergy zL zR (step zL zR s) (n + 1)
          - segEnergy zL zR s (n + 1) = (s.lr (n + 1) * s.lr (n + 1)) / zL
            + (s.rl (n + 1) * s.rl (n + 1)) / zR
            - (s.ll n * s.ll n) / zL
            - (s.rr n * s.rr n) / zR ∧ 0 ≤ segEnergy zL zR s n
        ∧ (∀ {N : Nat}, BoundedSupport s N → ∀ t : Nat, N + t ≤ n
              → segEnergy zL zR (evolve zL zR t s) (n + 1)
                  = segEnergy zL zR s (n + 1))
        ∧ (∀ {N : Nat}, BoundedSupport s N → ∀ k : Nat,
              segEnergy zL zR s (N + 1 + k) = segEnergy zL zR s (N + 1)) := by
  intro zL zR hL hR s n
  exact ⟨segEnergy_step hL hR s n, segEnergy_nonneg hL hR s n,
    fun hs => segEnergy_evolve_conserved hL hR hs,
    fun hs => segEnergy_stable hs⟩

end

end LeanPool.CoupledWaveReflection
