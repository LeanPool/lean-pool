/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ColdFrontEvolution.Basic

/-!
# Cold-front evolution: the specified dynamics

Candidate model only. Claims only what Lean proves.

One step of the specified system: incoming amplitudes shift one site toward the front,
outgoing amplitudes shift one site away, and the new outgoing amplitudes at site `0` are
produced from the incoming amplitudes at site `0` by the interface output map. The step
is iterated as `evolve p s t`.

The content is dynamical: exact formulas for every field of every evolved state
(incoming fields are pure shifts; outgoing fields are the delayed interface output, or
the shifted initial outgoing field before the front output arrives), finite propagation
with no outgoing signal before arrival, linearity and superposition through the
evolution, an explicit inverse step and inverse evolution, and exact segment energy
balance where one step changes segment energy by exactly the far-edge boundary terms,
the interface contributing nothing. Attainment of the reflected and transmitted packets
is built on these formulas in the attainment module; nothing here is a coefficient read
off a target state.
-/

namespace LeanPool.ColdFrontEvolution

public section

/-! ## The step and its iteration -/

/--
One step of the specified cold-front dynamics at front parameters `p`. Bulk amplitudes
shift one site in their direction of travel; the outgoing site-`0` amplitudes are the
interface output of the incoming site-`0` amplitudes.
-/
@[expose] def step (p : FrontParams) (s : FrontState) : FrontState where
  lightIn := fun i => s.lightIn (i + 1)
  lightOut := fun i => match i with
    | 0 => outLight (impedance p) (s.lightIn 0)
        (s.denseIn 0)
    | k + 1 => s.lightOut k
  denseOut := fun j => match j with
    | 0 => outDense (impedance p) (s.lightIn 0)
        (s.denseIn 0)
    | k + 1 => s.denseOut k
  denseIn := fun j => s.denseIn (j + 1)

/-- Iterated evolution: `evolve p s t` is the state after `t` steps. -/
@[expose] def evolve (p : FrontParams) (s : FrontState) : Nat → FrontState
  | 0 => s
  | t + 1 => step p (evolve p s t)

/--
The explicit inverse step. The interface output map is an involution, so the incoming
site-`0` amplitudes are recovered from the outgoing ones by the same map; bulk fields
shift back.
-/
@[expose] def invStep (p : FrontParams)
    (s : FrontState) : FrontState where
  lightIn := fun i => match i with
    | 0 => outLight (impedance p) (s.lightOut 0)
        (s.denseOut 0)
    | k + 1 => s.lightIn k
  lightOut := fun i => s.lightOut (i + 1)
  denseOut := fun j => s.denseOut (j + 1)
  denseIn := fun j => match j with
    | 0 => outDense (impedance p) (s.lightOut 0)
        (s.denseOut 0)
    | k + 1 => s.denseIn k

/-- Iterated inverse evolution. -/
@[expose] def invEvolve (p : FrontParams)
    (s : FrontState) : Nat → FrontState
  | 0 => s
  | t + 1 => invEvolve p (invStep p s) t

/-- Zero steps is the identity. -/
theorem evolve_zero (p : FrontParams) (s : FrontState) : evolve p s 0 = s := rfl

/-- One more step is a step of the evolved state. -/
theorem evolve_succ (p : FrontParams) (s : FrontState)
    (t : Nat) : evolve p s (t + 1) = step p (evolve p s t) := rfl

/-- Evolution composes: `t` steps then `u` steps is `t + u` steps. -/
theorem evolve_add (p : FrontParams) (s : FrontState)
    (t u : Nat) : evolve p s (t + u) = evolve p (evolve p s t) u := by
  induction u with
  | zero =>
      grind [evolve]
  | succ k ih =>
    have h1 : t + (k + 1) = (t + k) + 1 := by omega
    rw [h1]
    unfold evolve
    rw [ih]

/-! ## Field formulas for evolved states -/

/--
Incoming light field of an evolved state is the initial field shifted by the step count:
pure travel toward the front, untouched until arrival.
-/
theorem evolve_lightIn (p : FrontParams)
    (s : FrontState) : ∀ (t i : Nat), (evolve p s t).lightIn i = s.lightIn (i + t) := by
  intro t
  induction t with
  | zero =>
      intro i; unfold evolve; grind
  | succ k ih =>
    intro i
    unfold evolve step
    rw [ih (i + 1)]
    congr 1
    omega

/-- Incoming dense field of an evolved state is the initial field shifted by the step count. -/
theorem evolve_denseIn (p : FrontParams)
    (s : FrontState) : ∀ (t j : Nat), (evolve p s t).denseIn j = s.denseIn (j + t) := by
  intro t
  induction t with
  | zero =>
      intro j; unfold evolve; grind
  | succ k ih =>
    intro j
    unfold evolve step
    rw [ih (j + 1)]
    congr 1
    omega

/--
Outgoing field formulas, both sides at once. At a site the front output has reached (`k
< t`), the outgoing amplitude is exactly the interface output of the incoming amplitudes
that met at the front `t - 1 - k` steps in; at a site it has not reached, the outgoing
amplitude is the initial outgoing field shifted outward. This is the exact solution of
the specified dynamics.
-/
theorem evolve_outgoing (p : FrontParams)
    (s : FrontState) : ∀ t : Nat, (∀ k : Nat, k < t → (evolve p s t).lightOut k
        = outLight (impedance p)
            (s.lightIn (t - 1 - k))
            (s.denseIn (t - 1 - k)) ∧ (evolve p s t).denseOut k = outDense (impedance p)
            (s.lightIn (t - 1 - k))
            (s.denseIn (t - 1 - k))) ∧ (∀ k : Nat, t ≤ k →
      (evolve p s t).lightOut k = s.lightOut (k - t) ∧ (evolve p s t).denseOut k
        = s.denseOut (k - t)) := by
  intro t
  induction t with
  | zero =>
    constructor
    · intro k hk; omega
    · intro k _
      unfold evolve
      grind
  | succ t ih =>
    obtain ⟨ihlt, ihge⟩ := ih
    constructor
    · intro k hk
      cases k with
      | zero =>
        unfold evolve step
        rw [evolve_lightIn, evolve_denseIn]
        grind
      | succ k =>
        have hk' : k < t ∨ t ≤ k := by omega
        unfold evolve step
        cases hk' with
        | inl hkt =>
          have h := ihlt k hkt
          rw [h.1, h.2]
          have e1 : t + 1 - 1 - (k + 1) = t - 1 - k := by
            omega
          rw [e1]
          exact ⟨rfl, rfl⟩
        | inr hkt => omega
    · intro k hk
      cases k with
      | zero => omega
      | succ k =>
        have hkt : t ≤ k := by omega
        have h := ihge k hkt
        unfold evolve step
        rw [h.1, h.2]
        have e1 : k + 1 - (t + 1) = k - t := by omega
        rw [e1]
        exact ⟨rfl, rfl⟩

/-- Light outgoing formula at reached sites, singled out for the attainment arguments. -/
theorem evolve_lightOut_of_lt (p : FrontParams)
    (s : FrontState) {t k : Nat} (hk : k < t) : (evolve p s t).lightOut k
      = outLight (impedance p)
          (s.lightIn (t - 1 - k))
          (s.denseIn (t - 1 - k)) :=
  ((evolve_outgoing p s t).1 k hk).1

/-- Dense outgoing formula at reached sites. -/
theorem evolve_denseOut_of_lt (p : FrontParams)
    (s : FrontState) {t k : Nat} (hk : k < t) : (evolve p s t).denseOut k
      = outDense (impedance p)
          (s.lightIn (t - 1 - k))
          (s.denseIn (t - 1 - k)) :=
  ((evolve_outgoing p s t).1 k hk).2

/-- Light outgoing formula at unreached sites: still the initial outgoing field, shifted. -/
theorem evolve_lightOut_of_le (p : FrontParams)
    (s : FrontState) {t k : Nat} (hk : t ≤ k) :
    (evolve p s t).lightOut k = s.lightOut (k - t) :=
  ((evolve_outgoing p s t).2 k hk).1

/-- Dense outgoing formula at unreached sites. -/
theorem evolve_denseOut_of_le (p : FrontParams)
    (s : FrontState) {t k : Nat} (hk : t ≤ k) :
    (evolve p s t).denseOut k = s.denseOut (k - t) :=
  ((evolve_outgoing p s t).2 k hk).2

/-! ## Linearity, superposition, zero -/

/-- The interface output map is linear in the incoming amplitudes. -/
theorem outLight_add (z a₁ a₂ d₁ d₂ : Rat) : outLight z (a₁ + a₂) (d₁ + d₂)
      = outLight z a₁ d₁ + outLight z a₂ d₂ := by
  unfold outLight
  grind

/-- Dense interface output is linear. -/
theorem outDense_add (z a₁ a₂ d₁ d₂ : Rat) : outDense z (a₁ + a₂) (d₁ + d₂)
      = outDense z a₁ d₁ + outDense z a₂ d₂ := by
  unfold outDense
  grind

/-- Interface output scales with the incoming amplitudes. -/
theorem outLight_scale (z k a d : Rat) :
    outLight z (k * a) (k * d) = k * outLight z a d := by
  unfold outLight
  grind

/-- Dense interface output scales. -/
theorem outDense_scale (z k a d : Rat) :
    outDense z (k * a) (k * d) = k * outDense z a d := by
  unfold outDense
  grind

/--
Zero incoming amplitudes produce zero outgoing amplitudes: no signal is created at the
front.
-/
theorem out_zero (z : Rat) : outLight z 0 0 = 0 ∧ outDense z 0 0 = 0 := by
  unfold outLight outDense
  constructor <;> grind

/--
The step is linear: superposition of states evolves as the superposition of evolutions,
one step at a time.
-/
theorem step_addState (p : FrontParams)
    (s t : FrontState) : step p (addState s t) = addState (step p s) (step p t) := by
  apply FrontState.ext_fields <;> intro i
  · rfl
  · cases i with
    | zero =>
      unfold step addState
      exact outLight_add _ _ _ _ _
    | succ k => rfl
  · cases i with
    | zero =>
      unfold step addState
      exact outDense_add _ _ _ _ _
    | succ k => rfl
  · rfl

/-- The step commutes with scaling. -/
theorem step_scaleState (p : FrontParams) (k : Rat)
    (s : FrontState) : step p (scaleState k s) = scaleState k (step p s) := by
  apply FrontState.ext_fields <;> intro i
  · rfl
  · cases i with
    | zero =>
      unfold step scaleState
      exact outLight_scale _ _ _ _
    | succ k => rfl
  · cases i with
    | zero =>
      unfold step scaleState
      exact outDense_scale _ _ _ _
    | succ k => rfl
  · rfl

/-- The zero state is a fixed point of the step. -/
theorem step_zeroState (p : FrontParams) : step p zeroState = zeroState := by
  apply FrontState.ext_fields <;> intro i
  · rfl
  · cases i with
    | zero =>
      unfold step zeroState
      exact (out_zero _).1
    | succ k => rfl
  · cases i with
    | zero =>
      unfold step zeroState
      exact (out_zero _).2
    | succ k => rfl
  · rfl

/-- Superposition through the whole evolution. -/
theorem evolve_addState (p : FrontParams)
    (s t : FrontState) : ∀ n : Nat, evolve p (addState s t) n
      = addState (evolve p s n) (evolve p t n) := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold evolve
    rw [ih, step_addState]

/-- Scaling through the whole evolution. -/
theorem evolve_scaleState (p : FrontParams) (k : Rat)
    (s : FrontState) : ∀ n : Nat, evolve p (scaleState k s) n
      = scaleState k (evolve p s n) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold evolve
    rw [ih, step_scaleState]

/-- The zero state evolves to itself. -/
theorem evolve_zeroState (p : FrontParams) :
    ∀ n : Nat, evolve p zeroState n = zeroState := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold evolve
    rw [ih, step_zeroState]

/-! ## Reversibility -/

/--
The interface output map is an involution: feeding the outgoing pair back through it
recovers the incoming pair. This is the algebraic heart of reversibility.
-/
theorem out_involution {z : Rat} (hz : z + 1 ≠ 0)
    (a d : Rat) : outLight z (outLight z a d) (outDense z a d) = a
      ∧ outDense z (outLight z a d) (outDense z a d) = d := by
  unfold outLight outDense reflectCoeff LeanPool.BounceInterface.rFromZRatio transmitCoeff
    LeanPool.BounceInterface.transmit
    crossCoeff
  constructor <;> grind

/-- The inverse step undoes the step, pointwise at every site, whenever `z + 1 ≠ 0`. -/
theorem invStep_step {p : FrontParams}
    (hz : impedance p + 1 ≠ 0) (s : FrontState) : invStep p (step p s) = s := by
  have h := out_involution hz (s.lightIn 0)
    (s.denseIn 0)
  apply FrontState.ext_fields <;> intro i
  · cases i with
    | zero =>
      unfold invStep step
      exact h.1
    | succ k => rfl
  · rfl
  · rfl
  · cases i with
    | zero =>
      unfold invStep step
      exact h.2
    | succ k => rfl

/-- The step undoes the inverse step. -/
theorem step_invStep {p : FrontParams}
    (hz : impedance p + 1 ≠ 0) (s : FrontState) : step p (invStep p s) = s := by
  have h := out_involution hz (s.lightOut 0)
    (s.denseOut 0)
  apply FrontState.ext_fields <;> intro i
  · rfl
  · cases i with
    | zero =>
      unfold step invStep
      exact h.1
    | succ k => rfl
  · cases i with
    | zero =>
      unfold step invStep
      exact h.2
    | succ k => rfl
  · rfl

/--
Inverse evolution undoes evolution after any number of steps: the dynamics loses no
information.
-/
theorem invEvolve_evolve {p : FrontParams}
    (hz : impedance p + 1 ≠ 0) : ∀ (t : Nat)
    (s : FrontState), invEvolve p (evolve p s t) t = s := by
  intro t
  induction t with
  | zero =>
      intro s; rfl
  | succ k ih =>
    intro s
    unfold evolve invEvolve
    rw [invStep_step hz]
    exact ih s

/-- Evolution undoes inverse evolution. -/
theorem evolve_invEvolve {p : FrontParams}
    (hz : impedance p + 1 ≠ 0) : ∀ (t : Nat)
    (s : FrontState), evolve p (invEvolve p s t) t = s := by
  intro t
  induction t with
  | zero =>
      intro s; rfl
  | succ k ih =>
    intro s
    unfold invEvolve evolve
    rw [ih (invStep p s), step_invStep hz]

/-! ## Finite propagation -/

/--
No outgoing signal before arrival: a packet starting `n` sites out on the light side,
with no other field present, has produced no outgoing amplitude anywhere after any `t ≤
n` steps. The front cannot respond before the packet reaches it.
-/
theorem no_early_signal (p : FrontParams) (n : Nat)
    (A : Rat) {t : Nat} (ht : t ≤ n) (k : Nat) :
    (evolve p (spikeState n A) t).lightOut k = 0
      ∧ (evolve p (spikeState n A) t).denseOut k = 0 := by
  by_cases hk : k < t
  · rw [evolve_lightOut_of_lt p _ hk, evolve_denseOut_of_lt p _ hk]
    have hidx : t - 1 - k ≠ n := by omega
    unfold spikeState
    grind [outLight, outDense]
  · have hk2 : t ≤ k := by omega
    rw [evolve_lightOut_of_le p _ hk2, evolve_denseOut_of_le p _ hk2]
    unfold spikeState
    constructor <;> rfl

/--
Arrival time is exact: after `n` steps the packet sits at the incoming site `0`, and
before that the incoming site `0` is still zero.
-/
theorem arrival_exact (p : FrontParams) (n : Nat)
    (A : Rat) : (evolve p (spikeState n A) n).lightIn 0 = A ∧ ∀ t : Nat, t < n →
        (evolve p (spikeState n A) t).lightIn 0 = 0 := by
  constructor
  · rw [evolve_lightIn]
    unfold spikeState
    grind
  · intro t ht
    rw [evolve_lightIn]
    unfold spikeState
    grind

/--
Support expands at most one site per step on the outgoing side: if both initial outgoing
fields vanish past site `m` and both incoming fields vanish past site `m`, then after
`t` steps both outgoing fields vanish past site `m + t`.
-/
theorem support_expands (p : FrontParams)
    (s : FrontState) {m : Nat}
    (hlo : ∀ k, m < k → s.lightOut k = 0)
    (hdo : ∀ k, m < k → s.denseOut k = 0)
    (hli : ∀ k, m < k → s.lightIn k = 0)
    (hdi : ∀ k, m < k → s.denseIn k = 0)
    (t k : Nat) (hk : m + t < k) : (evolve p s t).lightOut k = 0
      ∧ (evolve p s t).denseOut k = 0 := by
  by_cases hkt : k < t
  · rw [evolve_lightOut_of_lt p _ hkt, evolve_denseOut_of_lt p _ hkt]
    have hidx : m < t - 1 - k ∨ t - 1 - k ≤ m := by
      omega
    cases hidx with
    | inl h =>
      rw [hli _ h, hdi _ h]
      exact out_zero _
    | inr h => omega
  · have hk2 : t ≤ k := by omega
    rw [evolve_lightOut_of_le p _ hk2, evolve_denseOut_of_le p _ hk2]
    constructor
    · exact hlo _ (by omega)
    · exact hdo _ (by omega)

/-! ## Segment energy balance -/

/--
Shifted segment sum: summing a field from site `1` to site `N` is the segment sum to `N
+ 1` minus the site-`0` term.
-/
theorem sumTo_shift (f : Nat → Rat) : ∀ N : Nat, sumTo (fun i => f (i + 1)) N
      = sumTo f (N + 1) - f 0 := by
  intro N
  induction N with
  | zero =>
    show (0 : Rat) = (0 + f 0) - f 0
    grind
  | succ k ih =>
    show sumTo (fun i => f (i + 1)) k + f (k + 1)
        = (sumTo f (k + 1) + f (k + 1)) - f 0
    rw [ih]
    grind

/-- Head decomposition of a segment sum: the site-`0` term plus the shifted segment. -/
theorem sumTo_head (f : Nat → Rat) : ∀ N : Nat, sumTo f (N + 1)
      = f 0 + sumTo (fun i => f (i + 1)) N := by
  intro N
  rw [sumTo_shift]
  grind

/-- Segment energy split into its four field sums. -/
theorem segmentEnergy_eq (p : FrontParams)
    (s : FrontState) : ∀ N : Nat, segmentEnergy p s N
      = sumTo (fun i => s.lightIn i * s.lightIn i) N
        + sumTo (fun i => s.lightOut i * s.lightOut i) N
        + (sumTo (fun j => s.denseOut j * s.denseOut j) N
          + sumTo (fun j => s.denseIn j * s.denseIn j) N) / impedance p := by
  intro N
  induction N with
  | zero =>
    unfold segmentEnergy sumTo
    grind
  | succ k ih =>
    have e1 : segmentEnergy p s (k + 1) = segmentEnergy p s k
          + (densityLight s k + densityDense (impedance p) s k) := by
      unfold segmentEnergy
      show (sumTo (densityLight s) k + densityLight s k)
          + (sumTo (densityDense (impedance p) s) k + densityDense (impedance p) s k)
        = (sumTo (densityLight s) k + sumTo (densityDense (impedance p) s) k)
          + (densityLight s k + densityDense (impedance p) s k)
      grind
    rw [e1, ih]
    unfold densityLight densityDense
    show _ + _ = (sumTo (fun i => s.lightIn i * s.lightIn i) k
        + s.lightIn k * s.lightIn k) + (sumTo (fun i => s.lightOut i * s.lightOut i) k
        + s.lightOut k * s.lightOut k)
      + ((sumTo (fun j => s.denseOut j * s.denseOut j) k + s.denseOut k * s.denseOut k)
        + (sumTo (fun j => s.denseIn j * s.denseIn j) k
          + s.denseIn k * s.denseIn k)) / impedance p
    grind

/--
Interface energy identity: outgoing energy at the front equals incoming energy, weighted
by impedance. The interface itself neither creates nor destroys energy; this is what
makes the segment balance exact.
-/
theorem interface_energy {z : Rat} (hz : z ≠ 0)
    (hz1 : z + 1 ≠ 0) (a d : Rat) : outLight z a d * outLight z a d
        + (outDense z a d * outDense z a d) / z = a * a + (d * d) / z := by
  unfold outLight outDense reflectCoeff LeanPool.BounceInterface.rFromZRatio transmitCoeff
    LeanPool.BounceInterface.transmit
    crossCoeff
  grind

/--
One-step segment energy balance. The segment of `N + 1` sites on each side changes
energy by exactly the far-edge boundary terms: incoming energy entering across the far
edges minus outgoing energy leaving. The interface contributes nothing.
-/
theorem segmentEnergy_step {p : FrontParams}
    (hz : impedance p ≠ 0)
    (hz1 : impedance p + 1 ≠ 0) (s : FrontState)
    (N : Nat) : segmentEnergy p (step p s) (N + 1) - segmentEnergy p s (N + 1)
      = (s.lightIn (N + 1) * s.lightIn (N + 1) - s.lightOut N * s.lightOut N)
        + ((s.denseIn (N + 1) * s.denseIn (N + 1) - s.denseOut N * s.denseOut N)
          / impedance p) := by
  have henergy := interface_energy hz hz1
    (s.lightIn 0) (s.denseIn 0)
  rw [segmentEnergy_eq, segmentEnergy_eq]
  have hli : sumTo (fun i => (step p s).lightIn i * (step p s).lightIn i) (N + 1)
      = sumTo (fun i => s.lightIn i * s.lightIn i)
          (N + 2) - s.lightIn 0 * s.lightIn 0 := by
    have h := sumTo_shift
      (fun i => s.lightIn i * s.lightIn i) (N + 1)
    unfold step
    grind
  have hlo : sumTo (fun i => (step p s).lightOut i * (step p s).lightOut i) (N + 1)
      = outLight (impedance p) (s.lightIn 0)
            (s.denseIn 0) * outLight (impedance p) (s.lightIn 0)
            (s.denseIn 0) + sumTo (fun i => s.lightOut i * s.lightOut i) N := by
    rw [sumTo_head]
    congr 1
  have hdo : sumTo (fun j => (step p s).denseOut j * (step p s).denseOut j) (N + 1)
      = outDense (impedance p) (s.lightIn 0)
            (s.denseIn 0) * outDense (impedance p) (s.lightIn 0)
            (s.denseIn 0) + sumTo (fun j => s.denseOut j * s.denseOut j)
            N := by
    rw [sumTo_head]
    congr 1
  have hdi : sumTo (fun j => (step p s).denseIn j * (step p s).denseIn j) (N + 1)
      = sumTo (fun j => s.denseIn j * s.denseIn j)
          (N + 2) - s.denseIn 0 * s.denseIn 0 := by
    have h := sumTo_shift
      (fun j => s.denseIn j * s.denseIn j) (N + 1)
    unfold step
    grind
  rw [hli, hlo, hdo, hdi]
  show _ - (sumTo (fun i => s.lightIn i * s.lightIn i)
        (N + 1) + sumTo (fun i => s.lightOut i * s.lightOut i)
        (N + 1) + (sumTo (fun j => s.denseOut j * s.denseOut j)
          (N + 1) + sumTo (fun j => s.denseIn j * s.denseIn j)
          (N + 1)) / impedance p) = _
  have e1 : sumTo (fun i => s.lightIn i * s.lightIn i)
        (N + 2) = sumTo (fun i => s.lightIn i * s.lightIn i)
          (N + 1) + s.lightIn (N + 1) * s.lightIn (N + 1) := rfl
  have e2 : sumTo (fun i => s.lightOut i * s.lightOut i)
        (N + 1) = sumTo (fun i => s.lightOut i * s.lightOut i) N
        + s.lightOut N * s.lightOut N := rfl
  have e3 : sumTo (fun j => s.denseOut j * s.denseOut j)
        (N + 1) = sumTo (fun j => s.denseOut j * s.denseOut j) N
        + s.denseOut N * s.denseOut N := rfl
  have e4 : sumTo (fun j => s.denseIn j * s.denseIn j)
        (N + 2) = sumTo (fun j => s.denseIn j * s.denseIn j)
          (N + 1) + s.denseIn (N + 1) * s.denseIn (N + 1) := rfl
  have e5 : sumTo (fun j => s.denseIn j * s.denseIn j)
        (N + 1) = sumTo (fun j => s.denseIn j * s.denseIn j) N
        + s.denseIn N * s.denseIn N := rfl
  rw [e1, e2, e3, e4, e5]
  grind

/--
A segment containing the support conserves energy through one step: if the far-edge
incoming and outgoing amplitudes all vanish, segment energy is unchanged.
-/
theorem segmentEnergy_step_conserved
    {p : FrontParams} (hz : impedance p ≠ 0)
    (hz1 : impedance p + 1 ≠ 0) (s : FrontState)
    (N : Nat)
    (h1 : s.lightIn (N + 1) = 0)
    (h2 : s.lightOut N = 0)
    (h3 : s.denseIn (N + 1) = 0)
    (h4 : s.denseOut N = 0) : segmentEnergy p (step p s) (N + 1)
      = segmentEnergy p s (N + 1) := by
  have h := segmentEnergy_step hz hz1 s N
  rw [h1, h2, h3, h4] at h
  grind

end

end LeanPool.ColdFrontEvolution
