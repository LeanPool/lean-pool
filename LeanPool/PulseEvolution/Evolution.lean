/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PulseEvolution.Basic

/-!
# The evolution: one kick-drift step, iterated

Candidate model only. Claims only what Lean proves.

The dynamics is the kick-drift step:
velocities are kicked by the bond forces at the current
-/

namespace LeanPool.PulseEvolution

public section

theorem chainState_eq {s t : ChainState}
    (hx : ∀ i, s.x i = t.x i) (hv : ∀ i, s.v i = t.v i) : s = t := by
  cases s with
  | mk sx sv =>
    cases t with
    | mk tx tv =>
      have heqx : sx = tx := funext hx
      have heqv : sv = tv := funext hv
      cases heqx
      cases heqv
      rfl

/-- Apply one force kick to a site velocity. -/
@[expose] def kickVelocity (p : ChainParams) (velocity force : Rat) : Rat :=
  velocity + (p.dt / p.mass) * force

/-- Velocity of site `i` after the unforced kick. -/
@[expose] def stepVel (p : ChainParams) (s : ChainState) (i : Nat) : Rat :=
  kickVelocity p (s.v i) (forceAt p s i)

/-- Kick with the specified total force field, then drift with the new velocities. -/
@[expose] def kickDriftWithForce (p : ChainParams) (s : ChainState) (forces : Nat → Rat) :
    ChainState :=
  let velocities i := kickVelocity p (s.v i) (forces i)
  ⟨fun i => s.x i + p.dt * velocities i, velocities⟩

/-- The kick–drift step with only the internal chain forces. -/
@[expose] def stepState (p : ChainParams) (s : ChainState) : ChainState :=
  kickDriftWithForce p s (forceAt p s)

/-- `t` steps of evolution, by recursion on `t`. -/
@[expose] def evolve (p : ChainParams) (s : ChainState) :
    Nat → ChainState
  | 0 => s
  | t + 1 => stepState p (evolve p s t)

/-- Explicit inverse step. Given the post-step state,
the pre-step displacement is `x - dt * v` (the drift
used the post-step velocity), and the pre-step velocity
is `v` minus the kick computed at that displacement. -/
@[expose] def invStepState (p : ChainParams) (s : ChainState) : ChainState :=
  ⟨fun i => s.x i - p.dt * s.v i,
   fun i => s.v i - (p.dt / p.mass)
     * forceAt p ⟨fun j => s.x j - p.dt * s.v j, s.v⟩ i⟩

/-- Driven step: like `stepState`, but a constant
external force `G` also acts at site `0` during the
kick. This is the driven-end variant whose momentum
deposit is exact and attained. -/
@[expose] def drivenStepState (p : ChainParams) (G : Rat) (s : ChainState) : ChainState :=
  kickDriftWithForce p s fun i => forceAt p s i + if i = 0 then G else 0

/-- `t` driven steps at constant end force `G`. -/
@[expose] def drivenEvolve (p : ChainParams) (G : Rat)
    (s : ChainState) : Nat → ChainState
  | 0 => s
  | t + 1 => drivenStepState p G (drivenEvolve p G s t)

theorem evolve_succ (p : ChainParams) (s : ChainState)
    (t : Nat) :
    evolve p s (t + 1) = stepState p (evolve p s t) := rfl

theorem drivenEvolve_zero (p : ChainParams) (G : Rat)
    (s : ChainState) : drivenEvolve p G s 0 = s := rfl

theorem drivenEvolve_succ (p : ChainParams) (G : Rat)
    (s : ChainState) (t : Nat) :
    drivenEvolve p G s (t + 1)
      = drivenStepState p G (drivenEvolve p G s t) := rfl

/-- Evolution composes: `t + u` steps is `u` steps
after `t` steps. -/
theorem evolve_add (p : ChainParams) (s : ChainState) (t u : Nat) : evolve p s (t + u) = evolve
    p (evolve p s t) u := by
  induction u with
  | zero => simp [evolve]
  | succ u ih =>
    have e1 : t + (u + 1) = (t + u) + 1 := by omega
    rw [e1, evolve_succ, ih, evolve_succ]

/-! ## Momentum through the evolution

The total force telescopes to the absent end bond, so
the kick changes total momentum by exactly zero, at
every step, for every state. This is a statement about
evolved states, not an identity on arbitrary states:
the centre-of-mass velocity of `evolve p s t` equals
that of `s` for all `t`. -/

theorem force_sum_zero (p : ChainParams) (s : ChainState) : sumTo (forceAt p s) p.sites = 0 :=
    by
  cases hn : p.sites with
  | zero => simp [sumTo]
  | succ n =>
    have h := sumTo_bond_diff (bondAt p s) n
    have hend : bondAt p s n = 0 :=
      bondAt_of_absent (by omega)
    have hcong : sumTo (forceAt p s) (n + 1) = sumTo (fun i => bondAt p s i - prevBond (bondAt p
        s) i) (n + 1) := by
      apply sumTo_congr
      intro i _
      rfl
    rw [hcong, h, hend]

theorem velocity_sum_step {p : ChainParams} (s : ChainState) : sumTo (stepState p s).v p.sites =
    sumTo s.v p.sites := by
  have hcong : sumTo (stepState p s).v p.sites = sumTo (fun i => s.v i + (p.dt / p.mass) *
      forceAt p s i) p.sites := by
    apply sumTo_congr
    intro i _
    rfl
  rw [hcong, sumTo_add, sumTo_mul_left, force_sum_zero]
  grind

theorem momentum_step {p : ChainParams} (s : ChainState) : momentum p (stepState p s) = momentum
    p s := by
  unfold momentum
  rw [velocity_sum_step s]

/-- Main: total momentum is preserved through any
number of evolution steps, for every initial state. -/
theorem momentum_evolve_preserved {p : ChainParams} (s : ChainState) (t : Nat) : momentum p
    (evolve p s t) = momentum p s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve_succ, momentum_step, ih]

theorem comVelocity_step {p : ChainParams} (s : ChainState) : comVelocity p (stepState p s) =
    comVelocity p s := by
  unfold comVelocity
  rw [momentum_step s]

theorem comVelocity_evolve {p : ChainParams} (s : ChainState) (t : Nat) : comVelocity p (evolve
    p s t) = comVelocity p s := by
  unfold comVelocity
  rw [momentum_evolve_preserved s t]

/-! ## Rigid translation is an exact solution -/

theorem forceAt_of_uniform_x {p : ChainParams} {s : ChainState} {a : Rat} (hx : ∀ i : Nat, s.x i
    = a) (i : Nat) : forceAt p s i = 0 := by
  have hb : ∀ j : Nat, bondAt p s j = 0 := by
    intro j
    unfold bondAt stretchAt bondDifference
    rw [hx (j + 1), hx j]
    split <;> grind
  unfold forceAt
  rw [hb i]
  cases i with
  | zero =>
    have hprev : prevBond (bondAt p s) 0 = 0 := rfl
    rw [hprev]; grind
  | succ j =>
    have hprev : prevBond (bondAt p s) (j + 1)
        = bondAt p s j := rfl
    rw [hprev, hb j]; grind

theorem forceAt_rigid (p : ChainParams) (a V : Rat) (i : Nat) : forceAt p (rigidState a V) i = 0
    :=
  forceAt_of_uniform_x (fun _ => rfl) i

theorem stepVel_rigid (p : ChainParams) (a V : Rat) (i : Nat) : stepVel p (rigidState a V) i = V
    := by
  unfold stepVel kickVelocity
  have hv : (rigidState a V).v i = V := rfl
  rw [hv, forceAt_rigid]; grind

/-- The coordinates of rigid translation evolve exactly for every chain parameter. -/
theorem rigid_evolve_pointwise {p : ChainParams} (a V : Rat) (t : Nat) :
    ∀ i : Nat, (evolve p (rigidState a V) t).x i = a + (t : Rat) * p.dt * V ∧
      (evolve p (rigidState a V) t).v i = V := by
  induction t with
  | zero =>
    intro i
    constructor <;> simp [evolve, rigidState] <;> grind
  | succ t ih =>
    intro i
    have hx : ∀ j : Nat, (evolve p (rigidState a V) t).x j = a + (t : Rat) * p.dt * V :=
      fun j => (ih j).1
    have hv : ∀ j : Nat, (evolve p (rigidState a V) t).v j = V :=
      fun j => (ih j).2
    have hforce : forceAt p (evolve p (rigidState a V) t) i = 0 :=
      forceAt_of_uniform_x hx i
    constructor
    · show (evolve p (rigidState a V) t).x i
          + p.dt * stepVel p (evolve p (rigidState a V) t) i
        = a + ((t + 1 : Nat) : Rat) * p.dt * V
      unfold stepVel kickVelocity
      rw [hx i, hv i, hforce]
      have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by
        grind
      rw [hcast]; grind
    · show stepVel p (evolve p (rigidState a V) t) i = V
      unfold stepVel kickVelocity
      rw [hv i, hforce]; grind

/-- Main: rigid translation evolves exactly. After `t`
steps every site sits at displacement `a + t * dt * V`
moving at velocity `V`, and the centre-of-mass
velocity of the evolved state is `V` (when the total
mass is nonzero). The recoil velocity is therefore
attained by an explicit evolved state, not merely
named by a formula. -/
theorem rigid_exact_evolution {p : ChainParams} (a V : Rat) (hM : totalMass p ≠ 0) (t : Nat) :
    (∀ i : Nat, (evolve p (rigidState a V) t).x i = a + (t : Rat) * p.dt * V ∧ (evolve p
    (rigidState a V) t).v i = V) ∧ comVelocity p (evolve p (rigidState a V) t) = V := by
  refine ⟨rigid_evolve_pointwise a V t, ?_⟩
  rw [comVelocity_evolve _ t, comVelocity_rigid a V hM]

theorem rigid_momentum_evolve {p : ChainParams} (a V : Rat) (t : Nat) : momentum p (evolve p
    (rigidState a V) t) = totalMass p * V := by
  rw [momentum_evolve_preserved _ t, momentum_rigid]

/-! ## Finite propagation and free drift outside

A site whose neighbours are all quiet feels no force.
So quietness beyond a front retreats by at most one
site per step: after `t` steps, sites past `r + t` are
still exactly at rest at their initial displacement.
An impulse deposited at site `0` has therefore touched
no site past `t` after `t` steps. -/

theorem forceAt_of_quiet {p : ChainParams} {s : ChainState} {r : Nat} {a : Rat} (hq :
    QuietBeyond s r a) {i : Nat} (hi : r + 1 ≤ i) : forceAt p s i = 0 := by
  cases i with
  | zero => omega
  | succ j =>
    have hj : r ≤ j := by omega
    have hj1 : r ≤ j + 1 := by omega
    have hj2 : r ≤ j + 2 := by omega
    unfold forceAt
    have hb1 : bondAt p s (j + 1) = 0 := by
      unfold bondAt stretchAt bondDifference
      split
      · rw [(hq (j + 2) hj2).1, (hq (j + 1) hj1).1]; grind
      · grind
    have hb0 : bondAt p s j = 0 := by
      unfold bondAt stretchAt bondDifference
      split
      · rw [(hq (j + 1) hj1).1, (hq j hj).1]; grind
      · grind
    have hprev : prevBond (bondAt p s) (j + 1)
        = bondAt p s j := rfl
    rw [hb1, hprev, hb0]; grind

theorem quietBeyond_step {p : ChainParams} {s : ChainState} {r : Nat} {a : Rat} (hq :
    QuietBeyond s r a) : QuietBeyond (stepState p s) (r + 1) a := by
  intro i hi
  have hforce : forceAt p s i = 0 := forceAt_of_quiet hq hi
  have hqi := hq i (by omega)
  constructor
  · show s.x i + p.dt * stepVel p s i = a
    unfold stepVel kickVelocity
    rw [hqi.1, hqi.2, hforce]; grind
  · show stepVel p s i = 0
    unfold stepVel kickVelocity
    rw [hqi.2, hforce]; grind

theorem quietBeyond_evolve {p : ChainParams} {s : ChainState} {r : Nat} {a : Rat} (hq :
    QuietBeyond s r a) (t : Nat) : QuietBeyond (evolve p s t) (r + t) a := by
  induction t with
  | zero => simpa [evolve] using hq
  | succ t ih =>
    have e1 : r + (t + 1) = (r + t) + 1 := by omega
    rw [e1, evolve_succ]
    exact quietBeyond_step ih

theorem quietBeyond_impulse (a vel : Rat) : QuietBeyond (impulseState a 0 vel) 1 a := by
  intro i hi
  constructor
  · rfl
  · show (if i = 0 then vel else 0) = 0
    rw [ite_eq_right (by omega : ¬ i = 0)]

/-- Main: finite propagation of a deposited impulse.
After `t` steps of evolution from an impulse deposited
at site `0`, every site past `t` is still exactly at
its initial displacement and exactly at rest. The
disturbance front moves at most one site per step, so
the recoil is attained by a state whose far sites have
not yet moved at all. -/
theorem finite_propagation_impulse {p : ChainParams} (a vel : Rat) (t : Nat) : ∀ i : Nat, t < i
    → (evolve p (impulseState a 0 vel) t).x i = a ∧ (evolve p (impulseState a 0 vel) t).v i = 0
    := by
  intro i hi
  have hq := quietBeyond_evolve (p := p) (quietBeyond_impulse a vel) t
  exact hq i (by omega)

theorem forceAt_of_ge_sites {p : ChainParams} (s : ChainState) {i : Nat} (hi : p.sites ≤ i) :
    forceAt p s i = 0 := by
  unfold forceAt
  have hb : bondAt p s i = 0 :=
    bondAt_of_absent (by omega)
  cases i with
  | zero =>
    have hprev : prevBond (bondAt p s) 0 = 0 := rfl
    rw [hb, hprev]; grind
  | succ j =>
    have hprev : prevBond (bondAt p s) (j + 1) = bondAt p s j := rfl
    have hb0 : bondAt p s j = 0 :=
      bondAt_of_absent (by omega)
    rw [hb, hprev, hb0]; grind

theorem evolve_outside {p : ChainParams} (s : ChainState) {i : Nat} (hi : p.sites ≤ i) (t : Nat)
    : (evolve p s t).v i = s.v i ∧ (evolve p s t).x i = s.x i + (t : Rat) * p.dt * s.v i := by
  induction t with
  | zero => constructor <;> simp [evolve] <;> grind
  | succ t ih =>
    have hforce : forceAt p (evolve p s t) i = 0 :=
      forceAt_of_ge_sites _ hi
    constructor
    · show stepVel p (evolve p s t) i = s.v i
      unfold stepVel kickVelocity
      rw [ih.1, hforce]; grind
    · show (evolve p s t).x i
          + p.dt * stepVel p (evolve p s t) i
        = s.x i + ((t + 1 : Nat) : Rat) * p.dt * s.v i
      unfold stepVel kickVelocity
      rw [ih.1, ih.2, hforce]
      have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by
        grind
      rw [hcast]; grind

/-! ## The step is invertible

The kick-drift step has an explicit inverse, so the
evolution loses no information: every evolved state
has exactly one preimage, reached by `invStepState`.
Attainment is therefore a property of the initial data,
not of a many-to-one collapse. -/

/-- Main: `invStepState` is a two-sided inverse of
`stepState`, pointwise at every site, with no
hypotheses on the parameters. -/
theorem step_invertible (p : ChainParams) (s : ChainState) : (∀ i : Nat, (stepState p
    (invStepState p s)).x i = s.x i ∧ (stepState p (invStepState p s)).v i = s.v i) ∧ (∀ i :
    Nat, (invStepState p (stepState p s)).x i = s.x i ∧ (invStepState p (stepState p s)).v i =
    s.v i) := by
  constructor
  · intro i
    have hforce : forceAt p (invStepState p s) i = forceAt p ⟨fun j => s.x j - p.dt * s.v j,
        s.v⟩ i :=
      forceAt_congr_x (fun _ => rfl) i
    constructor
    · show (s.x i - p.dt * s.v i)
          + p.dt * stepVel p (invStepState p s) i = s.x i
      unfold stepVel kickVelocity
      have hv : (invStepState p s).v i = s.v i - (p.dt / p.mass) * forceAt p ⟨fun j => s.x j -
          p.dt * s.v j, s.v⟩ i :=
        rfl
      rw [hv, hforce]; grind
    · show stepVel p (invStepState p s) i = s.v i
      unfold stepVel kickVelocity
      have hv : (invStepState p s).v i = s.v i - (p.dt / p.mass) * forceAt p ⟨fun j => s.x j -
          p.dt * s.v j, s.v⟩ i :=
        rfl
      rw [hv, hforce]; grind
  · intro i
    constructor
    · show (s.x i + p.dt * stepVel p s i)
          - p.dt * stepVel p s i = s.x i
      grind
    · show stepVel p s i - (p.dt / p.mass)
          * forceAt p ⟨fun j => (s.x j + p.dt * stepVel p s j)
              - p.dt * stepVel p s j, stepVel p s⟩ i
        = s.v i
      have hforce : forceAt p ⟨fun j => (s.x j + p.dt * stepVel p s j) - p.dt * stepVel p s j,
          stepVel p s⟩ i = forceAt p s i := by
        apply forceAt_congr_x
        intro j
        grind
      rw [hforce]
      unfold stepVel kickVelocity
      grind

/-! ## Driven end: exact momentum deposit

With a constant external force `G` at site `0`, each
step deposits exactly `dt * G` of momentum: the
internal forces still telescope away and only the
driver's impulse survives. After `t` steps the deposit
is exactly `t * dt * G`, attained, with no leak term
to bound. -/

theorem momentum_drivenStep {p : ChainParams} (G : Rat) (s : ChainState) (hm : p.mass ≠ 0) (hn :
    0 < p.sites) : momentum p (drivenStepState p G s) = momentum p s + p.dt * G := by
  have hcong : sumTo (drivenStepState p G s).v p.sites = sumTo (fun i => s.v i + (p.dt / p.mass)
      * (forceAt p s i + if i = 0 then G else 0)) p.sites := by
    apply sumTo_congr
    intro i _
    rfl
  have hsplit : sumTo (fun i => s.v i + (p.dt / p.mass) * (forceAt p s i + if i = 0 then G else
      0)) p.sites = sumTo s.v p.sites + (p.dt / p.mass) * (sumTo (forceAt p s) p.sites + G) :=
      by
    have e1 : ∀ i : Nat, s.v i + (p.dt / p.mass) * (forceAt p s i + if i = 0 then G else 0) =
        s.v i + ((p.dt / p.mass) * forceAt p s i + (p.dt / p.mass) * (if i = 0 then G else 0))
        := by
      intro i; grind
    rw [sumTo_congr (fun i _ => e1 i), sumTo_add, sumTo_add,
      sumTo_mul_left, sumTo_mul_left,
      sumTo_indicator 0 G p.sites, ite_eq_left hn]
    grind
  unfold momentum
  rw [hcong, hsplit, force_sum_zero]
  grind

theorem momentum_drivenEvolve {p : ChainParams} (G : Rat) (s : ChainState) (hm : p.mass ≠ 0) (hn
    : 0 < p.sites) (t : Nat) : momentum p (drivenEvolve p G s t) = momentum p s + (t : Rat) *
    p.dt * G := by
  induction t with
  | zero => simp [drivenEvolve] <;> grind
  | succ t ih =>
    rw [drivenEvolve_succ, momentum_drivenStep G _ hm hn, ih]
    have hcast : ((t + 1 : Nat) : Rat) = (t : Rat) + 1 := by
      grind
    rw [hcast]; grind

theorem drivenStepState_zero_force (p : ChainParams) (s : ChainState) :
    drivenStepState p 0 s = stepState p s := by
  have hforce : (fun i : Nat => forceAt p s i + if i = 0 then 0 else 0) = forceAt p s := by
    funext i
    by_cases hi : i = 0 <;> simp [hi] <;> grind
  unfold drivenStepState stepState
  rw [hforce]

theorem drivenEvolve_zero_force {p : ChainParams} (s : ChainState) (t : Nat) : ∀ i : Nat,
    (drivenEvolve p 0 s t).x i = (evolve p s t).x i ∧
      (drivenEvolve p 0 s t).v i = (evolve p s t).v i := by
  have hstate : drivenEvolve p 0 s t = evolve p s t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [drivenEvolve_succ, evolve_succ, drivenStepState_zero_force, ih]
  rw [hstate]
  intro i
  exact ⟨rfl, rfl⟩

/-! ## Scaling covariance -/

theorem bondAt_scale (p : ChainParams) (c : Rat) (s : ChainState) (i : Nat) : bondAt p
    (scaleState c s) i = c * bondAt p s i := by
  unfold bondAt stretchAt bondDifference scaleState
  split <;> grind

theorem forceAt_scale (p : ChainParams) (c : Rat) (s : ChainState) (i : Nat) : forceAt p
    (scaleState c s) i = c * forceAt p s i := by
  unfold forceAt
  rw [bondAt_scale]
  cases i with
  | zero =>
    have h1 : prevBond (bondAt p (scaleState c s)) 0 = 0 := rfl
    have h2 : prevBond (bondAt p s) 0 = 0 := rfl
    rw [h1, h2]; grind
  | succ j =>
    have h1 : prevBond (bondAt p (scaleState c s)) (j + 1)
        = bondAt p (scaleState c s) j := rfl
    have h2 : prevBond (bondAt p s) (j + 1)
        = bondAt p s j := rfl
    rw [h1, h2, bondAt_scale]; grind

theorem stepState_scale (p : ChainParams) (c : Rat) (s : ChainState) (i : Nat) : (stepState p
    (scaleState c s)).x i = c * (stepState p s).x i ∧ (stepState p (scaleState c s)).v i = c *
    (stepState p s).v i := by
  constructor
  · show c * s.x i + p.dt * stepVel p (scaleState c s) i
        = c * (s.x i + p.dt * stepVel p s i)
    unfold stepVel kickVelocity
    have hv : (scaleState c s).v i = c * s.v i := rfl
    rw [hv, forceAt_scale]; grind
  · show stepVel p (scaleState c s) i
        = c * stepVel p s i
    unfold stepVel kickVelocity
    have hv : (scaleState c s).v i = c * s.v i := rfl
    rw [hv, forceAt_scale]; grind

theorem evolve_scale (p : ChainParams) (c : Rat) (s : ChainState) (t : Nat) : ∀ i : Nat,
    (evolve p (scaleState c s) t).x i = c * (evolve p s t).x i ∧
      (evolve p (scaleState c s) t).v i = c * (evolve p s t).v i := by
  induction t with
  | zero => intro i; exact ⟨rfl, rfl⟩
  | succ t ih =>
    have hstate : evolve p (scaleState c s) t = scaleState c (evolve p s t) :=
      chainState_eq (fun i => (ih i).1) (fun i => (ih i).2)
    intro i
    rw [evolve_succ, evolve_succ, hstate]
    exact stepState_scale p c (evolve p s t) i

theorem momentum_scale (p : ChainParams) (c : Rat) (s : ChainState) : momentum p (scaleState c
    s) = c * momentum p s := by
  unfold momentum scaleState
  rw [sumTo_mul_left]; grind

/-! ## Affine prestress: end forces

An affinely displaced chain has every bond stretched
by `d`. Interior sites feel cancelling tensions; the
two end sites feel `+stiffness * d` and
`-stiffness * d`. So a prestressed chain is not a rigid
solution: its end velocities change in the first step
unless `stiffness * d = 0`. -/

theorem bondAt_affine {p : ChainParams} (a d V : Rat) {i : Nat} (hi : i + 1 < p.sites) : bondAt
    p (affineState a d V) i = p.stiffness * d := by
  rw [bondAt_eq hi]
  show p.stiffness * ((a + ((i + 1 : Nat) : Rat) * d)
      - (a + (i : Rat) * d)) = p.stiffness * d
  have hcast : ((i + 1 : Nat) : Rat) = (i : Rat) + 1 := by
    grind
  rw [hcast]; grind

/-- Main: affine prestress forces. Interior force is
`0`, the left end force is `stiffness * d`, the right
end force (site `j + 1` when `j + 2 = sites`) is
`-stiffness * d`, and when `stiffness * d ≠ 0` and
`dt ≠ 0` the left end velocity genuinely changes in
one step: prestress is not rigid motion. -/
theorem affine_prestress_end_forces {p : ChainParams} (a d V : Rat) : (∀ i : Nat, 0 < i → i + 1
    < p.sites → forceAt p (affineState a d V) i = 0) ∧ (1 < p.sites → forceAt p (affineState a d
    V) 0 = p.stiffness * d) ∧ (∀ j : Nat, j + 2 = p.sites → forceAt p (affineState a d V) (j +
    1) = -(p.stiffness * d)) ∧ (1 < p.sites → p.stiffness * d ≠ 0 → p.dt ≠ 0 → p.mass ≠ 0 →
    (stepState p (affineState a d V)).v 0 ≠ V) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi0 hi1
    cases i with
    | zero => omega
    | succ j =>
      unfold forceAt
      have hprev : prevBond (bondAt p (affineState a d V)) (j + 1)
          = bondAt p (affineState a d V) j := rfl
      rw [hprev, bondAt_affine a d V hi1,
        bondAt_affine a d V (by omega : j + 1 < p.sites)]
      grind
  · intro hn
    unfold forceAt
    have hprev : prevBond (bondAt p (affineState a d V)) 0 = 0 := rfl
    rw [hprev, bondAt_affine a d V (by omega)]; grind
  · intro j hj
    unfold forceAt
    have hprev : prevBond (bondAt p (affineState a d V)) (j + 1)
        = bondAt p (affineState a d V) j := rfl
    have hend : bondAt p (affineState a d V) (j + 1) = 0 :=
      bondAt_of_absent (by omega)
    rw [hprev, hend, bondAt_affine a d V (by omega)]; grind
  · intro hn hkd hdt hm hcontra
    have hforce : forceAt p (affineState a d V) 0 = p.stiffness * d := by
      unfold forceAt
      have hprev : prevBond (bondAt p (affineState a d V)) 0 = 0 := rfl
      rw [hprev, bondAt_affine a d V (by omega)]; grind
    have hv : (stepState p (affineState a d V)).v 0
        = V + (p.dt / p.mass) * (p.stiffness * d) := by
      show stepVel p (affineState a d V) 0 = _
      unfold stepVel kickVelocity
      have hv0 : (affineState a d V).v 0 = V := rfl
      rw [hv0, hforce]
    rw [hv] at hcontra
    have hzero : (p.dt / p.mass) * (p.stiffness * d) = 0 := by
      grind
    have hdtm : p.dt / p.mass ≠ 0 := by grind
    grind

theorem affine_flat_iff {p : ChainParams} (a d V : Rat) (hn : 1 < p.sites) : FlatOn p
    (affineState a d V) ↔ d = 0 := by
  constructor
  · intro hflat
    have h := hflat 0 (by omega)
    have h' : (a + ((0 + 1 : Nat) : Rat) * d)
        = a + (0 : Rat) * d := h
    grind
  · intro hd i _
    show a + ((i + 1 : Nat) : Rat) * d = a + (i : Rat) * d
    rw [hd]; grind

end

end LeanPool.PulseEvolution
