/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PulseEvolution.Evolution

/-!
# Attainment: evolved states that attain the recoil

Candidate model only. Claims only what Lean proves.

This is the module the whole project exists for. A
recoil formula on an arbitrary state attains nothing;
-/

namespace LeanPool.PulseEvolution

public section

theorem velocity_sum_impulse {p : ChainParams} (a : Rat) {site : Nat} (vel : Rat) (hsite : site
    < p.sites) : sumTo (impulseState a site vel).v p.sites = vel := by
  have hcong : sumTo (impulseState a site vel).v p.sites = sumTo (fun i => if i = site then vel
      else 0) p.sites := by
    apply sumTo_congr
    intro i _
    rfl
  rw [hcong, sumTo_indicator, ite_eq_left hsite]

theorem momentum_impulse {p : ChainParams} (a : Rat) {site : Nat} (vel : Rat) (hsite : site <
    p.sites) : momentum p (impulseState a site vel) = p.mass * vel := by
  unfold momentum
  rw [velocity_sum_impulse a vel hsite]

theorem momentum_impulse_outside {p : ChainParams} (a : Rat) {site : Nat} (vel : Rat) (hsite :
    p.sites ≤ site) : momentum p (impulseState a site vel) = 0 := by
  unfold momentum
  have hcong : sumTo (impulseState a site vel).v p.sites = sumTo (fun i => if i = site then vel
      else 0) p.sites := by
    apply sumTo_congr
    intro i _
    rfl
  rw [hcong, sumTo_indicator,
    ite_eq_right (by omega : ¬ site < p.sites)]
  grind

/-- Main: impulse-deposit attainment. Deposit velocity
`-pulse / mass` at any one chain site, all other sites
at rest, all displacements equal. Then at *every* step
`t` of the free evolution the total momentum is exactly
`-pulse` and the centre-of-mass velocity is exactly the
recoil velocity `-pulse / M`. The recoil is attained by
the evolved state, for all `t`, not just named. -/
theorem impulse_recoil_attainment {p : ChainParams} (a pulse : Rat) {site : Nat} (hsite : site <
    p.sites) (hm : p.mass ≠ 0) (t : Nat) : momentum p (evolve p (impulseState a site (-pulse /
    p.mass)) t) = -pulse ∧ comVelocity p (evolve p (impulseState a site (-pulse / p.mass)) t) =
    recoilVelocity pulse (totalMass p) := by
  have hmom : momentum p (impulseState a site (-pulse / p.mass)) = -pulse := by
    rw [momentum_impulse a _ hsite]
    grind
  constructor
  · rw [momentum_evolve_preserved, hmom]
  · unfold comVelocity recoilVelocity
    rw [momentum_evolve_preserved, hmom]
    grind

theorem rigid_recoil_attainment {p : ChainParams} (a pulse : Rat) (hM : totalMass p ≠ 0) (t :
    Nat) : momentum p (evolve p (rigidState a (recoilVelocity pulse (totalMass p))) t) = -pulse
    ∧ comVelocity p (evolve p (rigidState a (recoilVelocity pulse (totalMass p))) t) =
    recoilVelocity pulse (totalMass p) := by
  constructor
  · rw [rigid_momentum_evolve]
    unfold recoilVelocity
    grind
  · rw [comVelocity_evolve, comVelocity_rigid _ _ hM]

/-- Main: attainment is not unique. When the chain has
at least two sites and the pulse is nonzero, the rigid
state and the single-site impulse state both evolve
with centre-of-mass velocity exactly `-pulse / M`, yet
their site-`1` velocities differ at every step zero
(the rigid site moves, the impulse site is at rest), so
two genuinely different evolved histories attain the
same recoil. -/
theorem attainment_nonunique {p : ChainParams} (a pulse : Rat) (hn : 1 < p.sites) (hm : p.mass ≠
    0) (hpulse : pulse ≠ 0) (t : Nat) : comVelocity p (evolve p (rigidState a (recoilVelocity
    pulse (totalMass p))) t) = recoilVelocity pulse (totalMass p) ∧ comVelocity p (evolve p
    (impulseState a 0 (-pulse / p.mass)) t) = recoilVelocity pulse (totalMass p) ∧ (rigidState a
    (recoilVelocity pulse (totalMass p))).v 1 ≠ (impulseState a 0 (-pulse / p.mass)).v 1 := by
  have hM : totalMass p ≠ 0 :=
    totalMass_ne_zero hm (by omega)
  refine ⟨(rigid_recoil_attainment a pulse hM t).2,
    (impulse_recoil_attainment a pulse (by omega) hm t).2, ?_⟩
  show recoilVelocity pulse (totalMass p)
      ≠ (if 1 = 0 then -pulse / p.mass else 0)
  rw [ite_eq_right (by omega : ¬ (1 : Nat) = 0)]
  unfold recoilVelocity
  grind

/-- Main: the attainment condition, exactly. For any
initial state and any step count, the evolved
centre-of-mass velocity equals the recoil velocity
`-pulse / M` if and only if the initial total momentum
is `-pulse`. Evolution neither creates nor destroys
attainment; the condition on the initial data is both
necessary and sufficient. -/
theorem recoil_attainment_iff {p : ChainParams} (s : ChainState) (pulse : Rat) (hM : totalMass p
    ≠ 0) (t : Nat) : comVelocity p (evolve p s t) = recoilVelocity pulse (totalMass p) ↔
    momentum p s = -pulse := by
  unfold comVelocity recoilVelocity
  rw [momentum_evolve_preserved]
  constructor
  · intro h
    grind
  · intro h
    rw [h]; grind

theorem no_attainment_of_wrong_momentum {p : ChainParams} (s : ChainState) (pulse : Rat) (hM :
    totalMass p ≠ 0) (h : momentum p s ≠ -pulse) (t : Nat) : comVelocity p (evolve p s t) ≠
    recoilVelocity pulse (totalMass p) := by
  intro hcontra
  exact h ((recoil_attainment_iff s pulse hM t).mp hcontra)

/-- Main: driven attainment by explicit construction.
For any prescribed positive step count `t`, nonzero
step length, and any initial state, the constant
end force `G = (-pulse - momentum s) / (t * dt)`
drives the chain to total momentum exactly `-pulse`
and centre-of-mass velocity exactly `-pulse / M`
after `t` driven steps. The required force is
exhibited, and the attainment is exact. -/
theorem driven_recoil_attainment {p : ChainParams} (s : ChainState) (pulse : Rat) (hm : p.mass ≠
    0) (hn : 0 < p.sites) {t : Nat} (ht : (t : Rat) ≠ 0) (hdt : p.dt ≠ 0) : ∃ G : Rat, G =
    (-pulse - momentum p s) / ((t : Rat) * p.dt) ∧ momentum p (drivenEvolve p G s t) = -pulse ∧
    comVelocity p (drivenEvolve p G s t) = recoilVelocity pulse (totalMass p) := by
  refine ⟨(-pulse - momentum p s) / ((t : Rat) * p.dt),
    rfl, ?_, ?_⟩
  · rw [momentum_drivenEvolve _ s hm hn t]
    grind
  · unfold comVelocity recoilVelocity
    rw [momentum_drivenEvolve _ s hm hn t]
    have hM : totalMass p ≠ 0 :=
      totalMass_ne_zero hm (by omega)
    grind

theorem driven_force_unique {p : ChainParams} (s : ChainState) (pulse G : Rat) (hm : p.mass ≠ 0)
    (hn : 0 < p.sites) {t : Nat} (ht : (t : Rat) ≠ 0) (hdt : p.dt ≠ 0) (h : momentum p
    (drivenEvolve p G s t) = -pulse) : G = (-pulse - momentum p s) / ((t : Rat) * p.dt) := by
  rw [momentum_drivenEvolve G s hm hn t] at h
  grind

theorem outside_deposit_no_recoil {p : ChainParams} (a pulse : Rat) {site : Nat} (hsite :
    p.sites ≤ site) (hm : p.mass ≠ 0) (hn : 0 < p.sites) (hpulse : pulse ≠ 0) (t : Nat) :
    comVelocity p (evolve p (impulseState a site (-pulse / p.mass)) t) ≠ recoilVelocity pulse
    (totalMass p) := by
  have hM : totalMass p ≠ 0 := totalMass_ne_zero hm (by omega)
  apply no_attainment_of_wrong_momentum _ _ hM _ t
  rw [momentum_impulse_outside a _ hsite]
  grind

theorem kinetic_impulse {p : ChainParams} (a : Rat) {site : Nat} (vel : Rat) (hsite : site <
    p.sites) : kinetic p (impulseState a site vel) = (1 / 2) * p.mass * (vel * vel) := by
  unfold kinetic
  have hcong : sumTo (fun i => (1 / 2) * p.mass * ((impulseState a site vel).v i * (impulseState
      a site vel).v i)) p.sites = sumTo (fun i => if i = site then (1 / 2) * p.mass * (vel *
      vel) else 0) p.sites := by
    apply sumTo_congr
    intro i _
    show (1 / 2) * p.mass
        * ((if i = site then vel else 0)
          * (if i = site then vel else 0))
      = if i = site then (1 / 2) * p.mass * (vel * vel)
        else 0
    split <;> grind
  rw [hcong, sumTo_indicator, ite_eq_left hsite]

theorem kinetic_rigid (p : ChainParams) (a V : Rat) : kinetic p (rigidState a V) = (1 / 2) *
    totalMass p * (V * V) := by
  unfold kinetic totalMass
  have hcong : sumTo (fun i => (1 / 2) * p.mass * ((rigidState a V).v i * (rigidState a V).v i))
      p.sites = sumTo (fun _ => (1 / 2) * p.mass * (V * V)) p.sites := by
    apply sumTo_congr
    intro i _
    rfl
  rw [hcong, sumTo_const]; grind

theorem energy_rigid (p : ChainParams) (a V : Rat) : energy p (rigidState a V) = (1 / 2) *
    totalMass p * (V * V) := by
  unfold energy
  rw [kinetic_rigid, potential_rigid]; grind

/-- Main: the impulse deposit attains the recoil at an
exact energy premium. Its kinetic energy is exactly
`sites` times the rigid recoil floor
`pulse^2 / (2 * M)`, and strictly above that floor
when there are at least two sites and the pulse is
nonzero. Attainment by deposit is exact in momentum
and expensive in energy; attainment by rigid motion
sits on the floor. -/
theorem impulse_energy_excess {p : ChainParams} (a pulse : Rat) {site : Nat} (hsite : site <
    p.sites) (hm : 0 < p.mass) (hn : 0 < p.sites) : kinetic p (impulseState a site (-pulse /
    p.mass)) = (p.sites : Rat) * (pulse * pulse / (2 * totalMass p)) ∧ (1 < p.sites → pulse ≠ 0
    → pulse * pulse / (2 * totalMass p) < kinetic p (impulseState a site (-pulse / p.mass))) :=
    by
  have hm' : p.mass ≠ 0 := by grind
  have hn' : (p.sites : Rat) ≠ 0 := by exact_mod_cast (by omega : p.sites ≠ 0)
  have hM : totalMass p ≠ 0 := totalMass_ne_zero hm' (by omega)
  rw [kinetic_impulse a _ hsite]
  have hfloor : (0 : Rat) ≤ pulse * pulse / (2 * totalMass p) := by
    apply div_nonneg_of_nonneg (sq_nonneg pulse)
    have hMpos : 0 < totalMass p := totalMass_pos hm hn
    grind
  constructor
  · unfold totalMass
    grind
  · intro hn1 hpulse
    have hfloorpos : 0 < pulse * pulse / (2 * totalMass p) := by
      apply div_pos_of_pos (sq_pos_of_ne hpulse)
      have hMpos : 0 < totalMass p := totalMass_pos hm hn
      grind
    have hgt : (1 : Rat) < (p.sites : Rat) := by
      exact_mod_cast hn1
    have hdecomp : (p.sites : Rat) * (pulse * pulse / (2 * totalMass p)) = pulse * pulse / (2 *
        totalMass p) + ((p.sites : Rat) - 1) * (pulse * pulse / (2 * totalMass p)) := by
      grind
    have hpos : (0 : Rat) < ((p.sites : Rat) - 1) * (pulse * pulse / (2 * totalMass p)) :=
      Rat.mul_pos (by grind) hfloorpos
    have heq : (1 / 2) * p.mass * ((-pulse / p.mass) * (-pulse / p.mass)) = (p.sites : Rat) *
        (pulse * pulse / (2 * totalMass p)) := by
      unfold totalMass
      grind
    rw [heq, hdecomp]
    grind

theorem impulse_energy_single_site {p : ChainParams} (a pulse : Rat) (hn : p.sites = 1) (hm :
    p.mass ≠ 0) : kinetic p (impulseState a 0 (-pulse / p.mass)) = pulse * pulse / (2 *
    totalMass p) := by
  rw [kinetic_impulse a _ (by omega)]
  unfold totalMass
  rw [hn]
  grind

theorem deposit_velocity_unique {p : ChainParams} (a pulse vel : Rat) {site : Nat} (hsite : site
    < p.sites) (hm : p.mass ≠ 0) (h : momentum p (impulseState a site vel) = -pulse) : vel =
    -pulse / p.mass := by
  rw [momentum_impulse a vel hsite] at h
  grind

theorem recoil_velocity_sign {pulse M : Rat} (hpulse : 0 < pulse) (hM : 0 < M) : recoilVelocity
    pulse M < 0 := by
  unfold recoilVelocity
  have h := div_pos_of_pos hpulse hM
  grind

end

end LeanPool.PulseEvolution
