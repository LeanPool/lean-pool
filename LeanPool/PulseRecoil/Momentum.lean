/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PulseRecoil.Basic

/-!
# Segment momentum balance on the harmonic chain
 Candidate model only. Claims only what Lean proves.
 The heart of the project: over any finite segment
of sites, internal bond forces cancel in pairs and
only the two end bonds survive. The sum of site
forces over sites `a + 1 .. a + n` telescopes to
`bond k u (a + n) - bond k u a`, by induction on
the segment length `n`. One explicit momentum step
therefore changes segment momentum by exactly
`dt` times that end-bond difference. Free ends
(both end bonds unstretched or absent) conserve
segment momentum exactly, step after step; fixed
or driven ends exchange exactly the stated amount
with the wall or driver, no more and no less, and
the leak is bounded by the end tensions alone.
 Overlap fence: this is momentum bookkeeping for a
specified chain, not a reflection law. No
reflection coefficient, impedance ratio, cold
front, or mode spectrum appears here; those are
BounceInterface, ColdFrontMeasured, and StringModes. Background and credits are in
`Basic`: main paper Zenodo DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source; C19 foundation Greg D.
Partin (c19-core), credited distinctly, not a
coauthor, no derivation from C19 claimed.
-/

namespace LeanPool.PulseRecoil

public section

/-! ## The telescoping segment force -/

/-- Main: the sum of site forces over the segment
of sites `a + 1 .. a + n` telescopes to the right
end bond tension minus the left end bond tension.
Every interior bond enters once positively, as
the right bond of one site, and once negatively,
as the left bond of the next site, and cancels.
Proof by induction on segment length. -/
theorem segment_force_telescope (k : Rat) (u : Nat → Rat) (a n : Nat) :
    segSum (siteForce k u) a n = bond k u (a + n) - bond k u a := by
  induction n with
  | zero =>
    show (0 : Rat) = bond k u (a + 0) - bond k u a
    grind
  | succ n ih =>
    show segSum (siteForce k u) a n + siteForce k u (a + n)
      = bond k u (a + (n + 1)) - bond k u a
    have hidx : a + (n + 1) = (a + n) + 1 := by omega
    rw [ih, hidx]
    unfold siteForce
    grind

theorem segment_force_zero_length (k : Rat) (u : Nat → Rat) (a : Nat) :
    segSum (siteForce k u) a 0 = 0 := rfl

theorem segment_force_one_site (k : Rat) (u : Nat → Rat) (a : Nat) :
    segSum (siteForce k u) a 1 = bond k u (a + 1) - bond k u a := by
  rw [segment_force_telescope]

theorem segment_force_two_sites (k : Rat) (u : Nat → Rat) (a : Nat) :
    segSum (siteForce k u) a 2 = bond k u (a + 2) - bond k u a := by
  rw [segment_force_telescope]

/-- Interior independence: two displacement fields
with the same two end bond tensions exert the same
total force on the segment, whatever the interior
displacements do. Segment momentum cannot see the
interior configuration, only the ends. -/
theorem segment_force_end_determined (k : Rat) (u w : Nat → Rat) (a n : Nat)
    (hleft : bond k u a = bond k w a)
    (hright : bond k u (a + n) = bond k w (a + n)) :
    segSum (siteForce k u) a n = segSum (siteForce k w) a n := by
  rw [segment_force_telescope, segment_force_telescope, hleft, hright]

/-- A uniformly displaced chain exerts no segment
force at any length: every bond is unstretched. -/
theorem segment_force_const_displacement (k c : Rat) (a n : Nat) :
    segSum (siteForce k (fun _ => c)) a n = 0 := by
  rw [segment_force_telescope, bond_const_displacement, bond_const_displacement]
  grind

/-- Segment force is linear in stiffness: two
spring systems in parallel add their segment forces, end bonds and all. -/
theorem segment_force_add_stiffness (k₁ k₂ : Rat) (u : Nat → Rat) (a n : Nat) :
    segSum (siteForce (k₁ + k₂) u) a n = segSum (siteForce k₁ u) a n
        + segSum (siteForce k₂ u) a n := by
  rw [segment_force_telescope, segment_force_telescope, segment_force_telescope]
  unfold bond stretch; grind

/-- Adjacent segments: the force on a joined
segment is the sum of the forces on the parts,
and the shared interior bond cancels. -/
theorem segment_force_join (k : Rat) (u : Nat → Rat) (a n m : Nat) :
    segSum (siteForce k u) a (n + m) = segSum (siteForce k u) a n
        + segSum (siteForce k u) (a + n) m := by
  rw [segSum_split]

theorem segment_force_join_telescoped (k : Rat) (u : Nat → Rat) (a n m : Nat) :
    (bond k u (a + n) - bond k u a) + (bond k u (a + n + m) - bond k u (a + n))
      = bond k u (a + (n + m)) - bond k u a := by
  have hidx : a + n + m = a + (n + m) := by omega
  rw [hidx]; grind

/-! ## One momentum step over a segment -/

/-- Main: one explicit step changes the momentum
of sites `a + 1 .. a + n` by exactly `dt` times
the end-bond tension difference. This is the
discrete momentum balance law of the chain:
interior springs redistribute momentum between
sites but cannot create or destroy segment
momentum; only the ends exchange with the outside. -/
theorem segment_momentum_step (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat) (a n : Nat) :
    segSum (stepMomentumSucc p dt k u) a n = segSum (fun i => p (i + 1)) a n
        + dt * (bond k u (a + n) - bond k u a) := by
  have hsplit : segSum (stepMomentumSucc p dt k u) a n = segSum (fun i => p (i + 1)) a n
          + segSum (fun i => dt * siteForce k u i) a n := by
    rw [← segSum_add]
    apply segSum_congr
    intro i
    unfold stepMomentumSucc; grind
  rw [hsplit, segSum_const_mul, segment_force_telescope]

/-- The stepped segment momentum, measured against
the segment momentum written in site indexing:
sites `a + 1 .. a + n` before the step are `segSum (fun i => p (i+1)) a n`. -/
theorem segment_momentum_change (p : Nat → Rat)
    (dt k : Rat) (u : Nat → Rat) (a n : Nat) :
    segSum (stepMomentumSucc p dt k u) a n - segSum (fun i => p (i + 1)) a n
      = dt * (bond k u (a + n) - bond k u a) := by
  rw [segment_momentum_step]; grind

theorem segment_step_zero_dt (p : Nat → Rat) (k : Rat) (u : Nat → Rat) (a n : Nat) :
    segSum (stepMomentumSucc p 0 k u) a n = segSum (fun i => p (i + 1)) a n := by
  rw [segment_momentum_step]; grind

theorem segment_step_zero_stiffness (p : Nat → Rat)
    (dt : Rat) (u : Nat → Rat) (a n : Nat) :
    segSum (stepMomentumSucc p dt 0 u) a n = segSum (fun i => p (i + 1)) a n := by
  rw [segment_momentum_step, bond_zero_stiffness, bond_zero_stiffness]
  grind

/-! ## Free ends: exact conservation -/

/-- Main: with free ends, both end bond tensions
zero, one step conserves segment momentum exactly.
Free means unstretched end bonds or no springs;
by `bond_eq_zero_iff` those are the only ways. -/
theorem free_end_conservation (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat) (a n : Nat)
    (hleft : bond k u a = 0)
    (hright : bond k u (a + n) = 0) :
    segSum (stepMomentumSucc p dt k u) a n = segSum (fun i => p (i + 1)) a n := by
  rw [segment_momentum_step, hleft, hright]; grind

/-- Free-end conservation needs only equal end
tensions, not zero ones: a segment pulled equally
at both ends keeps its momentum. The free case is the equal case at zero. -/
theorem equal_end_conservation (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat) (a n : Nat)
    (hends : bond k u (a + n) = bond k u a) :
    segSum (stepMomentumSucc p dt k u) a n = segSum (fun i => p (i + 1)) a n := by
  rw [segment_momentum_step, hends]; grind

/-- Conservation is also necessary in this sense:
if a step with `dt ≠ 0` conserves segment
momentum, the end tensions were equal. There is
no hidden interior source to appeal to. -/
theorem conservation_forces_equal_ends (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat)
    (a n : Nat) (hdt : dt ≠ 0)
    (hcons : segSum (stepMomentumSucc p dt k u) a n = segSum (fun i => p (i + 1)) a n) :
    bond k u (a + n) = bond k u a := by
  rw [segment_momentum_step] at hcons
  have h : dt * (bond k u (a + n) - bond k u a) = 0 := by grind
  grind

/-- Main: iterated free-end conservation. If every
step exchanges only through end bonds and the ends
stay free at every step, segment momentum at any
later step equals the initial segment momentum.
Induction on the number of steps; `P t` is the
segment momentum after `t` steps and `L t`, `R t`
are the end tensions during step `t`. -/
theorem iterated_free_end_conservation (P L R : Nat → Rat) (dt : Rat)
    (hstep : ∀ t, P (t + 1) = P t + dt * (R t - L t))
    (hfree : ∀ t, L t = 0 ∧ R t = 0) (t : Nat) :
    P t = P 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hstep t, ih]
    have h := hfree t
    rw [h.1, h.2]; grind

/-- Iterated balance with driven ends: after `t`
steps the momentum change is exactly `dt` times
the accumulated end-tension differences. Nothing is lost in the bookkeeping. -/
theorem iterated_momentum_balance (P L R : Nat → Rat) (dt : Rat) (hstep : ∀ t, P (t + 1)
      = P t + dt * (R t - L t)) (t : Nat) :
    P t = P 0 + dt * segSum (fun s => R s - L s) 0 t := by
  induction t with
  | zero => show P 0 = P 0 + dt * 0; grind
  | succ t ih =>
    rw [hstep t, ih]
    show P 0 + dt * segSum (fun s => R s - L s) 0 t + dt * (R t - L t)
      = P 0 + dt * (segSum (fun s => R s - L s) 0 t + (R (0 + t) - L (0 + t)))
    grind

/-- Bounded drift: if each step moves segment
momentum by at most `B` in absolute value, after
`t` steps it has moved by at most `t * B`. The
falsification form of conservation: a larger observed drift kills the step bound. -/
theorem iterated_drift_bound (P : Nat → Rat) (B : Rat) (_hB : 0 ≤ B)
    (hstep : ∀ t, absRat (P (t + 1) - P t) ≤ B)
    (t : Nat) :
    absRat (P t - P 0) ≤ (t : Rat) * B := by
  induction t with
  | zero =>
    show absRat (P 0 - P 0) ≤ ((0 : Nat) : Rat) * B
    rw [show P 0 - P 0 = (0 : Rat) by grind,
      absRat_of_nonneg (show (0:Rat) ≤ 0 by grind)]
    grind
  | succ t ih =>
    have htri : absRat (P (t + 1) - P 0) ≤ absRat (P t - P 0)
            + absRat (P (t + 1) - P t) := by
      have h := absRat_add_le (P t - P 0) (P (t + 1) - P t)
      have heq : (P t - P 0) + (P (t + 1) - P t) = P (t + 1) - P 0 := by grind
      rw [heq] at h
      exact h
    have hlast := hstep t
    have hcast : ((t + 1 : Nat) : Rat) * B = (t : Rat) * B + B := by grind
    rw [hcast]
    grind

/-! ## Fixed and driven ends -/

/-- Main: fixed or driven ends exchange exactly
`dt * (right tension - left tension)` with the
segment, with the sign read off the tensions: if
the left bond pulls harder than the right and
`dt > 0`, segment momentum strictly decreases;
if the right pulls harder, it strictly increases;
equal tensions conserve. A wall does not make
momentum vanish from the accounting; it takes exactly this much. -/
theorem fixed_end_momentum_exchange (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat)
    (a n : Nat) (hdt : 0 < dt) :
    segSum (stepMomentumSucc p dt k u) a n - segSum (fun i => p (i + 1)) a n
      = dt * (bond k u (a + n) - bond k u a)
    ∧ (bond k u (a + n) < bond k u a → segSum (stepMomentumSucc p dt k u) a n
          < segSum (fun i => p (i + 1)) a n)
    ∧ (bond k u a < bond k u (a + n) → segSum (fun i => p (i + 1)) a n
          < segSum (stepMomentumSucc p dt k u) a n)
    ∧ (bond k u (a + n) = bond k u a → segSum (stepMomentumSucc p dt k u) a n
          = segSum (fun i => p (i + 1)) a n) := by
  have hchange := segment_momentum_change p dt k u a n
  refine ⟨hchange, ?_, ?_, ?_⟩
  · intro hlt
    have hprod : dt * (bond k u (a + n) - bond k u a) < 0 := by
      have := Rat.mul_pos hdt (show (0 : Rat) < bond k u a - bond k u (a + n) by grind)
      grind
    grind
  · intro hlt
    have hprod : 0 < dt * (bond k u (a + n) - bond k u a) := by
      apply Rat.mul_pos hdt
      grind
    grind
  · intro heq
    rw [heq] at hchange
    grind

/-- One fixed end: if the right end is free and
the left bond carries tension `T`, the segment
loses exactly `dt * T`. The wall at the left
absorbs that momentum; sign included. -/
theorem one_fixed_end_exchange (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat) (a n : Nat)
    (hright : bond k u (a + n) = 0) :
    segSum (stepMomentumSucc p dt k u) a n - segSum (fun i => p (i + 1)) a n
      = -(dt * bond k u a) := by
  rw [segment_momentum_change, hright]; grind

/-! ## Momentum leak bound -/

/-- Main: the momentum a segment can gain or lose
in one step is bounded by the end tensions alone:
at most `|dt| * (|right| + |left|)`, and if both
end tensions are bounded by `B` and `dt ≥ 0`, at
most `2 * dt * B`. Interior tensions, however
large, cannot leak segment momentum. -/
theorem momentum_leak_bound (p : Nat → Rat) (dt k : Rat) (u : Nat → Rat) (a n : Nat)
    (B : Rat) (hdt : 0 ≤ dt)
    (hleft : absRat (bond k u a) ≤ B)
    (hright : absRat (bond k u (a + n)) ≤ B) :
    absRat (segSum (stepMomentumSucc p dt k u) a n - segSum (fun i => p (i + 1)) a n)
      ≤ absRat dt * (absRat (bond k u (a + n)) + absRat (bond k u a))
    ∧ absRat (segSum (stepMomentumSucc p dt k u) a n - segSum (fun i => p (i + 1)) a n)
      ≤ 2 * dt * B := by
  rw [segment_momentum_change]
  constructor
  · rw [absRat_mul]
    have htri := absRat_sub_le (bond k u (a + n)) (bond k u a)
    have hnonneg := absRat_nonneg dt
    have := Rat.mul_le_mul_of_nonneg_left htri hnonneg
    grind
  · rw [absRat_mul, absRat_of_nonneg hdt]
    have htri := absRat_sub_le (bond k u (a + n)) (bond k u a)
    have hsum : absRat (bond k u (a + n) - bond k u a) ≤ 2 * B := by grind
    have := Rat.mul_le_mul_of_nonneg_left hsum hdt
    grind

/-! ## Segment mass, momentum, centre velocity -/

theorem segMass_nonneg {m : Nat → Rat} (a n : Nat)
    (h : ∀ i, 0 ≤ m i) : 0 ≤ segMass m a n :=
  segSum_nonneg a n h

theorem segMass_pos {m : Nat → Rat} (a n : Nat) (h : ∀ i, 0 < m i) (hn : 0 < n) :
    0 < segMass m a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold segMass at *
    show 0 < segSum m a n + m (a + n)
    have hlast := h (a + n)
    by_cases hn0 : n = 0
    · subst hn0
      show (0 : Rat) < 0 + m a
      have := h a
      grind
    · have ih' := ih (by omega)
      grind

theorem segMass_const (c : Rat) (a n : Nat) :
    segMass (fun _ => c) a n = (n : Rat) * c :=
  segSum_const c a n

theorem segMomentum_zero_velocity (m : Nat → Rat) (a n : Nat) :
    segMomentum m (fun _ => 0) a n = 0 := by
  unfold segMomentum
  have h : segSum (siteMomentum m (fun _ => 0)) a n = segSum (fun _ => 0) a n := by
    apply segSum_congr
    intro i
    unfold siteMomentum; grind
  rw [h, segSum_const]; grind

theorem segMomentum_const_velocity (m : Nat → Rat) (V : Rat) (a n : Nat) :
    segMomentum m (fun _ => V) a n = segMass m a n * V := by
  unfold segMomentum segMass
  have h : segSum (siteMomentum m (fun _ => V)) a n
      = segSum (fun i => V * m i) a n := by
    apply segSum_congr
    intro i
    unfold siteMomentum; grind
  rw [h, segSum_const_mul]; grind

theorem segMomentum_add_velocity (m v w : Nat → Rat) (a n : Nat) :
    segMomentum m (fun i => v i + w i) a n
      = segMomentum m v a n + segMomentum m w a n := by
  unfold segMomentum
  rw [← segSum_add]
  apply segSum_congr
  intro i
  unfold siteMomentum; grind

theorem segVelocity_const_velocity (m : Nat → Rat) (V : Rat) (a n : Nat)
    (hM : segMass m a n ≠ 0) :
    segVelocity m (fun _ => V) a n = V := by
  unfold segVelocity
  rw [segMomentum_const_velocity]
  grind

theorem segMass_mul_segVelocity (m v : Nat → Rat) (a n : Nat) (hM : segMass m a n ≠ 0) :
    segMass m a n * segVelocity m v a n = segMomentum m v a n := by
  unfold segVelocity; grind

/-! ## A pulse impulse deposited at one site -/

/-- An impulse delivered inside the segment raises
segment momentum by exactly the impulse, wherever
inside it lands. Position inside the block does
not matter for total momentum; only membership does. Induction on segment length. -/
theorem segSum_addImpulse_inside (p : Nat → Rat) (a n j : Nat) (J : Rat) (hj : j < n) :
    segSum (addImpulse p (a + j) J) a n = segSum p a n + J := by
  induction n with
  | zero => omega
  | succ n ih =>
    show segSum (addImpulse p (a + j) J) a n + addImpulse p (a + j) J (a + n)
      = (segSum p a n + p (a + n)) + J
    by_cases hjn : j = n
    · subst hjn
      have hlast : addImpulse p (a + j) J (a + j) = p (a + j) + J := by
        unfold addImpulse; grind
      have hrest : segSum (addImpulse p (a + j) J) a j = segSum p a j := by
        apply segSum_congr_mem
        intro t ht
        unfold addImpulse
        have hne : a + t ≠ a + j := by omega
        grind
      rw [hlast, hrest]; grind
    · have hj' : j < n := by omega
      have hlast : addImpulse p (a + j) J (a + n) = p (a + n) := by
        unfold addImpulse
        have hne : a + n ≠ a + j := by omega
        grind
      rw [ih hj', hlast]; grind

/-- An impulse delivered outside the segment
leaves segment momentum exactly unchanged. -/
theorem segSum_addImpulse_outside (p : Nat → Rat) (a n s : Nat) (J : Rat)
    (hout : s < a ∨ a + n ≤ s) :
    segSum (addImpulse p s J) a n = segSum p a n := by
  apply segSum_congr_mem
  intro j hj
  unfold addImpulse
  have hne : a + j ≠ s := by
    rcases hout with h | h <;> omega
  grind

/-- Two impulses inside the segment add: total
segment momentum gain is the sum, order and positions irrelevant. -/
theorem segSum_two_impulses_inside (p : Nat → Rat) (a n j₁ j₂ : Nat) (J₁ J₂ : Rat)
    (h₁ : j₁ < n) (h₂ : j₂ < n) :
    segSum (addImpulse (addImpulse p (a + j₁) J₁) (a + j₂) J₂) a n
      = segSum p a n + J₁ + J₂ := by
  rw [segSum_addImpulse_inside _ a n j₂ J₂ h₂, segSum_addImpulse_inside p a n j₁ J₁ h₁]

end

end LeanPool.PulseRecoil
