/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LostPlanetBreakup.Basic

/-! # Prescribed distance, width, and mass evolutions

Distance multiplies by a declared factor and width changes by a declared
drift at each step. The geometric mass formula gives the result after a
specified number of shedding steps. Under the margin-gated rule, only a
negative-margin step counts. The separate fragment cascade splits each
piece in two per splitting step.
-/

namespace LeanPool.LostPlanetBreakup

public section

/-- Distance after `t` push-out steps at declared push
factor `p`: `a * p^t`. -/
@[expose] def pushA (a p : Rat) (t : Nat) : Rat :=
  a * powR p t

/-- Hesitance width after `t` drift steps at declared
drift `d`: `s0 + t * d`. -/
@[expose] def sigmaAt (s0 d : Rat) (t : Nat) : Rat :=
  s0 + t * d

/-- Intact mass after `t` shedding steps at declared
retention `q`: `x * q^t`. -/
@[expose] def intact (x q : Rat) (t : Nat) : Rat :=
  x * powR q t

/-- Shed mass after `t` steps: starting mass minus
intact mass. -/
@[expose] def shed (x q : Rat) (t : Nat) : Rat :=
  x - intact x q t

/-- Fragment count after `t` splitting steps. Splitting
in two is the definition of the specified cascade. -/
@[expose] def fragCount (t : Nat) : Rat :=
  powR 2 t

/-- Mass per fragment after `t` steps for declared
total mass `M`. -/
@[expose] def pieceMass (M : Rat) (t : Nat) : Rat :=
  M / fragCount t

theorem pushA_zero (a p : Rat) : pushA a p 0 = a := by
  unfold pushA; grind [powR]

theorem pushA_succ (a p : Rat) (t : Nat) :
    pushA a p (t + 1) = p * pushA a p t := by
  unfold pushA; rw [powR_succ]; grind

theorem pushA_pos {a p : Rat} (ha : 0 < a) (hp : 0 < p)
    (t : Nat) : 0 < pushA a p t :=
  Rat.mul_pos ha (powR_pos hp t)

theorem pushA_ge {a p : Rat} (ha : 0 < a) (hp : 1 ≤ p)
    (t : Nat) : a ≤ pushA a p t := by
  unfold pushA
  have h1 := Rat.mul_le_mul_of_nonneg_left
    (powR_ge_one hp t) (by grind : (0 : Rat) ≤ a)
  grind

theorem pushA_mono_step {a p : Rat} (ha : 0 < a)
    (hp : 1 ≤ p) (t : Nat) :
    pushA a p t ≤ pushA a p (t + 1) := by
  rw [pushA_succ]
  have hpos : 0 < pushA a p t := pushA_pos ha (by grind) t
  have h1 := Rat.mul_le_mul_of_nonneg_right hp
    (by grind : (0 : Rat) ≤ pushA a p t)
  grind

theorem pushA_strict_step {a p : Rat} (ha : 0 < a)
    (hp : 1 < p) (t : Nat) :
    pushA a p t < pushA a p (t + 1) := by
  rw [pushA_succ]
  have hpos : 0 < pushA a p t := pushA_pos ha (by grind) t
  have h1 := (Rat.mul_lt_mul_right hpos).mpr hp
  grind

theorem solarGravity_push {G M a p : Rat} (ha : a ≠ 0)
    (hp : p ≠ 0) (t : Nat) :
    solarGravity G M (pushA a p t)
      = solarGravity G M a / powR (p * p) t := by
  unfold solarGravity pushA
  rw [powR_mul_base]
  have h1 : powR p t ≠ 0 := powR_ne_zero hp t
  grind

theorem solarFlux_push {L a p : Rat} (ha : a ≠ 0)
    (hp : p ≠ 0) (t : Nat) :
    solarFlux L (pushA a p t)
      = solarFlux L a / powR (p * p) t := by
  unfold solarFlux pushA
  rw [powR_mul_base]
  have h1 : powR p t ≠ 0 := powR_ne_zero hp t
  grind

theorem solarTide_push {G M R a p : Rat} (ha : a ≠ 0)
    (hp : p ≠ 0) (t : Nat) :
    solarTide G M R (pushA a p t)
      = solarTide G M R a / powR (p * p * p) t := by
  unfold solarTide pushA
  rw [powR_mul_base, powR_mul_base]
  have h1 : powR p t ≠ 0 := powR_ne_zero hp t
  grind

theorem tidalMargin_push_mono {g G M R a p : Rat}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (ha : 0 < a)
    (hp : 1 < p) (t : Nat) :
    tidalMargin g G M R (pushA a p t)
      < tidalMargin g G M R (pushA a p (t + 1)) :=
  tidalMargin_mono hG hM hR (pushA_pos ha (by grind) t)
    (pushA_strict_step ha hp t)

theorem sigmaAt_zero (s0 d : Rat) : sigmaAt s0 d 0 = s0 := by
  unfold sigmaAt; grind

theorem sigmaAt_succ (s0 d : Rat) (t : Nat) :
    sigmaAt s0 d (t + 1) = sigmaAt s0 d t + d := by
  unfold sigmaAt
  have hcast : (((t + 1 : Nat)) : Rat) = (t : Rat) + 1 := by
    simp
  rw [hcast]; grind

theorem sigmaAt_mono_step {s0 d : Rat} (hd : 0 ≤ d)
    (t : Nat) : sigmaAt s0 d t ≤ sigmaAt s0 d (t + 1) := by
  rw [sigmaAt_succ]; grind

theorem sigmaAt_strict_step {s0 d : Rat} (hd : 0 < d)
    (t : Nat) : sigmaAt s0 d t < sigmaAt s0 d (t + 1) := by
  rw [sigmaAt_succ]; grind

theorem sigmaAt_ge {s0 d : Rat} (hd : 0 ≤ d) (t : Nat) :
    s0 ≤ sigmaAt s0 d t := by
  unfold sigmaAt
  have h := Rat.mul_nonneg (nat_cast_nonneg t) hd
  grind

theorem sigmaAt_add (s0 d : Rat) (m n : Nat) :
    sigmaAt s0 d (m + n) = sigmaAt (sigmaAt s0 d m) d n := by
  unfold sigmaAt
  have hcast : (((m + n : Nat)) : Rat)
      = (m : Rat) + (n : Rat) := by simp
  rw [hcast]; grind

theorem margin_sigmaAt_anti {g H s0 d s : Rat}
    (hg : 0 < g) (hH : 0 < H) (hs0 : 0 ≤ s0)
    (hd : 0 < d) (t : Nat) :
    margin g H (sigmaAt s0 d (t + 1)) s
      < margin g H (sigmaAt s0 d t) s := by
  have hge : 0 ≤ sigmaAt s0 d t := by
    have h1 : s0 ≤ sigmaAt s0 d t := sigmaAt_ge (by grind : 0 ≤ d) t
    grind
  exact margin_strict_anti hg hH hge
    (sigmaAt_strict_step hd t)

theorem intact_zero (x q : Rat) : intact x q 0 = x := by
  unfold intact; grind [powR]

theorem intact_succ (x q : Rat) (t : Nat) :
    intact x q (t + 1) = q * intact x q t := by
  unfold intact; rw [powR_succ]; grind

theorem intact_nonneg {x q : Rat} (hx : 0 ≤ x)
    (hq : 0 ≤ q) (t : Nat) : 0 ≤ intact x q t :=
  Rat.mul_nonneg hx (powR_nonneg hq t)

theorem intact_pos {x q : Rat} (hx : 0 < x) (hq : 0 < q)
    (t : Nat) : 0 < intact x q t :=
  Rat.mul_pos hx (powR_pos hq t)

theorem intact_le {x q : Rat} (hx : 0 ≤ x) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (t : Nat) : intact x q t ≤ x := by
  unfold intact
  have h1 := Rat.mul_le_mul_of_nonneg_left
    (powR_le_one hq0 hq1 t) hx
  grind

theorem intact_mono_step {x q : Rat} (hx : 0 ≤ x)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : Nat) :
    intact x q (t + 1) ≤ intact x q t := by
  rw [intact_succ]
  have hnn := intact_nonneg hx hq0 t
  have h1 := Rat.mul_le_mul_of_nonneg_right hq1 hnn
  grind

theorem intact_strict_step {x q : Rat} (hx : 0 < x)
    (hq0 : 0 < q) (hq1 : q < 1) (t : Nat) :
    intact x q (t + 1) < intact x q t := by
  rw [intact_succ]
  have hpos := intact_pos hx hq0 t
  have h1 := (Rat.mul_lt_mul_right hpos).mpr hq1
  grind

theorem shed_add_intact (x q : Rat) (t : Nat) :
    shed x q t + intact x q t = x := by
  unfold shed; grind

theorem shed_nonneg {x q : Rat} (hx : 0 ≤ x)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : Nat) :
    0 ≤ shed x q t := by
  unfold shed
  have h := intact_le hx hq0 hq1 t
  grind

theorem shed_mono_step {x q : Rat} (hx : 0 ≤ x)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : Nat) :
    shed x q t ≤ shed x q (t + 1) := by
  unfold shed
  have h := intact_mono_step hx hq0 hq1 t
  grind

theorem shed_step_amount (x q : Rat) (t : Nat) :
    shed x q (t + 1) - shed x q t
      = (1 - q) * intact x q t := by
  unfold shed
  rw [intact_succ]; grind

theorem shed_sum (x q : Rat) (t : Nat) :
    sumR (fun k => (1 - q) * intact x q k) t
      = shed x q t := by
  induction t with
  | zero => unfold shed intact; grind [sumR, powR]
  | succ k ih =>
    rw [sumR_succ, ih]
    have h := shed_step_amount x q k
    grind

theorem intact_add (x q : Rat) (m n : Nat) :
    intact x q (m + n) = intact (intact x q m) q n := by
  unfold intact
  rw [powR_add]; grind

/-- Number of shedding steps before time `t` under the prescribed rule:
a step sheds mass exactly when its margin is strictly negative. -/
@[expose] def negativeMarginSteps (marginAt : Nat → Rat) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    if marginAt t < 0 then negativeMarginSteps marginAt t + 1
    else negativeMarginSteps marginAt t

/-- Intact mass when retention acts only on negative-margin steps. -/
@[expose] def thresholdIntact (x q : Rat) (marginAt : Nat → Rat) (t : Nat) : Rat :=
  intact x q (negativeMarginSteps marginAt t)

/-- Cumulative shed mass under the same negative-margin rule. -/
@[expose] def thresholdShed (x q : Rat) (marginAt : Nat → Rat) (t : Nat) : Rat :=
  shed x q (negativeMarginSteps marginAt t)

theorem negativeMarginSteps_eq_zero {marginAt : Nat → Rat}
    (hmargin : ∀ t, 0 ≤ marginAt t) (t : Nat) :
    negativeMarginSteps marginAt t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [negativeMarginSteps, ite_eq_right (by have := hmargin t; grind), ih]

theorem negativeMarginSteps_add_of_neg {marginAt : Nat → Rat} {start : Nat}
    (hmargin : ∀ n, marginAt (start + n) < 0) (n : Nat) :
    negativeMarginSteps marginAt (start + n) = negativeMarginSteps marginAt start + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change negativeMarginSteps marginAt (start + n + 1) =
      negativeMarginSteps marginAt start + n + 1
    rw [negativeMarginSteps, ite_eq_left (hmargin n), ih]

theorem thresholdShed_increases_iff {x q : Rat} (hx : 0 < x) (hq0 : 0 < q)
    (hq1 : q < 1) (marginAt : Nat → Rat) (t : Nat) :
    thresholdShed x q marginAt t < thresholdShed x q marginAt (t + 1) ↔ marginAt t < 0 := by
  unfold thresholdShed
  rw [negativeMarginSteps]
  by_cases h : marginAt t < 0
  · rw [ite_eq_left h]
    have := intact_strict_step hx hq0 hq1 (negativeMarginSteps marginAt t)
    grind [shed]
  · rw [ite_eq_right h]
    grind

theorem fragCount_zero : fragCount 0 = 1 := rfl

theorem fragCount_succ (t : Nat) :
    fragCount (t + 1) = 2 * fragCount t := rfl

theorem fragCount_pos (t : Nat) : 0 < fragCount t :=
  powR_pos (by grind) t

theorem fragCount_ge_one (t : Nat) : 1 ≤ fragCount t :=
  powR_ge_one (by grind) t

theorem pieceMass_zero (M : Rat) : pieceMass M 0 = M := by
  unfold pieceMass fragCount; grind [powR]

theorem pieceMass_succ (M : Rat) (t : Nat) :
    pieceMass M (t + 1) = pieceMass M t / 2 := by
  unfold pieceMass
  rw [fragCount_succ]
  have h : fragCount t ≠ 0 := by
    have := fragCount_pos t; grind
  grind

theorem frag_total (M : Rat) (t : Nat) :
    fragCount t * pieceMass M t = M := by
  unfold pieceMass
  have h : fragCount t ≠ 0 := by
    have := fragCount_pos t; grind
  grind

theorem pieceMass_pos {M : Rat} (hM : 0 < M) (t : Nat) :
    0 < pieceMass M t :=
  div_pos_of_pos_of_pos hM (fragCount_pos t)

theorem pieceMass_le {M : Rat} (hM : 0 ≤ M) (t : Nat) :
    pieceMass M t ≤ M := by
  unfold pieceMass
  by_cases h : M = 0
  · rw [h]; grind
  · have hpos : 0 < M := by grind
    have hge := fragCount_ge_one t
    by_cases hc : M / fragCount t ≤ M
    · exact hc
    · exfalso
      have hlt : M < M / fragCount t := by grind
      rw [Rat.lt_div_iff (fragCount_pos t)] at hlt
      have h1 := Rat.mul_le_mul_of_nonneg_left hge
        (by grind : (0 : Rat) ≤ M)
      grind

theorem pieceMass_strict_step {M : Rat} (hM : 0 < M)
    (t : Nat) : pieceMass M (t + 1) < pieceMass M t := by
  rw [pieceMass_succ]
  have hpos := pieceMass_pos hM t
  have h : pieceMass M t / 2 < pieceMass M t := by
    rw [Rat.div_lt_iff (by grind : (0 : Rat) < 2)]
    grind
  exact h

/-! ## Mains: specified evolution -/

/-- Main declaration: push-out evolution. Distance
multiplies by the declared push factor each step and
stays at or beyond the start. Solar gravity and flux
scale by the inverse squared push power, and tide by
the inverse cubed push power. The tidal binding margin
strictly rises each step under the stated hypotheses. -/
theorem push_out_evolution
    {g G M L R a p : Rat} (hG : 0 < G) (hM : 0 < M)
    (hR : 0 < R) (ha : 0 < a) (hp : 1 < p) (t : Nat) :
    pushA a p 0 = a
      ∧ pushA a p (t + 1) = p * pushA a p t
      ∧ a ≤ pushA a p t
      ∧ pushA a p t < pushA a p (t + 1)
      ∧ solarGravity G M (pushA a p t)
          = solarGravity G M a / powR (p * p) t
      ∧ solarFlux L (pushA a p t)
          = solarFlux L a / powR (p * p) t
      ∧ solarTide G M R (pushA a p t)
          = solarTide G M R a / powR (p * p * p) t
      ∧ tidalMargin g G M R (pushA a p t)
          < tidalMargin g G M R (pushA a p (t + 1)) := by
  exact ⟨pushA_zero a p, pushA_succ a p t,
    pushA_ge ha (by grind) t,
    pushA_strict_step ha hp t,
    solarGravity_push (by grind) (by grind) t,
    solarFlux_push (by grind) (by grind) t,
    solarTide_push (by grind) (by grind) t,
    tidalMargin_push_mono hG hM hR ha hp t⟩

/-- Main declaration: hesitance drift evolution. Width
starts at the declared start, grows by the declared
drift each step, composes over split step counts, and
the binding margin strictly falls each step at
positive drift. The width rule is independent of distance. -/
theorem sigma_drift_evolution
    {g H s0 d s : Rat} (hg : 0 < g) (hH : 0 < H)
    (hs0 : 0 ≤ s0) (hd : 0 < d) (t m n : Nat) :
    sigmaAt s0 d 0 = s0
      ∧ sigmaAt s0 d (t + 1) = sigmaAt s0 d t + d
      ∧ s0 ≤ sigmaAt s0 d t
      ∧ sigmaAt s0 d t < sigmaAt s0 d (t + 1)
      ∧ sigmaAt s0 d (m + n)
          = sigmaAt (sigmaAt s0 d m) d n
      ∧ margin g H (sigmaAt s0 d (t + 1)) s
          < margin g H (sigmaAt s0 d t) s := by
  exact ⟨sigmaAt_zero s0 d, sigmaAt_succ s0 d t,
    sigmaAt_ge (by grind) t,
    sigmaAt_strict_step hd t,
    sigmaAt_add s0 d m n,
    margin_sigmaAt_anti hg hH hs0 hd t⟩

/-- Main declaration: intact-mass shedding evolution.
Intact mass is the declared retention power times the
start, strictly falls each step at retention strictly
between zero and one, shed mass exactly accounts for
the loss step by step and in total, and shed plus
intact is the starting mass at every step: mass is
conserved, only moved from intact to shed. -/
theorem intact_mass_shedding_evolution
    {x q : Rat} (hx : 0 < x) (hq0 : 0 < q) (hq1 : q < 1)
    (t m n : Nat) :
    intact x q 0 = x
      ∧ intact x q (t + 1) = q * intact x q t
      ∧ 0 < intact x q t
      ∧ intact x q t ≤ x
      ∧ intact x q (t + 1) < intact x q t
      ∧ shed x q t + intact x q t = x
      ∧ 0 ≤ shed x q t
      ∧ shed x q t ≤ shed x q (t + 1)
      ∧ shed x q (t + 1) - shed x q t
          = (1 - q) * intact x q t
      ∧ sumR (fun k => (1 - q) * intact x q k) t
          = shed x q t
      ∧ intact x q (m + n) = intact (intact x q m) q n := by
  exact ⟨intact_zero x q, intact_succ x q t,
    intact_pos hx hq0 t,
    intact_le (by grind) (by grind) (by grind) t,
    intact_strict_step hx hq0 hq1 t,
    shed_add_intact x q t,
    shed_nonneg (by grind) (by grind) (by grind) t,
    shed_mono_step (by grind) (by grind) (by grind) t,
    shed_step_amount x q t,
    shed_sum x q t,
    intact_add x q m n⟩

/-- Main declaration: fragment cascade conservation.
Splitting in two each step doubles the count, halves
the piece mass, strictly shrinks pieces, and count
times piece mass is the declared total at every step.
The prescribed splitting rule conserves total mass. -/
theorem fragment_cascade_conservation
    {M : Rat} (hM : 0 < M) (t : Nat) :
    fragCount 0 = 1
      ∧ fragCount (t + 1) = 2 * fragCount t
      ∧ 1 ≤ fragCount t
      ∧ pieceMass M 0 = M
      ∧ pieceMass M (t + 1) = pieceMass M t / 2
      ∧ 0 < pieceMass M t
      ∧ pieceMass M t ≤ M
      ∧ pieceMass M (t + 1) < pieceMass M t
      ∧ fragCount t * pieceMass M t = M := by
  exact ⟨fragCount_zero, fragCount_succ t,
    fragCount_ge_one t, pieceMass_zero M,
    pieceMass_succ M t, pieceMass_pos hM t,
    pieceMass_le (by grind) t,
    pieceMass_strict_step hM t,
    frag_total M t⟩

end

end LeanPool.LostPlanetBreakup
