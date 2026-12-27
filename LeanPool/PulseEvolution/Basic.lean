/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Pulse evolution on a discrete harmonic chain: the specified model

Candidate model only. Claims only what Lean proves.

This project is about *evolution and attainment*, not
about algebraic identities on arbitrary states. The
-/

namespace LeanPool.PulseEvolution

public section

/-! ## The specified chain

Parameters and state are structures so that every
theorem names exactly the model it is about. Sites
outside `0 .. sites - 1` still carry displacement and
velocity values (the functions are total), but no bond
touches them, so they drift freely; the momentum,
-/

/-- Declared parameters of the finite harmonic chain:
site count, uniform site mass, spring stiffness, and
the length `dt` of one evolution step. -/
structure ChainParams where
  /-- Number of sites in the finite chain. -/
  sites : Nat
  /-- Uniform mass at each site. -/
  mass : Rat
  /-- Stiffness of each nearest-neighbor spring. -/
  stiffness : Rat
  /-- Time increment for the kick and drift. -/
  dt : Rat

/-- A state of the chain: displacement and velocity at
every Nat-indexed site, exact rationals. -/
structure ChainState where
  /-- Displacement at each site. -/
  x : Nat → Rat
  /-- Velocity at each site. -/
  v : Nat → Rat

/-- Sum of `f` over sites `0 .. n - 1`, by recursion on
`n` so segment theorems are inductions on length. -/
@[expose] def sumTo (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- Difference across an existing bond, with zero for an absent bond. -/
@[expose] def bondDifference (p : ChainParams) (values : Nat → Rat) (i : Nat) : Rat :=
  if i + 1 < p.sites then values (i + 1) - values i else 0

/-- Stretch of bond `i`: displacement of site `i + 1`
minus displacement of site `i`, and `0` when bond `i`
does not exist because `i + 1` is past the free end.
The cutoff is what makes both ends free. -/
@[expose] def stretchAt (p : ChainParams) (s : ChainState) (i : Nat) : Rat :=
  bondDifference p s.x i

/-- Tension of bond `i`: stiffness times stretch, `0`
for an absent bond. Positive tension pulls site `i`
toward site `i + 1` and site `i + 1` back toward
site `i`. -/
@[expose] def bondAt (p : ChainParams) (s : ChainState) (i : Nat) : Rat :=
  p.stiffness * stretchAt p s i

/-- The bond to the left of site `i`: bond `i - 1`, and
`0` at site `0`, which has no left bond. -/
@[expose] def prevBond (b : Nat → Rat) : Nat → Rat
  | 0 => 0
  | i + 1 => b i

/-- Force on site `i`: right bond tension minus left
bond tension. Summed over the chain this telescopes to
the two end bonds, both absent, hence to `0`; that is
the mechanism behind momentum conservation through the
evolution. -/
@[expose] def forceAt (p : ChainParams) (s : ChainState) (i : Nat) : Rat :=
  bondAt p s i - prevBond (bondAt p s) i

/-- Total momentum of the chain sites: uniform site
mass times the sum of site velocities. -/
@[expose] def momentum (p : ChainParams) (s : ChainState) : Rat :=
  p.mass * sumTo s.v p.sites

/-- Total mass `M` of the chain. -/
@[expose] def totalMass (p : ChainParams) : Rat :=
  p.mass * (p.sites : Rat)

/-- Centre-of-mass velocity of the chain: total
momentum over total mass. Meaningful when the total
mass is nonzero; every theorem using it says so. -/
@[expose] def comVelocity (p : ChainParams) (s : ChainState) : Rat :=
  momentum p s / totalMass p

/-- Kinetic energy of the chain sites. Squares are
written as products so everything stays exact. -/
@[expose] def kinetic (p : ChainParams) (s : ChainState) : Rat :=
  sumTo (fun i => (1 / 2) * p.mass * (s.v i * s.v i)) p.sites

/-- Potential energy stored in the bonds. Absent bonds
have stretch `0` and contribute nothing. -/
@[expose] def potential (p : ChainParams) (s : ChainState) : Rat :=
  sumTo (fun i => (1 / 2) * p.stiffness
    * (stretchAt p s i * stretchAt p s i)) p.sites

/-- Total mechanical energy of a state. -/
@[expose] def energy (p : ChainParams) (s : ChainState) : Rat :=
  kinetic p s + potential p s

/-- Force-velocity pairing `sum_i F_i * v_i` over the
chain. Half the step length times this pairing is the
correction that turns the mechanical energy into the
exactly conserved modified energy of the kick-drift
step. -/
@[expose] def forceWork (p : ChainParams) (s : ChainState) : Rat :=
  sumTo (fun i => forceAt p s i * s.v i) p.sites

/-- Modified energy: mechanical energy plus
`(dt / 2) * forceWork`. For the kick-drift step this,
not the mechanical energy, is conserved exactly; the
Energy module proves it through the evolution. -/
@[expose] def modifiedEnergy (p : ChainParams) (s : ChainState) : Rat :=
  energy p s + (p.dt / 2) * forceWork p s

/-- Recoil velocity of a block of mass `M` carrying
momentum `-pulse` against a pulse of signed momentum
`pulse`: `-(pulse / M)`. -/
@[expose] def recoilVelocity (pulse M : Rat) : Rat :=
  -(pulse / M)

/-- Absolute value on `Rat`, defined directly so no
library absolute value is needed. -/
@[expose] def absRat (a : Rat) : Rat :=
  if 0 ≤ a then a else -a

/-- Rigid-translation state: every site displaced by
`a`, every site moving at velocity `V`. The Evolution
module proves this is an exact solution: it evolves to
displacement `a + t * dt * V` at velocity `V`. -/
@[expose] def rigidState (a V : Rat) : ChainState :=
  ⟨fun _ => a, fun _ => V⟩

/-- Impulse-deposit state: every site displaced by `a`,
site `site` moving at velocity `vel`, every other site
at rest. This is the explicit initial data whose
evolution attains the recoil velocity. -/
@[expose] def impulseState (a : Rat) (site : Nat) (vel : Rat) : ChainState :=
  ⟨fun _ => a, fun i => if i = site then vel else 0⟩

/-- Affinely displaced state: displacement `a + i * d`
(so every existing bond is stretched by exactly `d`),
uniform velocity `V`. Prestressed unless `d = 0`; the
end forces are `+stiffness * d` and `-stiffness * d`. -/
@[expose] def affineState (a d V : Rat) : ChainState :=
  ⟨fun i => a + (i : Rat) * d, fun _ => V⟩

/-- Scale a state by `c`: displacements and velocities
both multiplied by `c`. The evolution commutes with
scaling; momentum scales by `c`, energy by `c * c`. -/
@[expose] def scaleState (c : Rat) (s : ChainState) : ChainState :=
  ⟨fun i => c * s.x i, fun i => c * s.v i⟩

/-- A state is quiet beyond site `r` at displacement
`a` when every site from `r` on sits at `a` at rest.
Finite propagation is the statement that evolution
preserves quietness beyond a front moving one site per
step. -/
@[expose] def QuietBeyond (s : ChainState) (r : Nat) (a : Rat) : Prop :=
  ∀ i : Nat, r ≤ i → s.x i = a ∧ s.v i = 0

/-- A state is flat on the chain when every existing
bond is unstretched: adjacent displacements agree. -/
@[expose] def FlatOn (p : ChainParams) (s : ChainState) : Prop :=
  ∀ i : Nat, i + 1 < p.sites → s.x (i + 1) = s.x i

/-! ## Rational order helpers

Core `Rat` supplies the strict product and division
comparisons; the non-strict and squared forms used
throughout are derived here once. -/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h' : (0 : Rat) ≤ -a := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem sq_pos_of_ne {a : Rat} (h : a ≠ 0) : 0 < a * a := by
  by_cases hpos : 0 < a
  · exact Rat.mul_pos hpos hpos
  · have hneg : a < 0 := by grind
    have := Rat.mul_pos (show (0 : Rat) < -a by grind)
      (show (0 : Rat) < -a by grind)
    grind

theorem div_pos_of_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

theorem div_nonneg_of_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : a / b < 0
  · rw [Rat.div_lt_iff hb] at h; grind
  · grind

theorem le_div_of_mul_le {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  by_cases hlt : b / c < a
  · rw [Rat.div_lt_iff hc] at hlt; grind
  · grind

theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  by_cases hlt : b < a / c
  · rw [Rat.lt_div_iff hc] at hlt; grind
  · grind

theorem lt_div_of_mul_lt {a b c : Rat} (hc : 0 < c) (h : a * c < b) : a < b / c := by
  rw [Rat.lt_div_iff hc]; grind

theorem div_lt_of_lt_mul {a b c : Rat} (hc : 0 < c) (h : a < b * c) : a / c < b := by
  rw [Rat.div_lt_iff hc]; grind

theorem absRat_nonneg (a : Rat) : 0 ≤ absRat a := by
  unfold absRat; split <;> grind

theorem absRat_of_nonneg {a : Rat} (h : 0 ≤ a) : absRat a = a := by
  unfold absRat; rw [ite_eq_left h]

theorem absRat_of_neg {a : Rat} (h : a < 0) : absRat a = -a := by
  unfold absRat; rw [ite_eq_right (by grind)]

theorem absRat_neg (a : Rat) : absRat (-a) = absRat a := by
  by_cases h : 0 ≤ a
  · by_cases h0 : a = 0
    · subst h0; simp [absRat]
    · rw [absRat_of_neg (show -a < 0 by grind),
        absRat_of_nonneg h]; grind
  · rw [absRat_of_nonneg (show (0 : Rat) ≤ -a by grind),
      absRat_of_neg (by grind)]

theorem le_absRat (a : Rat) : a ≤ absRat a := by
  by_cases h : 0 ≤ a
  · rw [absRat_of_nonneg h]
    exact Rat.le_refl
  · rw [absRat_of_neg (show a < 0 by grind)]; grind

theorem neg_le_absRat (a : Rat) : -a ≤ absRat a := by
  have h := le_absRat (-a)
  rw [absRat_neg] at h; exact h

theorem absRat_add_le (a b : Rat) : absRat (a + b) ≤ absRat a + absRat b := by
  by_cases h : 0 ≤ a + b
  · rw [absRat_of_nonneg h]
    have h1 := le_absRat a
    have h2 := le_absRat b
    grind
  · rw [absRat_of_neg (by grind)]
    have h1 := neg_le_absRat a
    have h2 := neg_le_absRat b
    grind

theorem absRat_mul (a b : Rat) : absRat (a * b) = absRat a * absRat b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [absRat_of_nonneg ha, absRat_of_nonneg hb,
      absRat_of_nonneg (Rat.mul_nonneg ha hb)]
  · by_cases ha0 : a = 0
    · subst ha0; simp [absRat]
    · have hprod : a * b < 0 := by
        have h1 := Rat.mul_pos (show (0 : Rat) < a by grind)
          (show (0 : Rat) < -b by grind)
        grind
      rw [absRat_of_nonneg ha, absRat_of_neg (show b < 0 by grind),
        absRat_of_neg hprod]; grind
  · by_cases hb0 : b = 0
    · subst hb0; simp [absRat]
    · have hprod : a * b < 0 := by
        have h1 := Rat.mul_pos (show (0 : Rat) < -a by grind)
          (show (0 : Rat) < b by grind)
        grind
      rw [absRat_of_neg (show a < 0 by grind), absRat_of_nonneg hb,
        absRat_of_neg hprod]; grind
  · have hprod : (0 : Rat) ≤ a * b := by
      have h1 := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind)
        (show (0 : Rat) ≤ -b by grind)
      grind
    rw [absRat_of_neg (show a < 0 by grind),
      absRat_of_neg (show b < 0 by grind),
      absRat_of_nonneg hprod]; grind

/-! ## Finite segment sums

The algebra of `sumTo`: additivity, scaling,
congruence on the segment, order, and the two
structural identities the dynamics rests on,
telescoping of bond differences and summation by
parts. -/

theorem sumTo_succ (f : Nat → Rat) (n : Nat) :
    sumTo f (n + 1) = sumTo f n + f n := rfl

theorem sumTo_add (f g : Nat → Rat) (n : Nat) : sumTo (fun i => f i + g i) n = sumTo f n + sumTo
    g n := by
  induction n with
  | zero => simp [sumTo] <;> grind
  | succ n ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_sub (f g : Nat → Rat) (n : Nat) : sumTo (fun i => f i - g i) n = sumTo f n - sumTo
    g n := by
  induction n with
  | zero => simp [sumTo] <;> grind
  | succ n ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_mul_left (c : Rat) (f : Nat → Rat) (n : Nat) : sumTo (fun i => c * f i) n = c *
    sumTo f n := by
  induction n with
  | zero => simp [sumTo] <;> grind
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_const (c : Rat) (n : Nat) : sumTo (fun _ => c) n = (n : Rat) * c := by
  induction n with
  | zero => simp [sumTo] <;> grind
  | succ n ih =>
    rw [sumTo_succ, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
      grind
    rw [hcast]; grind

theorem sumTo_congr {f g : Nat → Rat} {n : Nat} (h : ∀ i : Nat, i < n → f i = g i) : sumTo f n =
    sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ,
      ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_nonneg {f : Nat → Rat} {n : Nat} (h : ∀ i : Nat, i < n → 0 ≤ f i) : 0 ≤ sumTo f n
    := by
  induction n with
  | zero => simp [sumTo] <;> grind
  | succ n ih =>
    rw [sumTo_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

theorem sumTo_eq_zero_of_nonneg {f : Nat → Rat} {n : Nat} (h : ∀ i : Nat, i < n → 0 ≤ f i) (hsum
    : sumTo f n = 0) : ∀ i : Nat, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [sumTo_succ] at hsum
    have hnn : (0 : Rat) ≤ sumTo f n :=
      sumTo_nonneg (fun i hi => h i (by omega))
    have hn := h n (by omega)
    have hfn : f n = 0 := by grind
    have hrest : sumTo f n = 0 := by grind
    intro i hi
    by_cases hin : i = n
    · subst hin; exact hfn
    · exact ih (fun j hj => h j (by omega)) hrest i (by omega)

theorem sumTo_sq_nonneg (f : Nat → Rat) (n : Nat) : 0 ≤ sumTo (fun i => f i * f i) n :=
  sumTo_nonneg (fun i _ => sq_nonneg (f i))

theorem sumTo_sq_eq_zero {f : Nat → Rat} {n : Nat} (hsum : sumTo (fun i => f i * f i) n = 0) : ∀
    i : Nat, i < n → f i = 0 := by
  intro i hi
  have h := sumTo_eq_zero_of_nonneg
    (fun j _ => sq_nonneg (f j)) hsum i hi
  by_cases hne : f i = 0
  · exact hne
  · have := sq_pos_of_ne hne
    grind

theorem sumTo_indicator (site : Nat) (c : Rat) (n : Nat) : sumTo (fun i => if i = site then c
    else 0) n = if site < n then c else 0 := by
  induction n with
  | zero => simp [sumTo] <;> grind
  | succ n ih =>
    rw [sumTo_succ, ih]
    by_cases h1 : site < n
    · rw [ite_eq_left h1, ite_eq_left (by omega : site < n + 1),
        ite_eq_right (by omega : ¬ n = site)]; grind
    · by_cases h2 : site = n
      · rw [ite_eq_right h1,
          ite_eq_left (by omega : site < n + 1),
          ite_eq_left h2.symm]; grind
      · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ site < n + 1),
          ite_eq_right (by omega : ¬ n = site)]; grind

/-- Telescoping: the sum of bond differences
`b i - prevBond b i` over sites `0 .. n` is the last
bond `b n`; every interior bond cancels. With the free
end cutoff the last bond is absent, hence `0`, which is
why the total force on the chain vanishes. -/
theorem sumTo_bond_diff (b : Nat → Rat) (n : Nat) : sumTo (fun i => b i - prevBond b i) (n + 1)
    = b n := by
  induction n with
  | zero => simp [sumTo, prevBond] <;> grind
  | succ n ih =>
    have e1 := sumTo_succ (fun i => b i - prevBond b i) (n + 1)
    have hprev : prevBond b (n + 1) = b n := rfl
    grind

/-- Summation by parts: force pairing plus bond
pairing equals the boundary term `b n * w (n + 1)`.
With the free-end cutoff the boundary bond vanishes,
giving `sum F_i w_i = -sum bond_i (w_{i+1} - w_i)`,
the identity behind the energy bookkeeping. -/
theorem sumTo_by_parts (b w : Nat → Rat) (n : Nat) : sumTo (fun i => (b i - prevBond b i) * w i)
    (n + 1) + sumTo (fun i => b i * (w (i + 1) - w i)) (n + 1) = b n * w (n + 1) := by
  induction n with
  | zero => simp [sumTo, prevBond] <;> grind
  | succ n ih =>
    have e1 := sumTo_succ
      (fun i => (b i - prevBond b i) * w i) (n + 1)
    have e2 := sumTo_succ
      (fun i => b i * (w (i + 1) - w i)) (n + 1)
    have hprev : prevBond b (n + 1) = b n := rfl
    grind

/-! ## First facts about the model quantities -/

theorem bondAt_of_absent {p : ChainParams} {s : ChainState} {i : Nat} (h : ¬ i + 1 < p.sites) :
    bondAt p s i = 0 := by
  unfold bondAt stretchAt bondDifference; rw [ite_eq_right h]; grind

theorem stretchAt_of_absent {p : ChainParams} {s : ChainState} {i : Nat} (h : ¬ i + 1 < p.sites)
    : stretchAt p s i = 0 := by
  unfold stretchAt bondDifference; rw [ite_eq_right h]

theorem stretchAt_of_present {p : ChainParams} {s : ChainState} {i : Nat} (h : i + 1 < p.sites)
    : stretchAt p s i = s.x (i + 1) - s.x i := by
  unfold stretchAt bondDifference; rw [ite_eq_left h]

theorem bondAt_eq {p : ChainParams} {s : ChainState} {i : Nat} (h : i + 1 < p.sites) : bondAt p
    s i = p.stiffness * (s.x (i + 1) - s.x i) := by
  unfold bondAt; rw [stretchAt_of_present h]

theorem forceAt_congr_x {p : ChainParams} {s t : ChainState} (h : ∀ i : Nat, s.x i = t.x i) (i :
    Nat) : forceAt p s i = forceAt p t i := by
  unfold forceAt bondAt stretchAt bondDifference prevBond
  cases i with
  | zero => simp [h]
  | succ j => simp [h]

theorem momentum_rigid (p : ChainParams) (a V : Rat) : momentum p (rigidState a V) = totalMass p
    * V := by
  unfold momentum totalMass rigidState
  rw [sumTo_const]; grind

theorem comVelocity_rigid {p : ChainParams} (a V : Rat) (hM : totalMass p ≠ 0) : comVelocity p
    (rigidState a V) = V := by
  unfold comVelocity
  rw [momentum_rigid]; grind

theorem potential_rigid (p : ChainParams) (a V : Rat) : potential p (rigidState a V) = 0 := by
  unfold potential
  have h : sumTo (fun i => (1 / 2) * p.stiffness * (stretchAt p (rigidState a V) i * stretchAt p
      (rigidState a V) i)) p.sites = sumTo (fun _ => (0 : Rat)) p.sites := by
    apply sumTo_congr
    intro i _
    unfold stretchAt bondDifference rigidState
    split <;> grind
  rw [h, sumTo_const]; grind

theorem potential_impulse (p : ChainParams) (a : Rat) (site : Nat) (vel : Rat) : potential p
    (impulseState a site vel) = 0 := by
  unfold potential
  have h : sumTo (fun i => (1 / 2) * p.stiffness * (stretchAt p (impulseState a site vel) i *
      stretchAt p (impulseState a site vel) i)) p.sites = sumTo (fun _ => (0 : Rat)) p.sites :=
      by
    apply sumTo_congr
    intro i _
    unfold stretchAt bondDifference impulseState
    split <;> grind
  rw [h, sumTo_const]; grind

theorem kinetic_nonneg {p : ChainParams} (s : ChainState) (hm : 0 ≤ p.mass) : 0 ≤ kinetic p s :=
    by
  unfold kinetic
  apply sumTo_nonneg
  intro i _
  have h1 : (0 : Rat) ≤ (1 / 2) * p.mass := by
    have := Rat.mul_nonneg (show (0:Rat) ≤ 1 / 2 by grind) hm
    grind
  exact Rat.mul_nonneg h1 (sq_nonneg (s.v i))

theorem potential_nonneg {p : ChainParams} (s : ChainState) (hk : 0 ≤ p.stiffness) : 0 ≤
    potential p s := by
  unfold potential
  apply sumTo_nonneg
  intro i _
  have h1 : (0 : Rat) ≤ (1 / 2) * p.stiffness := by
    have := Rat.mul_nonneg (show (0:Rat) ≤ 1 / 2 by grind) hk
    grind
  exact Rat.mul_nonneg h1 (sq_nonneg (stretchAt p s i))

theorem totalMass_pos {p : ChainParams} (hm : 0 < p.mass) (hn : 0 < p.sites) : 0 < totalMass p
    := by
  unfold totalMass
  apply Rat.mul_pos hm
  have : (0 : Rat) < (p.sites : Rat) := by
    exact_mod_cast hn
  exact this

theorem totalMass_ne_zero {p : ChainParams} (hm : p.mass ≠ 0) (hn : p.sites ≠ 0) : totalMass p ≠
    0 := by
  unfold totalMass
  have hn' : (p.sites : Rat) ≠ 0 := by exact_mod_cast hn
  intro h
  grind

end

end LeanPool.PulseEvolution
