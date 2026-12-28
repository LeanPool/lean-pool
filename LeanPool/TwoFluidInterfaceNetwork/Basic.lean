/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BounceInterface.Interface
import Mathlib.Algebra.Order.Field.Rat

/-! # Two-fluid opposing-interface network

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared input
variable or falls out of the known interface
relations and the specified dynamics. No values are
assigned and no data is invented.

Joe's candidate spine: two fluids meet at interfaces
in a network. Density is the sector, sigma is the
interface width, opposing carrier fluxes drive each
interface. Interface velocity is flux difference over
total sector density, so an interface is still exactly
when opposing fluxes balance. Width evolves by
spreading against compression and relaxes to
equilibrium sigma, spreading over compression, with
exact deviation factor, closed forms, tolerance
attainment, finite-arrival characterization, driven
attainment, and exact compression regimes. Two
interfaces form the network gap. A sampled nonpositive
gap occurs exactly when the initial gap is nonpositive
or the rear interface is faster. Positive gaps never
close when the leading interface is at least as fast.
For positive impedances reflection readout at an
interface inverts to impedance ratio, transmitted
energy is exact, and reflected plus transmitted
equals one. Sigma identification is split honestly:
equilibrium width plus one of compression or
spreading identifies the other, but scaled pairs give
the same sigma, so width alone cannot separate them.

Distinct from two-carrier mixing (eigenvalue
avoided crossing), coupled wave reflection (packet
attainment at a fixed interface), and interface
width evolution (scalar filter retention): here the
interface itself moves under opposing fluxes, width
equilibrium is derived from spreading and
compression balance, and the network gap collision
regime is the new content.

Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin is
not a coauthor and no C19 result is used. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
Physical realization remains open.
-/

namespace LeanPool.TwoFluidInterfaceNetwork

public section

/-! ## Rational helpers


Plain Lean, no Mathlib import, so the package
compiles with a plain toolchain. Absolute value and
power are defined by recursion and the few facts
needed are proved here.
-/


theorem div_pos_of_pos_of_pos
    {a b : Rat} (ha : 0 < a) (hb : 0 < b) :
    0 < a / b := by
  rw [Rat.lt_div_iff hb]
  grind

theorem div_nonneg_of_nonneg_of_pos
    {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a / b := by
  by_cases h : a = 0
  · rw [h]; grind
  · have := div_pos_of_pos_of_pos
      (show (0 : Rat) < a by grind) hb
    grind

theorem nat_cast_nonneg (n : Nat) :
    (0 : Rat) ≤ n := by
  induction n with
  | zero => grind
  | succ k ih =>
    have h : (((k + 1 : Nat)) : Rat)
        = (k : Rat) + 1 := by simp
    rw [h]; grind

theorem exists_nat_gt (x : Rat) :
    ∃ n : Nat, x < n := by
  by_cases hx : x < 1
  · exact ⟨1, by grind⟩
  · have h1 : x ≤ (Rat.ceil x : Rat) := Rat.le_ceil
    have hceil : (0 : Int) ≤ Rat.ceil x := by
      by_cases hc : 0 ≤ Rat.ceil x
      · exact hc
      · have hle : Rat.ceil x ≤ -1 := by omega
        have h2 : ((Rat.ceil x : Rat))
            ≤ ((-1 : Int) : Rat) :=
          Rat.intCast_le_intCast.mpr hle
        grind
    refine ⟨(Rat.ceil x).toNat + 1, ?_⟩
    have h3 : (((Rat.ceil x).toNat : Rat))
        = (Rat.ceil x : Rat) := by
      have hh : (((Rat.ceil x).toNat : Int))
          = Rat.ceil x := Int.toNat_of_nonneg hceil
      have h4 : (((Rat.ceil x).toNat : Rat))
          = ((((Rat.ceil x).toNat : Int)) : Rat) := rfl
      rw [h4, hh]
    have h4 : ((((Rat.ceil x).toNat + 1 : Nat)) : Rat)
        = ((Rat.ceil x).toNat : Rat) + 1 := by simp
    rw [h4, h3]
    grind

/-- Absolute value on rationals. -/
@[expose] def absR (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

theorem absR_of_nonneg {x : Rat} (h : 0 ≤ x) :
    absR x = x := by
  unfold absR
  split <;> grind

theorem absR_of_nonpos {x : Rat} (h : x ≤ 0) :
    absR x = -x := by
  unfold absR
  split <;> grind

theorem absR_nonneg (x : Rat) : 0 ≤ absR x := by
  unfold absR
  split <;> grind

theorem absR_pos {x : Rat} (h : x ≠ 0) :
    0 < absR x := by
  unfold absR
  split <;> grind

theorem absR_eq_zero {x : Rat} :
    absR x = 0 ↔ x = 0 := by
  unfold absR
  split <;> grind

theorem absR_neg (x : Rat) : absR (-x) = absR x := by
  by_cases h : 0 ≤ x
  · rw [absR_of_nonpos (by grind), absR_of_nonneg h]
    grind
  · rw [absR_of_nonneg (by grind),
      absR_of_nonpos (by grind)]

theorem absR_mul (x y : Rat) :
    absR (x * y) = absR x * absR y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have ex : absR x = x := absR_of_nonneg hx
    have ey : absR y = y := absR_of_nonneg hy
    have exy : absR (x * y) = x * y :=
      absR_of_nonneg (Rat.mul_nonneg hx hy)
    rw [exy, ex, ey]
  · have hxy : x * y ≤ 0 := by
      have h := Rat.mul_nonneg hx
        (show (0 : Rat) ≤ -y by grind)
      grind
    have ex : absR x = x := absR_of_nonneg hx
    have ey : absR y = -y := absR_of_nonpos (by grind)
    have exy : absR (x * y) = -(x * y) :=
      absR_of_nonpos hxy
    rw [exy, ex, ey]
    grind
  · have hxy : x * y ≤ 0 := by
      have h := Rat.mul_nonneg
        (show (0 : Rat) ≤ -x by grind) hy
      grind
    have ex : absR x = -x := absR_of_nonpos (by grind)
    have ey : absR y = y := absR_of_nonneg hy
    have exy : absR (x * y) = -(x * y) :=
      absR_of_nonpos hxy
    rw [exy, ex, ey]
    grind
  · have hxy : 0 ≤ x * y := by
      have h := Rat.mul_nonneg
        (show (0 : Rat) ≤ -x by grind)
        (show (0 : Rat) ≤ -y by grind)
      grind
    have ex : absR x = -x := absR_of_nonpos (by grind)
    have ey : absR y = -y := absR_of_nonpos (by grind)
    have exy : absR (x * y) = x * y :=
      absR_of_nonneg hxy
    rw [exy, ex, ey]
    grind

theorem absR_le_of_sq_le {x y : Rat}
    (hy : 0 ≤ y) (h : x * x ≤ y * y) :
    absR x ≤ y := by
  by_cases hc : absR x ≤ y
  · exact hc
  · exfalso
    have h1 : y < absR x := by grind
    have habs : 0 < absR x := by
      have := absR_nonneg x
      grind
    have h2a : y * absR x < absR x * absR x :=
      (Rat.mul_lt_mul_right habs).mpr h1
    have h2b : y * y ≤ y * absR x :=
      Rat.mul_le_mul_of_nonneg_left (by grind) hy
    have h2 : y * y < absR x * absR x := by grind
    have h3 : absR x * absR x = x * x := by
      rw [← absR_mul]
      by_cases hx : 0 ≤ x
      · rw [absR_of_nonneg (Rat.mul_nonneg hx hx)]
      · rw [absR_of_nonneg (by
          have := Rat.mul_nonneg
            (show (0 : Rat) ≤ -x by grind)
            (show (0 : Rat) ≤ -x by grind)
          grind)]
    grind

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg
      (show (0 : Rat) ≤ -x by grind)
      (show (0 : Rat) ≤ -x by grind)
    grind

theorem sq_pos {x : Rat} (h : x ≠ 0) :
    0 < x * x := by
  have h1 := sq_nonneg x
  have h2 : x * x ≠ 0 := by
    intro hc
    rcases Rat.mul_eq_zero.mp hc with h3 | h3
    · exact h h3
    · exact h h3
  grind

/-- Power by recursion on the exponent. -/
@[expose] def powR (r : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => powR r n * r

theorem powR_zero (r : Rat) : powR r 0 = 1 := rfl

theorem powR_succ (r : Rat) (n : Nat) :
    powR r (n + 1) = powR r n * r := rfl

theorem powR_one (r : Rat) : powR r 1 = r := by
  grind [powR]

theorem powR_nonneg {r : Rat} (hr : 0 ≤ r)
    (n : Nat) : 0 ≤ powR r n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    exact Rat.mul_nonneg ih hr

theorem powR_pos {r : Rat} (hr : 0 < r)
    (n : Nat) : 0 < powR r n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    exact Rat.mul_pos ih hr

theorem powR_ne_zero {r : Rat} (hr : r ≠ 0)
    (n : Nat) : powR r n ≠ 0 := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    intro hc
    rcases Rat.mul_eq_zero.mp hc with h1 | h1
    · exact ih h1
    · exact hr h1

theorem powR_eq_zero {r : Rat} {n : Nat}
    (hn : n ≠ 0) : powR r n = 0 ↔ r = 0 := by
  constructor
  · intro h
    by_cases hr : r = 0
    · exact hr
    · exact absurd h (powR_ne_zero hr n)
  · intro h
    cases n with
    | zero => exact absurd rfl hn
    | succ k => rw [powR_succ, h]; grind

theorem absR_powR (r : Rat) (n : Nat) :
    absR (powR r n) = powR (absR r) n := by
  induction n with
  | zero => grind [powR, absR]
  | succ k ih =>
    rw [powR_succ, powR_succ, absR_mul, ih]

theorem powR_inv {r : Rat} (hr : r ≠ 0) (n : Nat) :
    powR (1 / r) n = 1 / powR r n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ, powR_succ, ih]
    have h1 : powR r k ≠ 0 := by
      by_cases hk : k = 0
      · rw [hk]; grind [powR]
      · intro hc
        exact hr ((powR_eq_zero hk).mp hc)
    grind

theorem bernoulli {x : Rat} (hx : 0 ≤ x) (n : Nat) :
    1 + n * x ≤ powR (1 + x) n := by
  induction n with
  | zero => grind [powR]
  | succ k ih =>
    rw [powR_succ]
    have hcast : ((k + 1 : Nat) : Rat)
        = (k : Rat) + 1 := by grind
    rw [hcast]
    have hnn : (0 : Rat) ≤ k := by
      exact nat_cast_nonneg k
    have h1 : (1 + (k : Rat) * x) * (1 + x)
        ≤ powR (1 + x) k * (1 + x) :=
      Rat.mul_le_mul_of_nonneg_right ih (by grind)
    have h2 : (0 : Rat) ≤ (k : Rat) * x * x := by
      have := Rat.mul_nonneg hnn hx
      exact Rat.mul_nonneg this hx
    grind

theorem powR_decay_bound {r : Rat} (hr0 : 0 < r)
    (hr1 : r < 1) (n : Nat) :
    powR r n ≤ 1 / (1 + n * ((1 - r) / r)) := by
  have hx : (0 : Rat) ≤ (1 - r) / r :=
    div_nonneg_of_nonneg_of_pos (by grind) hr0
  have hb := bernoulli hx n
  have hbase : (1 : Rat) + (1 - r) / r = 1 / r := by
    grind
  rw [hbase] at hb
  have hpow : powR (1 / r) n = 1 / powR r n :=
    powR_inv (by grind) n
  rw [hpow] at hb
  have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
    have hnn : (0 : Rat) ≤ n := nat_cast_nonneg n
    have h := Rat.mul_nonneg hnn hx
    grind
  have hle : (1 + n * ((1 - r) / r)) * powR r n ≤ 1 := by
    have h := Rat.mul_le_mul_of_nonneg_right hb
      (powR_nonneg (show (0 : Rat) ≤ r by grind) n)
    have hp : powR r n ≠ 0 := by
      have := powR_pos hr0 n
      grind
    have e1 : 1 / powR r n * powR r n = 1 := by grind
    rw [e1] at h
    exact h
  by_cases hc : powR r n
      ≤ 1 / (1 + n * ((1 - r) / r))
  · exact hc
  · exfalso
    have hlt : 1 / (1 + n * ((1 - r) / r))
        < powR r n := by grind
    rw [Rat.div_lt_iff hden] at hlt
    grind

theorem powR_tendsto_zero {r : Rat} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {eps : Rat} (heps : 0 < eps) :
    ∃ n : Nat, powR r n < eps := by
  by_cases hr : r = 0
  · exact ⟨1, by rw [hr]; grind [powR]⟩
  · have hrpos : 0 < r := by grind
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((1 / eps) / ((1 - r) / r))
    refine ⟨n, ?_⟩
    have hb := powR_decay_bound hrpos hr1 n
    have hx : (0 : Rat) < (1 - r) / r :=
      div_pos_of_pos_of_pos (by grind) hrpos
    have hnn : (0 : Rat) ≤ n := nat_cast_nonneg n
    have hgt : 1 / eps < n * ((1 - r) / r) := by
      rw [Rat.div_lt_iff hx] at hn
      have h := (Rat.mul_lt_mul_right hx).mpr hn
      grind
    have hden : (0 : Rat) < 1 + n * ((1 - r) / r) := by
      have h := Rat.mul_nonneg hnn (by grind :
        (0 : Rat) ≤ (1 - r) / r)
      grind
    have hlt : 1 / (1 + n * ((1 - r) / r)) < eps := by
      rw [Rat.div_lt_iff hden]
      have h1 : (1 : Rat) / eps
          < 1 + n * ((1 - r) / r) := by grind
      have h2 := (Rat.mul_lt_mul_left heps).mpr h1
      have e : eps * (1 / eps) = 1 := by grind
      grind
    grind

/-! ## The three channel readouts -/

/-- Density sector readout at width ratio `x`:
the hesitance deficit fraction. -/
@[expose] def mu (x : Rat) : Rat := x / (1 + x)

/-- Sigma width readout at declared load `u` and
width ratio `y`: the light loss fraction. -/
@[expose] def ell (u y : Rat) : Rat :=
  (u * y) / (1 + u * y)

/-- DESI beat timing readout at timing ratio `z`:
the beat period ratio. Decreasing in `z`. -/
@[expose] def beat (z : Rat) : Rat := 1 / (1 + z)

/-- Width ratio recovered from a density readout. -/
@[expose] def widthOfMu (m : Rat) : Rat := m / (1 - m)

/-- Width ratio recovered from a sigma readout. -/
@[expose] def widthOfEll (u l : Rat) : Rat :=
  l / (u * (1 - l))

/-- Timing ratio recovered from a beat readout. -/
@[expose] def ratioOfBeat (b : Rat) : Rat :=
  (1 - b) / b


/-! ## Two-fluid interface definitions

Declared inputs only. Densities `p q` are the two
sector densities meeting at an interface, fluxes
`f g` are the opposing carrier fluxes, compression
`c` and spreading `s` govern interface width, and
width `w` is the sigma candidate. No values are
assigned. -/

/-- Interface velocity from opposing fluxes: flux
difference over total sector density. -/
@[expose] def velocity (p q f g : Rat) : Rat :=
  (f - g) / (p + q)

/-- Reflection readout at an interface between
impedances `p` and `q`. -/
@[expose] def refl (p q : Rat) : Rat :=
  BounceInterface.reflect p q

/-- Impedance ratio recovered from a reflection
readout. -/
@[expose] def ratioOfRefl (r : Rat) : Rat :=
  (1 + r) / (1 - r)

/-- Transmitted energy from pressure and flow matching. When the sum of the impedances
vanishes, the algebraic readout retains its convention of unit transmission. -/
@[expose] def transmitted (p q : Rat) : Rat :=
  if q + p = 0 then 1 else BounceInterface.transmittedEnergy p q

private theorem transmitted_eq_interface {p q : Rat} (hsum : q + p ≠ 0) :
    transmitted p q = BounceInterface.transmittedEnergy p q :=
  ite_eq_right hsum

/-- One width step: spreading adds, compression
removes a declared fraction of current width. -/
@[expose] def widthStep (c s w : Rat) : Rat :=
  (1 - c) * w + s

/-- Equilibrium width sigma: spreading over
compression. -/
@[expose] def eqWidth (c s : Rat) : Rat := s / c

/-- Width evolution by iteration. -/
@[expose] def widthIter (c s w : Rat) : Nat → Rat
  | 0 => w
  | n + 1 => widthStep c s (widthIter c s w n)

/-- Interface position evolution at constant
declared velocity. -/
@[expose] def posIter (x v : Rat) : Nat → Rat
  | 0 => x
  | n + 1 => posIter x v n + v

/-- Gap between two interfaces in the network. -/
@[expose] def gapIter (x1 x2 v1 v2 : Rat)
    (n : Nat) : Rat :=
  posIter x2 v2 n - posIter x1 v1 n

theorem velocity_balanced {p q f : Rat}
    (_hp : 0 < p) (_hq : 0 < q) :
    velocity p q f f = 0 := by
  unfold velocity; grind

theorem refl_matched {p : Rat} (_hp : 0 < p) :
    refl p p = 0 :=
  BounceInterface.reflect_self p

theorem transmitted_matched {p : Rat} (hp : 0 < p) :
    transmitted p p = 1 := by
  have hsum : p + p ≠ 0 := (add_pos hp hp).ne'
  have h := BounceInterface.energy_conservation_of_sum_ne_zero p p hsum
  rwa [BounceInterface.reflectedEnergy, BounceInterface.reflect_self, zero_pow (by decide),
    zero_add, ← transmitted_eq_interface hsum] at h

theorem eqWidth_pos {c s : Rat} (hc : 0 < c)
    (hs : 0 < s) : 0 < eqWidth c s := by
  unfold eqWidth
  exact div_pos_of_pos_of_pos hs hc

theorem eqWidth_nonneg {c s : Rat} (hc : 0 < c)
    (hs : 0 ≤ s) : 0 ≤ eqWidth c s := by
  unfold eqWidth
  exact div_nonneg_of_nonneg_of_pos hs hc

theorem widthStep_nonneg {c s w : Rat}
    (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ s)
    (hw : 0 ≤ w) : 0 ≤ widthStep c s w := by
  unfold widthStep
  have h := Rat.mul_nonneg (by grind : (0:Rat) ≤ 1 - c) hw
  grind

theorem widthIter_nonneg {c s w : Rat}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ s)
    (hw : 0 ≤ w) (n : Nat) :
    0 ≤ widthIter c s w n := by
  induction n with
  | zero => exact hw
  | succ k ih => exact widthStep_nonneg hc0 hc1 hs ih

theorem widthIter_zero (c s w : Rat) :
    widthIter c s w 0 = w := rfl

theorem posIter_zero (x v : Rat) :
    posIter x v 0 = x := rfl

theorem gapIter_zero (x1 x2 v1 v2 : Rat) :
    gapIter x1 x2 v1 v2 0 = x2 - x1 := rfl

theorem interface_velocity_law :
∀ {p q f g f' : Rat} (_hp : 0 < p) (_hq : 0 < q),
    velocity p q f g * (p + q) = f - g
      ∧ (0 < velocity p q f g ↔ g < f)
      ∧ (velocity p q f g < 0 ↔ f < g)
      ∧ (velocity p q f g = 0 ↔ f = g)
      ∧ (f < f' → velocity p q f g < velocity p q f' g)
      ∧ velocity p q f g = - velocity q p g f := by
  intro p q f g f' _hp _hq
  have hsum : (0 : Rat) < p + q := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold velocity; grind
  · unfold velocity
    rw [Rat.lt_div_iff hsum]; grind
  · unfold velocity
    rw [Rat.div_lt_iff hsum]; grind
  · unfold velocity
    constructor <;> intro h <;> grind
  · intro hff
    unfold velocity
    rw [Rat.div_lt_iff hsum]
    have e : (f' - g) / (p + q) * (p + q) = f' - g := by
      grind
    rw [e]; grind
  · unfold velocity; grind

theorem reflection_readout_and_inversion :
∀ {p q : Rat} (_hp : 0 < p) (_hq : 0 < q),
    -1 < refl p q ∧ refl p q < 1
      ∧ (0 < refl p q ↔ p < q)
      ∧ (refl p q = 0 ↔ p = q)
      ∧ ratioOfRefl (refl p q) = q / p
      ∧ refl q p = - refl p q
      ∧ transmitted p q
          = 4 * p * q / ((p + q) * (p + q))
      ∧ 0 < transmitted p q
      ∧ refl p q * refl p q + transmitted p q = 1 := by
  intro p q hp hq
  have hsum : q + p ≠ 0 := (add_pos hq hp).ne'
  have hratio : 0 < q / p := div_pos_of_pos_of_pos hq hp
  refine ⟨(BounceInterface.reflect_mem p q hp hq).1,
    (BounceInterface.reflect_mem p q hp hq).2,
    BounceInterface.reflect_pos_iff p q hp hq,
    BounceInterface.reflect_eq_zero_iff p q hp hq, ?_,
    BounceInterface.reflect_swap_eq_neg p q, ?_, ?_, ?_⟩
  · rw [ratioOfRefl, refl, BounceInterface.reflect_eq_bounce,
      BounceInterface.bounce_eq_rFromZRatio q p hp.ne']
    exact BounceInterface.inversion _ (add_pos hratio zero_lt_one).ne' hratio.ne'
  · rw [transmitted_eq_interface hsum, BounceInterface.transmittedEnergy_eq, pow_two, add_comm q p]
  · rw [transmitted_eq_interface hsum]
    exact BounceInterface.transmittedEnergy_pos p q hp hq
  · rw [transmitted_eq_interface hsum, ← pow_two, refl, ← BounceInterface.reflectedEnergy]
    exact BounceInterface.energy_conservation_of_sum_ne_zero p q hsum

end

end LeanPool.TwoFluidInterfaceNetwork
