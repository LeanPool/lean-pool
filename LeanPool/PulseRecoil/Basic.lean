/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Pulse recoil on a discrete harmonic chain: basics
 Candidate model only. Claims only what Lean proves.
 The specified source model is a one-dimensional
discrete harmonic chain: sites indexed by `Nat`,
site masses `m i`, displacements `u i`, velocities
`v i`, all exact rationals, and nearest-neighbour
springs of stiffness `k`. Bond `i` joins site `i` to site `i + 1`; its tension is
`k * (u (i+1) - u i)`. The force on site `i + 1`
is the right bond tension minus the left bond
tension. A light pulse carries momentum
`pulseMomentum E c = E / c` for declared pulse
energy `E` and declared propagation speed `c`;
a finite block recoils against that momentum.
 This project proves, for that specified model and
nothing larger: momentum balance over finite
segments by telescoping bond forces (induction on
segment length), total momentum conservation under
free ends, the exact momentum exchange under fixed
or driven ends, the recoil velocity and recoil
energy of a finite block, their sign, direction,
and scaling in pulse momentum and block mass, a
finite-sum Cauchy energy-momentum bound proved by
induction, the exact excess-energy decomposition
around the centre-of-mass velocity, and
falsification thresholds for sign, magnitude,
mass-doubling ratio, momentum leak, and energy.
 Background: Joseph Bolle, main paper, Zenodo DOI
10.5281/zenodo.24525538 (CC BY 4.0 background
record, distinct from this Apache-2.0 Lean source
by Joe Bolle with Kai). The pulse-recoil reading
of that record is a candidate interpretation; the
chain, the pulse momentum `E / c`, and every
threshold here are declared model inputs, not
derived constants of nature. The C19 lattice
foundation is Greg D. Partin's construction
(c19-core), credited distinctly; Partin is not a
coauthor here, and no derivation of this chain or
of recoil from C19 dynamics is claimed.
 Overlap fence. BounceInterface proves a
sharp-interface reflection law; ColdFrontMeasured
proves measurement theory for that law; StringModes
proves normal-mode facts for a string. This project
contains no reflection coefficient, no impedance
ratio, no cold front, and no mode spectrum, and
re-proves none of their mains. Its subject is
momentum: where segment momentum goes, what a
pulse takes, and what the block must do in return.
All arithmetic is exact over `Rat`; no floating point and no Mathlib.
-/

namespace LeanPool.PulseRecoil

public section

/-! ## Finite segment sums
 `segSum f a n` is the sum of `f` over the `n`
sites `a, a + 1, ..., a + n - 1`, defined by
recursion on `n` so that every segment theorem is an induction on segment length. -/

/-- Sum of `f` over sites `a .. a + n - 1`. -/
@[expose] def segSum (f : Nat → Rat) (a : Nat) : Nat → Rat
  | 0 => 0
  | n + 1 => segSum f a n + f (a + n)

/-- Stretch of bond `i`: displacement of site
`i + 1` minus displacement of site `i`. -/
@[expose] def stretch (u : Nat → Rat) (i : Nat) : Rat :=
  u (i + 1) - u i

/-- Tension of bond `i` for spring stiffness `k`:
`k` times the stretch. Positive tension pulls
site `i + 1` back toward site `i` and site `i` toward site `i + 1`. -/
@[expose] def bond (k : Rat) (u : Nat → Rat) (i : Nat) : Rat :=
  k * stretch u i

/-- Force on site `i + 1`: right bond tension
minus left bond tension. Indexing the force by
its left bond is what makes segment sums telescope. -/
@[expose] def siteForce (k : Rat) (u : Nat → Rat) (i : Nat) : Rat :=
  bond k u (i + 1) - bond k u i

/-- Momentum of site `i`: mass times velocity. -/
@[expose] def siteMomentum (m v : Nat → Rat) (i : Nat) : Rat :=
  m i * v i

/-- Total momentum of sites `a .. a + n - 1`. -/
@[expose] def segMomentum (m v : Nat → Rat) (a n : Nat) : Rat :=
  segSum (siteMomentum m v) a n

/-- Total mass of sites `a .. a + n - 1`. -/
@[expose] def segMass (m : Nat → Rat) (a n : Nat) : Rat :=
  segSum m a n

/-- Kinetic energy of sites `a .. a + n - 1`:
the sum of `(1/2) * m i * (v i)^2`, squared
written as a product so everything stays exact. -/
@[expose] def segKinetic (m v : Nat → Rat) (a n : Nat) : Rat :=
  segSum (fun i => (1 / 2) * m i * (v i * v i)) a n

/-- Potential energy stored in bonds `a .. a + n - 1`: the sum of
`(1/2) * k * (stretch)^2`. -/
@[expose] def segPotential (k : Rat) (u : Nat → Rat) (a n : Nat) : Rat :=
  segSum (fun i => (1 / 2) * k * (stretch u i * stretch u i)) a n

/-- Centre-of-mass velocity of a segment: total
momentum over total mass. Meaningful when the
segment mass is nonzero; every theorem using it says so. -/
@[expose] def segVelocity (m v : Nat → Rat) (a n : Nat) : Rat :=
  segMomentum m v a n / segMass m a n

/-- Momentum of a light pulse of declared energy
`E` at declared propagation speed `c`: `E / c`.
A declared model input, not a derived constant. -/
@[expose] def pulseMomentum (E c : Rat) : Rat :=
  E / c

/-- Recoil velocity of a block of mass `M` that
emits or reflects a pulse carrying signed
momentum `pulse`: momentum balance forces the
block to carry `-pulse`, hence velocity `-(pulse / M)`. -/
@[expose] def recoilVelocity (pulse M : Rat) : Rat :=
  -(pulse / M)

/-- Recoil kinetic energy of that block:
`pulse^2 / (2 * M)`, squared as a product. -/
@[expose] def recoilEnergy (pulse M : Rat) : Rat :=
  pulse * pulse / (2 * M)

/-- Absolute value on `Rat`, defined directly so
no library absolute value is needed. -/
@[expose] def absRat (a : Rat) : Rat :=
  if 0 ≤ a then a else -a

/-- Momentum of site `i + 1` after one explicit
step of length `dt` under the chain force:
old momentum plus `dt` times the site force.
Indexed by the left bond, like `siteForce`. -/
@[expose] def stepMomentumSucc (p : Nat → Rat)
    (dt k : Rat) (u : Nat → Rat) (i : Nat) : Rat :=
  p (i + 1) + dt * siteForce k u i

/-- Site momenta after a signed impulse `J` is
delivered to site `s` alone: that site gains `J`,
every other site is unchanged. This is the
discrete form of a pulse depositing its momentum at one site. -/
@[expose] def addImpulse (p : Nat → Rat) (s : Nat) (J : Rat) (i : Nat) : Rat :=
  if i = s then p i + J else p i

/-! ## Rational order helpers
 Core `Rat` supplies the strict product and
division comparisons; the non-strict and squared
forms used throughout are derived here once. -/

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
    have := Rat.mul_pos (show (0 : Rat) < -a by grind) (show (0 : Rat) < -a by grind)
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

theorem div_le_iff_of_pos {a c w : Rat} (hw : 0 < w) : a / w ≤ c ↔ a ≤ c * w := by
  constructor
  · intro h
    by_cases hlt : c * w < a
    · have h2 : c < a / w := by
        rw [Rat.lt_div_iff hw]; grind
      grind
    · grind
  · intro h
    exact div_le_of_le_mul hw h

theorem le_div_iff_of_pos {a c w : Rat} (hw : 0 < w) : c ≤ a / w ↔ c * w ≤ a := by
  constructor
  · intro h
    by_cases hlt : a < c * w
    · have h2 : a / w < c := by
        rw [Rat.div_lt_iff hw]; grind
      grind
    · grind
  · intro h
    exact le_div_of_mul_le hw h

theorem mul_le_mul_nonneg {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a)
    (hc : 0 ≤ c) : a * c ≤ b * d := by
  have step1 : a * c ≤ b * c :=
    Rat.mul_le_mul_of_nonneg_right h1 hc
  have hb : (0 : Rat) ≤ b := by grind
  have step2 : b * c ≤ b * d :=
    Rat.mul_le_mul_of_nonneg_left h2 hb
  grind

theorem absRat_nonneg (a : Rat) : 0 ≤ absRat a := by
  unfold absRat
  by_cases h : 0 ≤ a <;> grind

theorem absRat_of_nonneg {a : Rat} (h : 0 ≤ a) : absRat a = a := by
  unfold absRat; grind

theorem absRat_of_nonpos {a : Rat} (h : a ≤ 0) : absRat a = -a := by
  unfold absRat
  by_cases h' : 0 ≤ a <;> grind

theorem le_absRat (a : Rat) : a ≤ absRat a := by
  unfold absRat
  by_cases h : 0 ≤ a <;> grind

theorem neg_le_absRat (a : Rat) : -a ≤ absRat a := by
  unfold absRat
  by_cases h : 0 ≤ a <;> grind

theorem absRat_le_iff {a b : Rat} : absRat a ≤ b ↔ a ≤ b ∧ -a ≤ b := by
  unfold absRat
  by_cases h : 0 ≤ a <;> constructor <;> intro h' <;> grind

theorem absRat_neg (a : Rat) : absRat (-a) = absRat a := by
  unfold absRat
  by_cases h : 0 ≤ a <;> grind

theorem absRat_mul (a b : Rat) : absRat (a * b) = absRat a * absRat b := by
  unfold absRat
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have h : (0 : Rat) ≤ a * b := Rat.mul_nonneg ha hb
    grind
  · have h : a * b ≤ 0 := by
      have := Rat.mul_nonneg ha (show (0 : Rat) ≤ -b by grind)
      grind
    grind
  · have h : a * b ≤ 0 := by
      have := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind) hb
      grind
    grind
  · have h : (0 : Rat) ≤ a * b := by
      have := Rat.mul_nonneg (show (0 : Rat) ≤ -a by grind)
        (show (0 : Rat) ≤ -b by grind)
      grind
    grind

theorem absRat_add_le (a b : Rat) : absRat (a + b) ≤ absRat a + absRat b := by
  rw [absRat_le_iff]
  constructor
  · have h1 := le_absRat a
    have h2 := le_absRat b
    grind
  · have h1 := neg_le_absRat a
    have h2 := neg_le_absRat b
    grind

theorem absRat_sub_le (a b : Rat) : absRat (a - b) ≤ absRat a + absRat b := by
  have h := absRat_add_le a (-b)
  rw [absRat_neg] at h
  grind

theorem absRat_sq (a : Rat) : absRat a * absRat a = a * a := by
  unfold absRat
  by_cases h : 0 ≤ a <;> grind

theorem absRat_eq_zero_iff {a : Rat} : absRat a = 0 ↔ a = 0 := by
  unfold absRat
  by_cases h : 0 ≤ a <;> constructor <;> intro h' <;> grind

/-! ## Segment sum algebra -/

theorem segSum_zero (f : Nat → Rat) (a : Nat) : segSum f a 0 = 0 := rfl

theorem segSum_succ (f : Nat → Rat) (a n : Nat) :
    segSum f a (n + 1) = segSum f a n + f (a + n) :=
  rfl

theorem segSum_one (f : Nat → Rat) (a : Nat) : segSum f a 1 = f a := by
  show (0 : Rat) + f a = f a
  grind

theorem segSum_two (f : Nat → Rat) (a : Nat) : segSum f a 2 = f a + f (a + 1) := by
  show segSum f a 1 + f (a + 1) = f a + f (a + 1)
  rw [segSum_one]

theorem segSum_congr {f g : Nat → Rat} (a n : Nat) (h : ∀ i, f i = g i) :
    segSum f a n = segSum g a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show segSum f a n + f (a + n) = segSum g a n + g (a + n)
    rw [ih, h]

theorem segSum_congr_mem {f g : Nat → Rat} (a n : Nat)
    (h : ∀ j, j < n → f (a + j) = g (a + j)) :
    segSum f a n = segSum g a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show segSum f a n + f (a + n) = segSum g a n + g (a + n)
    have ih' := ih (fun j hj => h j (by omega))
    rw [ih', h n (by omega)]

theorem segSum_add (f g : Nat → Rat) (a n : Nat) : segSum (fun i => f i + g i) a n
      = segSum f a n + segSum g a n := by
  induction n with
  | zero => show (0 : Rat) = 0 + 0; grind
  | succ n ih =>
    show segSum (fun i => f i + g i) a n + (f (a + n) + g (a + n))
      = (segSum f a n + f (a + n)) + (segSum g a n + g (a + n))
    rw [ih]; grind

theorem segSum_sub (f g : Nat → Rat) (a n : Nat) : segSum (fun i => f i - g i) a n
      = segSum f a n - segSum g a n := by
  induction n with
  | zero => show (0 : Rat) = 0 - 0; grind
  | succ n ih =>
    show segSum (fun i => f i - g i) a n + (f (a + n) - g (a + n))
      = (segSum f a n + f (a + n)) - (segSum g a n + g (a + n))
    rw [ih]; grind

theorem segSum_const_mul (c : Rat) (f : Nat → Rat) (a n : Nat) :
    segSum (fun i => c * f i) a n = c * segSum f a n := by
  induction n with
  | zero => show (0 : Rat) = c * 0; grind
  | succ n ih =>
    show segSum (fun i => c * f i) a n + c * f (a + n) = c * (segSum f a n + f (a + n))
    rw [ih]; grind

theorem segSum_const (c : Rat) (a n : Nat) :
    segSum (fun _ => c) a n = (n : Rat) * c := by
  induction n with
  | zero => show (0 : Rat) = ((0 : Nat) : Rat) * c; grind
  | succ n ih =>
    show segSum (fun _ => c) a n + c = ((n + 1 : Nat) : Rat) * c
    rw [ih]; grind

theorem segSum_nonneg {f : Nat → Rat} (a n : Nat)
    (h : ∀ i, 0 ≤ f i) : 0 ≤ segSum f a n := by
  induction n with
  | zero => show (0 : Rat) ≤ 0; grind
  | succ n ih =>
    show 0 ≤ segSum f a n + f (a + n)
    have := h (a + n)
    grind

theorem segSum_le {f g : Nat → Rat} (a n : Nat) (h : ∀ i, f i ≤ g i) :
    segSum f a n ≤ segSum g a n := by
  induction n with
  | zero => show (0 : Rat) ≤ 0; grind
  | succ n ih =>
    show segSum f a n + f (a + n) ≤ segSum g a n + g (a + n)
    have := h (a + n)
    grind

/-- A segment sum of nonnegative terms vanishes
only term by term. This is the equality case
engine for the energy bounds: zero excess energy
forces every site to move at the centre-of-mass
velocity, wherever its mass is positive. -/
theorem segSum_eq_zero_of_nonneg {f : Nat → Rat} (a n : Nat) (h : ∀ i, 0 ≤ f i)
    (hsum : segSum f a n = 0) :
    ∀ j, j < n → f (a + j) = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have hsplit : segSum f a n + f (a + n) = 0 :=
      hsum
    have hnonneg := segSum_nonneg a n h
    have hlast := h (a + n)
    by_cases hjn : j = n
    · subst hjn; grind
    · have hj' : j < n := by omega
      have hzero : segSum f a n = 0 := by grind
      exact ih hzero j hj'

/-- Splitting a segment at an interior point:
the sum over `n + m` sites is the sum over the
first `n` plus the sum over the next `m`. -/
theorem segSum_split (f : Nat → Rat) (a n m : Nat) : segSum f a (n + m)
      = segSum f a n + segSum f (a + n) m := by
  induction m with
  | zero =>
    rw [Nat.add_zero]
    show segSum f a n = segSum f a n + 0
    grind
  | succ m ih =>
    have h1 : n + (m + 1) = (n + m) + 1 := by omega
    have h2 : a + (n + m) = (a + n) + m := by omega
    rw [h1]
    show segSum f a (n + m) + f (a + (n + m)) = segSum f a n
        + (segSum f (a + n) m + f ((a + n) + m))
    rw [ih, h2]; grind

theorem segSum_shift (f : Nat → Rat) (a n : Nat) : segSum f (a + 1) n
      = segSum (fun j => f (j + 1)) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show segSum f (a + 1) n + f (a + 1 + n) = segSum (fun j => f (j + 1)) a n
        + f (a + n + 1)
    rw [ih]
    congr 1
    congr 1
    omega

/-! ## Bonds and site forces, first facts -/

theorem stretch_const (c : Rat) (i : Nat) : stretch (fun _ => c) i = 0 := by
  unfold stretch; grind

theorem bond_zero_stiffness (u : Nat → Rat) (i : Nat) : bond 0 u i = 0 := by
  unfold bond; grind

theorem bond_const_displacement (k c : Rat) (i : Nat) : bond k (fun _ => c) i = 0 := by
  unfold bond stretch; grind

theorem bond_eq_zero_iff {k : Rat} {u : Nat → Rat} {i : Nat} :
    bond k u i = 0 ↔ k = 0 ∨ stretch u i = 0 := by
  unfold bond
  constructor
  · intro h; grind
  · intro h; rcases h with h | h <;> rw [h] <;> grind

theorem bond_pos_of_pos {k : Rat} {u : Nat → Rat} {i : Nat} (hk : 0 < k)
    (hs : 0 < stretch u i) : 0 < bond k u i := by
  unfold bond; exact Rat.mul_pos hk hs

theorem bond_neg_of_neg_stretch {k : Rat} {u : Nat → Rat} {i : Nat} (hk : 0 < k)
    (hs : stretch u i < 0) : bond k u i < 0 := by
  unfold bond
  have := Rat.mul_pos hk (show (0 : Rat) < -stretch u i by grind)
  grind

theorem bond_sign_matches_stretch {k : Rat} {u : Nat → Rat} {i : Nat} (hk : 0 < k) :
    (0 < bond k u i ↔ 0 < stretch u i) ∧ (bond k u i < 0 ↔ stretch u i < 0)
      ∧ (bond k u i = 0 ↔ stretch u i = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hs : 0 < stretch u i
      · exact hs
      · unfold bond at h
        have := Rat.mul_nonneg (show (0:Rat) ≤ k by grind)
          (show (0:Rat) ≤ -stretch u i by grind)
        grind
    · exact bond_pos_of_pos hk
  · constructor
    · intro h
      by_cases hs : stretch u i < 0
      · exact hs
      · unfold bond at h
        have := Rat.mul_nonneg (show (0:Rat) ≤ k by grind)
          (show (0:Rat) ≤ stretch u i by grind)
        grind
    · exact bond_neg_of_neg_stretch hk
  · constructor
    · intro h
      rw [bond_eq_zero_iff] at h
      rcases h with h | h
      · grind
      · exact h
    · intro h
      rw [bond_eq_zero_iff]; exact Or.inr h

theorem siteForce_eq (k : Rat) (u : Nat → Rat) (i : Nat) : siteForce k u i
      = bond k u (i + 1) - bond k u i := rfl

theorem siteForce_const_displacement (k c : Rat) (i : Nat) :
    siteForce k (fun _ => c) i = 0 := by
  unfold siteForce
  rw [bond_const_displacement, bond_const_displacement]
  grind

theorem siteForce_zero_stiffness (u : Nat → Rat) (i : Nat) : siteForce 0 u i = 0 := by
  unfold siteForce
  rw [bond_zero_stiffness, bond_zero_stiffness]
  grind

/-- Newton's pair for one bond: the bond pulls
site `i + 1` with force `-bond i` from its left
side and site `i` with force `+bond i` from its
right side; the pair cancels exactly. Internal
forces cannot move total momentum; only the two end bonds of a segment can. -/
theorem bond_pair_cancels (k : Rat) (u : Nat → Rat) (i : Nat) :
    bond k u i + (-bond k u i) = 0 ∧ siteForce k u i
        = bond k u (i + 1) + (-bond k u i) := by
  unfold siteForce
  constructor <;> grind

theorem siteForce_linear_stiffness (k₁ k₂ : Rat) (u : Nat → Rat) (i : Nat) :
    siteForce (k₁ + k₂) u i = siteForce k₁ u i + siteForce k₂ u i := by
  unfold siteForce bond stretch; grind

theorem siteForce_scaling (c k : Rat) (u : Nat → Rat) (i : Nat) :
    siteForce (c * k) u i = c * siteForce k u i := by
  unfold siteForce bond stretch; grind

end

end LeanPool.PulseRecoil
