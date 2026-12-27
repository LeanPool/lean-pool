/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Finite Fock-truncation companion: rational and finite-sum toolkit

This is an original companion to LeanPool issue #1546, which
proposes Fierthraix's `wigner-mass-energy` v1.0.0 (MIT;
OpenAI Codex developed that argument and formalization for
Fierthraix).  No code is copied from that repository, and none
of its headline theorems is restated or claimed here: in
particular this package does not prove a finite witness at
fixed absolute Wigner mass, a pure-state infimum, or a
nonattainment theorem for the true Wigner mass.  Those are
Fierthraix's results, in Fierthraix's model, where the Wigner
function and its absolute integral are defined analytically.

What is built here is a deliberately smaller, exactly
rational finite model.  A truncated Fock distribution is a
list of nonnegative rational weights on photon numbers
`0, 1, ..., n - 1`.  From the weights we form the total mass
(the sum of the weights), the mean photon number, and a
parity proxy: the even weight minus the odd weight.  The
parity proxy is the finite analogue of the sign information
carried by the Wigner function at the phase-space origin,
where the value is proportional to the parity expectation;
it is not the Wigner function, not its absolute integral,
and not the quantity in issue #1546.  Keeping that fence
explicit is the point of the companion: the proxy obeys
tradeoffs that the true absolute Wigner mass famously does
not, and the contrast is stated as theorems, not prose.

The physical context is the one named in issue #1546: a
pure, energy-bounded restriction of Arnhem et al.,
Eqs. (130)-(132), with a prior refutation of the
unrestricted conjecture using mixed states.  That context is
background only here.  Nothing in this package formalizes
Arnhem et al., the mixed-state refutation, any operator
derivation, or any infinite-support extension.

This file provides the toolkit every later module uses:
absolute value on `Rat`, finite sums over an initial segment
of photon numbers, and spike distributions concentrated at
one level.  Everything is Lean core only: no Mathlib, exact
rational arithmetic throughout, so every bound is a rational
identity or inequality with no rounding anywhere.

Authors: Joe Bolle, with Kai (AI assistant) as companion
only.  Joe Bolle is the responsible author.  This Lean
development is original and licensed Apache-2.0; the
background sources above keep their own licenses and are
credited, not relicensed.
-/

namespace LeanPool.WignerMassCompanion

public section

/-! ## Absolute value on `Rat` -/

/-- Absolute value on `Rat`, defined directly since Lean core
does not provide the `Rat` absolute-value lemmas in the form
needed here. -/
@[expose] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) : absRat x = x := by
  simp [absRat, h]

theorem absRat_of_neg {x : Rat} (h : ¬ 0 ≤ x) : absRat x = -x := by
  simp [absRat, h]

theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x := by
  unfold absRat; split <;> grind

theorem le_absRat (x : Rat) : x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem neg_le_absRat (x : Rat) : -x ≤ absRat x := by
  unfold absRat; split <;> grind

theorem absRat_neg (x : Rat) : absRat (-x) = absRat x := by
  unfold absRat; split <;> split <;> grind

theorem absRat_eq_zero_iff {x : Rat} : absRat x = 0 ↔ x = 0 := by
  unfold absRat; split <;> grind

theorem absRat_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < absRat x := by
  have h1 := absRat_nonneg x
  have h2 : absRat x ≠ 0 := by
    intro hz; exact h (absRat_eq_zero_iff.mp hz)
  grind

/-- Triangle inequality for `absRat`; used for every
truncation-error and mixture bound in this project. -/
theorem absRat_add_le (x y : Rat) :
    absRat (x + y) ≤ absRat x + absRat y := by
  unfold absRat
  split <;> split <;> split <;> grind

theorem absRat_sub_le (x y : Rat) :
    absRat (x - y) ≤ absRat x + absRat y := by
  have h := absRat_add_le x (-y)
  rw [absRat_neg] at h
  grind

/-- Reverse triangle inequality, in the form used to
lower-bound a separation from below. -/
theorem absRat_sub_absRat_le (x y : Rat) :
    absRat x - absRat y ≤ absRat (x - y) := by
  have h := absRat_add_le (x - y) y
  grind

theorem absRat_mul (x y : Rat) :
    absRat (x * y) = absRat x * absRat y := by
  by_cases hx0 : x = 0
  · subst hx0; simp [absRat]
  by_cases hy0 : y = 0
  · subst hy0; simp [absRat]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [absRat_of_nonneg hx, absRat_of_nonneg hy,
      absRat_of_nonneg (Rat.mul_nonneg hx hy)]
  · have hxy : ¬ 0 ≤ x * y := by
      intro hcon
      have h1 : 0 ≤ x * (-y) :=
        Rat.mul_nonneg hx (by grind)
      have h2 : x * (-y) = -(x * y) := by grind
      rw [h2] at h1
      have h3 : x * y = 0 := by grind
      rcases Rat.mul_eq_zero.mp h3 with h4 | h4
      · exact hx0 h4
      · exact hy0 h4
    rw [absRat_of_nonneg hx, absRat_of_neg hy,
      absRat_of_neg hxy]; grind
  · have hxy : ¬ 0 ≤ x * y := by
      intro hcon
      have h1 : 0 ≤ (-x) * y :=
        Rat.mul_nonneg (by grind) hy
      have h2 : (-x) * y = -(x * y) := by grind
      rw [h2] at h1
      have h3 : x * y = 0 := by grind
      rcases Rat.mul_eq_zero.mp h3 with h4 | h4
      · exact hx0 h4
      · exact hy0 h4
    rw [absRat_of_neg hx, absRat_of_nonneg hy,
      absRat_of_neg hxy]; grind
  · have hxy : 0 ≤ x * y := by
      have h1 : 0 ≤ (-x) * (-y) :=
        Rat.mul_nonneg (by grind) (by grind)
      have h2 : (-x) * (-y) = x * y := by grind
      rwa [h2] at h1
    rw [absRat_of_neg hx, absRat_of_neg hy,
      absRat_of_nonneg hxy]; grind

/-- The two-sided characterization of an absolute-value
bound: `|x| ≤ c` exactly when `-c ≤ x` and `x ≤ c`.  This is
the form in which parity-proxy bounds are stated. -/
theorem absRat_le_iff {x c : Rat} :
    absRat x ≤ c ↔ -c ≤ x ∧ x ≤ c := by
  unfold absRat; split <;> constructor <;> intro h <;> grind

theorem absRat_le_of_between {x c : Rat}
    (hlo : -c ≤ x) (hhi : x ≤ c) : absRat x ≤ c :=
  absRat_le_iff.mpr ⟨hlo, hhi⟩

/-- Squaring is monotone on nonnegative rationals; used to
compare energies and second moments without square roots. -/
theorem sq_le_sq_of_nonneg {a b : Rat}
    (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  have hb : 0 ≤ b := by grind
  have h1 : a * a ≤ a * b := by
    have := Rat.mul_le_mul_of_nonneg_left h ha
    grind
  have h2 : a * b ≤ b * b := by
    have := Rat.mul_le_mul_of_nonneg_right h hb
    grind
  grind

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-- A product of a nonnegative factor with a bounded factor
is bounded: the workhorse behind Markov-type tail bounds. -/
theorem mul_le_mul_of_nonneg_both {a b c d : Rat}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have hb : 0 ≤ b := by grind
  have h1 : a * c ≤ b * c := by
    have := Rat.mul_le_mul_of_nonneg_right hab hc
    grind
  have h2 : b * c ≤ b * d := by
    have := Rat.mul_le_mul_of_nonneg_left hcd hb
    grind
  grind

/-! ## Finite sums over photon numbers below a cutoff -/

/-- Sum of `f i` over photon numbers `i < n`.  This is the
only summation in the project: a truncation at cutoff `n`
keeps levels `0` through `n - 1` and discards the rest,
which the tail bounds in later modules account for. -/
@[expose] def sumBelow (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

theorem sumBelow_zero (f : Nat → Rat) : sumBelow f 0 = 0 := rfl

theorem sumBelow_succ (f : Nat → Rat) (n : Nat) :
    sumBelow f (n + 1) = sumBelow f n + f n := rfl

theorem sumBelow_one (f : Nat → Rat) : sumBelow f 1 = f 0 := by
  rw [sumBelow_succ, sumBelow_zero]; grind

theorem sumBelow_two (f : Nat → Rat) :
    sumBelow f 2 = f 0 + f 1 := by
  rw [sumBelow_succ, sumBelow_one]

/-- Sums only see values below the cutoff: changing `f` at
or above `n` does not change the truncated sum.  This is
what makes a truncation a well-defined finite model. -/
theorem sumBelow_congr {f g : Nat → Rat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) :
    sumBelow f n = sumBelow g n := by
  induction n with
  | zero => rw [sumBelow_zero, sumBelow_zero]
  | succ n ih =>
    rw [sumBelow_succ, sumBelow_succ,
      ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumBelow_nonneg {f : Nat → Rat} {n : Nat}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumBelow f n := by
  induction n with
  | zero => rw [sumBelow_zero]; grind
  | succ n ih =>
    rw [sumBelow_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

/-- Pointwise comparison passes to truncated sums.  Nearly
every bound in the project is this lemma applied to a
pointwise inequality between weight functions. -/
theorem sumBelow_le {f g : Nat → Rat} {n : Nat}
    (h : ∀ i, i < n → f i ≤ g i) :
    sumBelow f n ≤ sumBelow g n := by
  induction n with
  | zero => rw [sumBelow_zero, sumBelow_zero]; grind
  | succ n ih =>
    rw [sumBelow_succ, sumBelow_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

theorem sumBelow_add (f g : Nat → Rat) (n : Nat) :
    sumBelow (fun i => f i + g i) n
      = sumBelow f n + sumBelow g n := by
  induction n with
  | zero => rw [sumBelow_zero, sumBelow_zero, sumBelow_zero]; grind
  | succ n ih =>
    rw [sumBelow_succ, sumBelow_succ, sumBelow_succ, ih]; grind

theorem sumBelow_sub (f g : Nat → Rat) (n : Nat) :
    sumBelow (fun i => f i - g i) n
      = sumBelow f n - sumBelow g n := by
  induction n with
  | zero => rw [sumBelow_zero, sumBelow_zero, sumBelow_zero]; grind
  | succ n ih =>
    rw [sumBelow_succ, sumBelow_succ, sumBelow_succ, ih]; grind

theorem sumBelow_smul (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumBelow (fun i => c * f i) n = c * sumBelow f n := by
  induction n with
  | zero => rw [sumBelow_zero, sumBelow_zero]; grind
  | succ n ih =>
    rw [sumBelow_succ, sumBelow_succ, ih]; grind

theorem sumBelow_mul_const (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumBelow (fun i => f i * c) n = sumBelow f n * c := by
  induction n with
  | zero => rw [sumBelow_zero, sumBelow_zero]; grind
  | succ n ih =>
    rw [sumBelow_succ, sumBelow_succ, ih]; grind

theorem sumBelow_const_mul_add (a b : Rat)
    (f g : Nat → Rat) (n : Nat) :
    sumBelow (fun i => a * f i + b * g i) n
      = a * sumBelow f n + b * sumBelow g n := by
  rw [sumBelow_add, sumBelow_smul, sumBelow_smul]

/-- A single term of a nonnegative sum is at most the sum:
no level can carry more weight than the total mass. -/
theorem single_le_sumBelow {f : Nat → Rat} {n k : Nat}
    (hk : k < n) (h : ∀ i, i < n → 0 ≤ f i) :
    f k ≤ sumBelow f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumBelow_succ]
    by_cases hkn : k = n
    · subst hkn
      have h1 := sumBelow_nonneg
        (f := f) (n := k) (fun i hi => h i (by omega))
      grind
    · have hk' : k < n := by omega
      have h1 := ih hk' (fun i hi => h i (by omega))
      have h2 := h n (by omega)
      grind

/-- Enlarging the cutoff only adds nonnegative weight: mass,
mean, and odd weight are all monotone in the truncation. -/
theorem sumBelow_mono_cutoff {f : Nat → Rat} {m n : Nat}
    (hmn : m ≤ n) (h : ∀ i, i < n → 0 ≤ f i) :
    sumBelow f m ≤ sumBelow f n := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; grind
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst hm; grind
    · have hm' : m ≤ n := by omega
      rw [sumBelow_succ]
      have h1 := ih hm' (fun i hi => h i (by omega))
      have h2 := h n (by omega)
      grind

/-- The absolute value of a truncated sum is at most the sum
of absolute values.  Applied to the parity weights this is
the reason the origin proxy can never exceed the mass. -/
theorem absRat_sumBelow_le {f : Nat → Rat} {n : Nat} :
    absRat (sumBelow f n)
      ≤ sumBelow (fun i => absRat (f i)) n := by
  induction n with
  | zero =>
    rw [sumBelow_zero, sumBelow_zero]
    simp [absRat]
  | succ n ih =>
    rw [sumBelow_succ, sumBelow_succ]
    have h := absRat_add_le (sumBelow f n) (f n)
    grind

theorem sumBelow_eq_zero_of_forall {f : Nat → Rat} {n : Nat}
    (h : ∀ i, i < n → f i = 0) : sumBelow f n = 0 := by
  induction n with
  | zero => rw [sumBelow_zero]
  | succ n ih =>
    rw [sumBelow_succ, ih (fun i hi => h i (by omega)),
      h n (by omega)]; grind

/-- If a nonnegative truncated sum is zero, every kept term
is zero: a normalized distribution with no odd weight has
no weight at any odd level below the cutoff. -/
theorem eq_zero_of_sumBelow_eq_zero {f : Nat → Rat}
    {n k : Nat} (hk : k < n)
    (h : ∀ i, i < n → 0 ≤ f i)
    (hz : sumBelow f n = 0) : f k = 0 := by
  have h1 := single_le_sumBelow hk h
  have h2 := h k hk
  grind

/-! ## Spike distributions -/

/-- Weight concentrated at a single photon number: the
building block for two-level distributions such as vacuum
plus one excited level. -/
@[expose] def spike (k : Nat) (eps : Rat) (i : Nat) : Rat :=
  if i = k then eps else 0

theorem spike_self (k : Nat) (eps : Rat) :
    spike k eps k = eps := by simp [spike]

theorem spike_of_ne {k i : Nat} (h : i ≠ k) (eps : Rat) :
    spike k eps i = 0 := by simp [spike, h]

theorem spike_nonneg {k : Nat} {eps : Rat}
    (h : 0 ≤ eps) (i : Nat) : 0 ≤ spike k eps i := by
  unfold spike; split <;> grind

/-- A spike inside the cutoff contributes exactly its weight
to the truncated sum; a spike outside contributes nothing.
Truncation either keeps a level whole or drops it whole. -/
theorem sumBelow_spike (k n : Nat) (eps : Rat) :
    sumBelow (spike k eps) n = if k < n then eps else 0 := by
  induction n with
  | zero =>
    rw [sumBelow_zero]
    simp
  | succ n ih =>
    rw [sumBelow_succ, ih]
    by_cases hkn : k = n
    · subst hkn
      rw [spike_self, ite_eq_right (by omega : ¬ k < k),
        ite_eq_left (by omega : k < k + 1)]; grind
    · rw [spike_of_ne (fun h => hkn h.symm)]
      by_cases hk : k < n
      · rw [ite_eq_left hk, ite_eq_left (by omega : k < n + 1)]; grind
      · rw [ite_eq_right hk, ite_eq_right (by omega : ¬ k < n + 1)]; grind

/-- Weighted spike sum: applying any level-dependent factor
`g` (photon number, parity sign, square) to a spike picks
out the factor at the spike level.  This one lemma computes
mass, mean, and parity of every two-level distribution. -/
theorem sumBelow_weighted_spike (g : Nat → Rat)
    (k n : Nat) (eps : Rat) :
    sumBelow (fun i => g i * spike k eps i) n
      = if k < n then g k * eps else 0 := by
  induction n with
  | zero =>
    rw [sumBelow_zero]
    simp
  | succ n ih =>
    rw [sumBelow_succ, ih]
    by_cases hkn : k = n
    · subst hkn
      rw [spike_self, ite_eq_right (by omega : ¬ k < k),
        ite_eq_left (by omega : k < k + 1)]; grind
    · rw [spike_of_ne (fun h => hkn h.symm)]
      by_cases hk : k < n
      · rw [ite_eq_left hk, ite_eq_left (by omega : k < n + 1)]; grind
      · rw [ite_eq_right hk, ite_eq_right (by omega : ¬ k < n + 1)]; grind

theorem sumBelow_spike_mul (g : Nat → Rat)
    (k n : Nat) (eps : Rat) :
    sumBelow (fun i => spike k eps i * g i) n
      = if k < n then eps * g k else 0 := by
  have h := sumBelow_weighted_spike g k n eps
  have hcong : sumBelow (fun i => spike k eps i * g i) n
      = sumBelow (fun i => g i * spike k eps i) n :=
    sumBelow_congr (fun i _ => by grind)
  rw [hcong, h]
  split <;> grind

end

end LeanPool.WignerMassCompanion
