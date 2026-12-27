/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.WignerMassCompanion.Basic

/-!
# Truncated Fock weights: mass, mean photon number, parity proxy

A finite Fock truncation is a weight function `w` read only
below a cutoff `n`: `w i` is the exact rational probability
weight at photon number `i`, for `i < n`.  Three quantities
are formed from the weights, and the whole companion is
about how they constrain each other:

* `mass w n`, the total kept weight;
* `meanPhoton w n`, the mean photon number of the kept
  distribution, the finite analogue of an energy cap;
* `parityProxy w n`, even weight minus odd weight.

The parity proxy is named a proxy on purpose.  For a true
quantum state the Wigner function at the phase-space origin
is proportional to the parity expectation, so the sign and
size of the proxy track the origin value of a diagonal
Fock distribution.  But the absolute Wigner mass in
LeanPool issue #1546 (Fierthraix's proposal, original repo
`Fierthraix/wigner-mass-energy` v1.0.0, MIT, developed by
OpenAI Codex for Fierthraix) is the integral of the absolute
Wigner function over phase space, a global quantity built
from coherences between Fock levels.  A diagonal weight
distribution has no coherences, and its parity proxy is
bounded by its mass, as proved below.  Nothing here is, or
claims to be, that integral, and none of Fierthraix's
theorems is restated here.

The two structural facts of this file are the decomposition
of mass and parity into even and odd weight, and the bound
`oddWeight ≤ meanPhoton`: every odd level carries at least
one photon, so odd weight meanPhoton w nst be paid for in mean photon
number.  That single inequality drives every tradeoff in
the companion, and it is exactly the mechanism the true
Wigner-mass construction evades by using coherences and
angular structure rather than diagonal odd weight.  The
context named in issue #1546, a pure energy-bounded
restriction of Arnhem et al., Eqs. (130)-(132), with the
unrestricted conjecture refuted using mixed states, is
background only; no part of it is formalized here.
-/

namespace LeanPool.WignerMassCompanion

public section

/-! ## Definitions -/

/-- Parity sign of a photon number: `+1` at even levels,
`-1` at odd levels. -/
@[expose] def paritySign (i : Nat) : Rat :=
  if i % 2 = 0 then 1 else -1

/-- Total kept weight below the cutoff.  For a normalized
truncation this is `1`; in general it measures how meanPhoton w nch of
the distribution the truncation retained. -/
@[expose] def mass (w : Nat → Rat) (n : Nat) : Rat :=
  sumBelow w n

/-- Mean photon number of the kept weights, unnormalized:
the first moment.  For normalized weights this is the mean
photon number itself, the finite energy-like quantity. -/
@[expose] def meanPhoton (w : Nat → Rat) (n : Nat) : Rat :=
  sumBelow (fun i => (i : Rat) * w i) n

/-- Second moment of the kept weights, used for fluctuation
bounds: how spread the photon number is around its mean. -/
@[expose] def secondMoment (w : Nat → Rat) (n : Nat) : Rat :=
  sumBelow (fun i => (i : Rat) * (i : Rat) * w i) n

/-- Weight on even photon numbers below the cutoff. -/
@[expose] def evenWeight (w : Nat → Rat) (n : Nat) : Rat :=
  sumBelow (fun i => if i % 2 = 0 then w i else 0) n

/-- Weight on odd photon numbers below the cutoff.  Odd
weight is what a negative parity proxy is made of, and it
is what mean photon number has to pay for. -/
@[expose] def oddWeight (w : Nat → Rat) (n : Nat) : Rat :=
  sumBelow (fun i => if i % 2 = 0 then 0 else w i) n

/-- The parity / Wigner-origin sign proxy: even weight
minus odd weight.  Clearly a finite diagonal model: it is
not the Wigner function and not the absolute Wigner mass
of issue #1546. -/
@[expose] def parityProxy (w : Nat → Rat) (n : Nat) : Rat :=
  sumBelow (fun i => paritySign i * w i) n

/-- Weights are nonnegative at every kept level.  Outside
the cutoff the values of `w` are irrelevant and unread. -/
@[expose] def NonnegOn (w : Nat → Rat) (n : Nat) : Prop :=
  ∀ i, i < n → 0 ≤ w i

/-- A normalized truncation: nonnegative kept weights with
total mass exactly one. -/
@[expose] def Normalized (w : Nat → Rat) (n : Nat) : Prop :=
  NonnegOn w n ∧ mass w n = 1

/-! ## Parity sign arithmetic -/

theorem paritySign_zero : paritySign 0 = 1 := by
  simp [paritySign]

theorem paritySign_one : paritySign 1 = -1 := by
  simp [paritySign]

theorem paritySign_of_even {i : Nat} (h : i % 2 = 0) :
    paritySign i = 1 := by simp [paritySign, h]

theorem paritySign_of_odd {i : Nat} (h : i % 2 = 1) :
    paritySign i = -1 := by
  have h' : ¬ i % 2 = 0 := by omega
  simp [paritySign, h']

theorem paritySign_even_mul (j : Nat) :
    paritySign (2 * j) = 1 := by
  apply paritySign_of_even; omega

theorem paritySign_odd_succ (j : Nat) :
    paritySign (2 * j + 1) = -1 := by
  apply paritySign_of_odd; omega

theorem absRat_paritySign (i : Nat) :
    absRat (paritySign i) = 1 := by
  unfold paritySign absRat; split <;> split <;> grind

theorem paritySign_sq (i : Nat) :
    paritySign i * paritySign i = 1 := by
  unfold paritySign; split <;> grind

theorem paritySign_cases (i : Nat) :
    paritySign i = 1 ∨ paritySign i = -1 := by
  unfold paritySign; split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Basic bounds for nonnegative weights -/

theorem mass_nonneg {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) : 0 ≤ mass w n :=
  sumBelow_nonneg h

theorem meanPhoton_nonneg {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) : 0 ≤ meanPhoton w n := by
  apply sumBelow_nonneg
  intro i hi
  have h1 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
  exact Rat.mul_nonneg h1 (h i hi)

theorem secondMoment_nonneg {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) : 0 ≤ secondMoment w n := by
  apply sumBelow_nonneg
  intro i hi
  have h1 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
  exact Rat.mul_nonneg (Rat.mul_nonneg h1 h1) (h i hi)

theorem evenWeight_nonneg {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) : 0 ≤ evenWeight w n := by
  apply sumBelow_nonneg
  intro i hi; split
  · exact h i hi
  · grind

theorem oddWeight_nonneg {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) : 0 ≤ oddWeight w n := by
  apply sumBelow_nonneg
  intro i hi; split
  · grind
  · exact h i hi

/-- Mass splits into even and odd weight, with nothing left
over: the diagonal distribution is exhausted by the two
parity sectors. -/
theorem mass_eq_even_add_odd (w : Nat → Rat) (n : Nat) :
    mass w n = evenWeight w n + oddWeight w n := by
  unfold mass evenWeight oddWeight
  rw [← sumBelow_add]
  apply sumBelow_congr
  intro i _
  split <;> grind

/-- The parity proxy is exactly even weight minus odd
weight.  Its sign is therefore decided by which sector
carries more weight, and by nothing else. -/
theorem parityProxy_eq_even_sub_odd (w : Nat → Rat) (n : Nat) :
    parityProxy w n = evenWeight w n - oddWeight w n := by
  unfold parityProxy evenWeight oddWeight paritySign
  rw [← sumBelow_sub]
  apply sumBelow_congr
  intro i _
  split <;> grind

theorem evenWeight_le_mass {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) : evenWeight w n ≤ mass w n := by
  rw [mass_eq_even_add_odd]
  have := oddWeight_nonneg h
  grind

theorem oddWeight_le_mass {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) : oddWeight w n ≤ mass w n := by
  rw [mass_eq_even_add_odd]
  have := evenWeight_nonneg h
  grind

/-- Headline bound: the absolute parity proxy never exceeds
the mass.  For normalized weights the proxy lies in
`[-1, 1]`, so no diagonal truncation can present an origin
proxy of size `M > 1`, however the weights are chosen.
This is a statement about the proxy only; the true
absolute Wigner mass is a different, global quantity and
is not bounded this way, which is the content of the
construction proposed in issue #1546. -/
theorem abs_parity_le_mass {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) :
    absRat (parityProxy w n) ≤ mass w n := by
  rw [parityProxy_eq_even_sub_odd, mass_eq_even_add_odd]
  have he := evenWeight_nonneg h
  have ho := oddWeight_nonneg h
  apply absRat_le_of_between <;> grind

theorem parityProxy_le_mass {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) : parityProxy w n ≤ mass w n := by
  have h1 := abs_parity_le_mass h
  have h2 := le_absRat (parityProxy w n)
  grind

theorem neg_mass_le_parityProxy {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) : -mass w n ≤ parityProxy w n := by
  have h1 := abs_parity_le_mass h
  have h2 := neg_le_absRat (parityProxy w n)
  grind

/-- The key payment inequality: odd weight is at most the
mean photon number, because every odd level has photon
number at least one and even levels contribute
nonnegatively to the mean.  Negative parity in this finite
diagonal model meanPhoton w nst be bought with energy. -/
theorem oddWeight_le_mean {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) :
    oddWeight w n ≤ meanPhoton w n := by
  unfold oddWeight meanPhoton
  apply sumBelow_le
  intro i hi
  by_cases he : i % 2 = 0
  · simp [he]
    have h1 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
    exact Rat.mul_nonneg h1 (h i hi)
  · simp [he]
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · subst hi0; simp at he
      · exact hi0
    have h1 : (1 : Rat) ≤ i := by exact_mod_cast hi1
    have h2 := h i hi
    have h3 : (1 : Rat) * w i ≤ (i : Rat) * w i :=
      Rat.mul_le_mul_of_nonneg_right h1 h2
    grind

/-- Even weight beyond the vacuum also costs energy, at
twice the rate: non-vacuum even weight is at most half the
mean.  Stated for the even sector with the vacuum removed
by the factor `i / 2 ≥ 1` at even `i ≥ 2`. -/
theorem evenWeight_sub_vacuum_le_mean {w : Nat → Rat}
    {n : Nat} (h : NonnegOn w n) (hn : 0 < n) :
    evenWeight w n - w 0 ≤ meanPhoton w n / 2 := by
  have hpoint : ∀ i, i < n →
      (if i % 2 = 0 then w i else 0)
        ≤ (if i = 0 then w 0 else 0)
          + ((i : Rat) * w i) / 2 := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp; grind
    by_cases he : i % 2 = 0
    · simp [he, hi0]
      have hi2 : 2 ≤ i := by omega
      have h1 : (2 : Rat) ≤ i := by exact_mod_cast hi2
      have h2 := h i hi
      have h3 : (2 : Rat) * w i ≤ (i : Rat) * w i :=
        Rat.mul_le_mul_of_nonneg_right h1 h2
      grind
    · simp [he, hi0]
      have h1 : (0 : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
      have h2 := Rat.mul_nonneg h1 (h i hi)
      grind
  have hsum := sumBelow_le hpoint
  rw [sumBelow_add] at hsum
  have hspike : sumBelow (fun i => if i = 0 then w 0 else 0) n
      = w 0 := by
    have h1 := sumBelow_spike 0 n (w 0)
    have hcong : sumBelow (fun i => if i = 0 then w 0 else 0) n
        = sumBelow (spike 0 (w 0)) n :=
      sumBelow_congr (fun i _ => by simp [spike])
    rw [hcong, h1]
    simp [hn]
  have hmean : sumBelow (fun i => ((i : Rat) * w i) / 2) n
      = meanPhoton w n / 2 := by
    unfold meanPhoton
    have hcong : sumBelow (fun i => ((i : Rat) * w i) / 2) n
        = sumBelow (fun i => ((i : Rat) * w i) * (1 / 2)) n :=
      sumBelow_congr (fun i _ => by grind)
    rw [hcong, sumBelow_mul_const]; grind
  rw [hspike, hmean] at hsum
  unfold evenWeight
  grind

/-- The mean is at most the top kept level times the mass:
a truncation at cutoff `n` cannot have mean photon number
above `n - 1` per unit mass.  Finite support caps energy
from above just as odd weight floors it from below. -/
theorem mean_le_cutoff_mul_mass {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) :
    meanPhoton w n ≤ (n : Rat) * mass w n := by
  unfold meanPhoton mass
  rw [← sumBelow_smul]
  apply sumBelow_le
  intro i hi
  have h1 : (i : Rat) ≤ n := by
    exact_mod_cast Nat.le_of_lt hi
  have h2 := h i hi
  have h3 : (i : Rat) * w i ≤ (n : Rat) * w i :=
    Rat.mul_le_mul_of_nonneg_right h1 h2
  grind

theorem mean_le_pred_mul_mass {w : Nat → Rat} {n : Nat}
    (h : NonnegOn w n) (hn : 0 < n) :
    meanPhoton w n ≤ ((n - 1 : Nat) : Rat) * mass w n := by
  unfold meanPhoton mass
  rw [← sumBelow_smul]
  apply sumBelow_le
  intro i hi
  have h1 : (i : Rat) ≤ ((n - 1 : Nat) : Rat) := by
    exact_mod_cast (by omega : i ≤ n - 1)
  have h2 := h i hi
  have h3 : (i : Rat) * w i
      ≤ ((n - 1 : Nat) : Rat) * w i :=
    Rat.mul_le_mul_of_nonneg_right h1 h2
  grind

/-- Second moment dominates the squared mean for normalized
weights: photon number fluctuates, and the variance
`secondMoment - mean^2` is nonnegative.  Proved by writing
the variance as a weighted sum of squares. -/
theorem mean_sq_le_secondMoment {w : Nat → Rat} {n : Nat}
    (h : Normalized w n) :
    meanPhoton w n * meanPhoton w n ≤ secondMoment w n := by
  obtain ⟨hna, hmass⟩ := h
  have hvar : 0 ≤ sumBelow
      (fun i => ((i : Rat) - meanPhoton w n) * ((i : Rat) - meanPhoton w n) * w i) n := by
    apply sumBelow_nonneg
    intro i hi
    exact Rat.mul_nonneg (sq_nonneg _) (hna i hi)
  have hexpand : sumBelow
        (fun i => ((i : Rat) - meanPhoton w n) * ((i : Rat) - meanPhoton w n) * w i) n
      = secondMoment w n - 2 * meanPhoton w n * meanPhoton w n + meanPhoton w n * meanPhoton w n * mass w n := by
    unfold secondMoment mass
    have hcong : ∀ i : Nat,
        ((i : Rat) - meanPhoton w n) * ((i : Rat) - meanPhoton w n) * w i
          = ((i : Rat) * (i : Rat) * w i
              + meanPhoton w n * meanPhoton w n * w i) - (2 * meanPhoton w n) * ((i : Rat) * w i) := by
      intro i; grind
    rw [sumBelow_congr (fun i _ => hcong i),
      sumBelow_sub, sumBelow_add, sumBelow_smul, sumBelow_smul]
    unfold meanPhoton
    grind
  rw [hexpand, hmass] at hvar
  grind

/-! ## Normalized weights -/

theorem normalized_mass {w : Nat → Rat} {n : Nat}
    (h : Normalized w n) : mass w n = 1 := h.2

theorem normalized_nonneg {w : Nat → Rat} {n : Nat}
    (h : Normalized w n) : NonnegOn w n := h.1

theorem normalized_parity_mem_unit {w : Nat → Rat} {n : Nat}
    (h : Normalized w n) :
    -1 ≤ parityProxy w n ∧ parityProxy w n ≤ 1 := by
  have h1 := abs_parity_le_mass h.1
  rw [h.2] at h1
  exact absRat_le_iff.mp h1

theorem normalized_abs_parity_le_one {w : Nat → Rat}
    {n : Nat} (h : Normalized w n) :
    absRat (parityProxy w n) ≤ 1 := by
  have h1 := abs_parity_le_mass h.1
  rwa [h.2] at h1

/-- The proxy cannot present a mass above one: for every
target `M > 1`, every normalized truncation has absolute
parity proxy strictly below `M`.  Identifying the origin
proxy with absolute Wigner mass is therefore falsified
inside the finite model at every `M > 1`, before any energy
consideration.  The true mass in issue #1546 is not this
proxy and is not touched by this theorem. -/
theorem origin_proxy_cannot_reach_mass_above_one
    {w : Nat → Rat} {n : Nat} (h : Normalized w n)
    {M : Rat} (hM : 1 < M) :
    absRat (parityProxy w n) < M := by
  have h1 := normalized_abs_parity_le_one h
  grind

theorem normalized_even_add_odd {w : Nat → Rat} {n : Nat}
    (h : Normalized w n) :
    evenWeight w n + oddWeight w n = 1 := by
  rw [← mass_eq_even_add_odd, h.2]

theorem normalized_parity_eq_one_sub_two_odd
    {w : Nat → Rat} {n : Nat} (h : Normalized w n) :
    parityProxy w n = 1 - 2 * oddWeight w n := by
  rw [parityProxy_eq_even_sub_odd]
  have h1 := normalized_even_add_odd h
  grind

theorem normalized_odd_eq_half_one_sub_parity
    {w : Nat → Rat} {n : Nat} (h : Normalized w n) :
    oddWeight w n = (1 - parityProxy w n) / 2 := by
  have h1 := normalized_parity_eq_one_sub_two_odd h
  grind

theorem normalized_even_eq_half_one_add_parity
    {w : Nat → Rat} {n : Nat} (h : Normalized w n) :
    evenWeight w n = (1 + parityProxy w n) / 2 := by
  rw [parityProxy_eq_even_sub_odd] at *
  have h1 := normalized_even_add_odd h
  grind

theorem normalized_mean_nonneg {w : Nat → Rat} {n : Nat}
    (h : Normalized w n) : 0 ≤ meanPhoton w n :=
  meanPhoton_nonneg h.1

/-- Vacuum weight is at most one, and the vacuum alone
already bounds the mean from the other side: weight that
is not vacuum sits at level at least one. -/
theorem vacuum_weight_le_one {w : Nat → Rat} {n : Nat}
    (h : Normalized w n) (hn : 0 < n) : w 0 ≤ 1 := by
  have h1 := single_le_sumBelow (f := w) hn h.1
  unfold mass at h1
  rw [← h.2]
  exact h1

theorem one_sub_vacuum_le_mean {w : Nat → Rat} {n : Nat}
    (h : Normalized w n) (hn : 0 < n) :
    1 - w 0 ≤ meanPhoton w n := by
  have hpoint : ∀ i, i < n →
      (if i = 0 then (0 : Rat) else w i)
        ≤ (i : Rat) * w i := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp [hi0]
      have hi1 : 1 ≤ i := by omega
      have h1 : (1 : Rat) ≤ i := by exact_mod_cast hi1
      have h2 := h.1 i hi
      have h3 : (1 : Rat) * w i ≤ (i : Rat) * w i :=
        Rat.mul_le_mul_of_nonneg_right h1 h2
      grind
  have hsum := sumBelow_le hpoint
  have hleft : sumBelow (fun i => if i = 0 then (0 : Rat)
        else w i) n = 1 - w 0 := by
    have hcong : ∀ i : Nat,
        (if i = 0 then (0 : Rat) else w i)
          = w i - spike 0 (w 0) i := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; simp [spike]; grind
      · simp [hi0, spike_of_ne hi0]; grind
    rw [sumBelow_congr (fun i _ => hcong i), sumBelow_sub]
    have h1 := sumBelow_spike 0 n (w 0)
    rw [h1]
    simp [hn]
    have hm : sumBelow w n = 1 := h.2
    rw [hm]
  rw [hleft] at hsum
  exact hsum

/-! ## Two-level distributions -/

/-- Vacuum plus one excited level: weight `1 - eps` at
photon number zero and weight `eps` at level `k`.  The
simplest distribution that can move the parity proxy, and
the one that attains the tradeoff bound at `k = 1`. -/
@[expose] def twoLevel (k : Nat) (eps : Rat) (i : Nat) : Rat :=
  spike 0 (1 - eps) i + spike k eps i

theorem twoLevel_nonneg {k : Nat} {eps : Rat}
    (h0 : 0 ≤ eps) (h1 : eps ≤ 1) (n : Nat) :
    NonnegOn (twoLevel k eps) n := by
  intro i _
  unfold twoLevel
  have ha := spike_nonneg (k := 0) (eps := 1 - eps)
    (by grind) i
  have hb := spike_nonneg (k := k) (eps := eps) h0 i
  grind

theorem twoLevel_mass {k n : Nat} (hk : k < n) (hn : 0 < n)
    (eps : Rat) : mass (twoLevel k eps) n = 1 := by
  unfold mass twoLevel
  rw [sumBelow_add, sumBelow_spike, sumBelow_spike]
  simp [hk, hn]; grind

theorem twoLevel_normalized {k n : Nat} (hk : k < n)
    (hn : 0 < n) {eps : Rat} (h0 : 0 ≤ eps) (h1 : eps ≤ 1) :
    Normalized (twoLevel k eps) n :=
  ⟨twoLevel_nonneg h0 h1 n, twoLevel_mass hk hn eps⟩

/-- The mean of a two-level distribution is exactly level
times excited weight: energy is bought at rate `k` per unit
weight moved out of the vacuum. -/
theorem twoLevel_mean {k n : Nat} (hk : k < n) (eps : Rat) :
    meanPhoton (twoLevel k eps) n = (k : Rat) * eps := by
  unfold meanPhoton twoLevel
  have hcong : ∀ i : Nat,
      (i : Rat) * (spike 0 (1 - eps) i + spike k eps i)
        = (i : Rat) * spike 0 (1 - eps) i
          + (i : Rat) * spike k eps i := by
    intro i; grind
  rw [sumBelow_congr (fun i _ => hcong i), sumBelow_add,
    sumBelow_weighted_spike, sumBelow_weighted_spike]
  simp [hk, show (0 : Nat) < n from by omega]; grind

/-- The parity proxy of a two-level distribution is the
vacuum contribution plus the signed excited contribution:
an odd level subtracts, an even level adds back. -/
theorem twoLevel_parity {k n : Nat} (hk : k < n) (hn : 0 < n)
    (eps : Rat) :
    parityProxy (twoLevel k eps) n
      = (1 - eps) + paritySign k * eps := by
  unfold parityProxy twoLevel
  have hcong : ∀ i : Nat,
      paritySign i * (spike 0 (1 - eps) i + spike k eps i)
        = paritySign i * spike 0 (1 - eps) i
          + paritySign i * spike k eps i := by
    intro i; grind
  rw [sumBelow_congr (fun i _ => hcong i), sumBelow_add,
    sumBelow_weighted_spike, sumBelow_weighted_spike]
  simp [hk, hn, paritySign_zero]

theorem twoLevel_odd_level_parity {j n : Nat}
    (hk : 2 * j + 1 < n) (eps : Rat) :
    parityProxy (twoLevel (2 * j + 1) eps) n = 1 - 2 * eps := by
  rw [twoLevel_parity hk (by omega), paritySign_odd_succ]
  grind

theorem twoLevel_even_level_parity {j n : Nat}
    (hk : 2 * j < n) (hn : 0 < n) (eps : Rat) :
    parityProxy (twoLevel (2 * j) eps) n = 1 := by
  rw [twoLevel_parity hk hn, paritySign_even_mul]
  grind

theorem twoLevel_level_one_mean (eps : Rat) :
    meanPhoton (twoLevel 1 eps) 2 = eps := by
  rw [twoLevel_mean (by omega)]
  simp

theorem twoLevel_level_one_parity (eps : Rat) :
    parityProxy (twoLevel 1 eps) 2 = 1 - 2 * eps := by
  have h := twoLevel_odd_level_parity (j := 0) (n := 2)
    (by omega) eps
  simpa using h

theorem twoLevel_level_two_mean (eps : Rat) :
    meanPhoton (twoLevel 2 eps) 3 = 2 * eps := by
  rw [twoLevel_mean (by omega)]
  grind

theorem twoLevel_level_two_parity (eps : Rat) :
    parityProxy (twoLevel 2 eps) 3 = 1 := by
  have h := twoLevel_even_level_parity (j := 1) (n := 3)
    (by omega) (by omega) eps
  simpa using h

end

end LeanPool.WignerMassCompanion
