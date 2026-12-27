/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Sector phase evolution: the specified model

Candidate model only. Claims only what Lean proves.

This project is about *evolution and attainment* for a
specified sector dynamics, not about algebraic identities
on arbitrary states. A finite family of sectors carries
exact rational densities. One step couples every sector
toward the common sector mean with declared coupling
`coupling`: each density moves the declared fraction of
its distance to the mean. The step is iterated. The
questions are what the evolved state attains, when the
prepared uniform critical state is attained, how stable
that prepared state is, and which observations would
falsify the stated dynamics.

The sector count, the coupling, and the critical density
are declared model inputs. Nothing here derives them,
and no physical observation is claimed.
-/

namespace LeanPool.SectorPhaseEvolution

public section

/-! ## The specified sector system

Parameters and state are structures so that every
theorem names exactly the model it is about. Sectors
outside `0 .. sectors - 1` still carry density values
(the function is total) and evolve by the same formula,
but the total, the mean, and the variance read only the
declared sectors.
-/

/-- Declared parameters of the sector system: the number
of sectors, the mean-coupling fraction applied at each
step, and the critical density of the prepared phase. -/
structure SectorParams where
  /-- Number of sector coordinates included in the sums. -/
  sectors : Nat
  /-- Fraction of the mean-to-coordinate gap applied in one step. -/
  coupling : Rat
  /-- Target density for uniform preparation. -/
  critical : Rat

/-- A state of the sector system: an exact rational
density at every Nat-indexed sector. -/
structure SectorState where
  /-- Densities indexed by sector, with the cutoff supplied by the parameters. -/
  x : Nat → Rat

/-- Sum of `f` over sectors `0 .. n - 1`, by recursion
on `n` so segment theorems are inductions on length. -/
@[expose] def sumTo (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- Total density of the declared sectors. -/
@[expose] def total (p : SectorParams) (s : SectorState) : Rat :=
  sumTo s.x p.sectors

/-- Mean sector density: total over sector count.
Meaningful as an average when the sector count is
positive; the evolution formulas below hold as stated
even at the degenerate count, and every theorem that
needs a genuine average says so. -/
@[expose] def mean (p : SectorParams) (s : SectorState) : Rat :=
  total p s / (p.sectors : Rat)

/-- Deviation of sector `i` from the common mean. The
whole dynamics is the statement that deviations are
rescaled by one declared factor at each step. -/
@[expose] def deviation (p : SectorParams) (s : SectorState)
    (i : Nat) : Rat :=
  s.x i - mean p s

/-- Sector variance in sum form: the sum of squared
deviations over the declared sectors. It is deliberately
not divided by the sector count; every identity here is
exact in this form, and it vanishes exactly on uniform
states. -/
@[expose] def variance (p : SectorParams) (s : SectorState) : Rat :=
  sumTo (fun i => deviation p s i * deviation p s i) p.sectors

/-- The deviation rescaling factor of one step:
`1 - coupling`. Coupling `0` freezes deviations,
coupling `1` annihilates them in one step, coupling
above `1` overshoots to the opposite side of the mean,
and coupling outside `[0, 2]` amplifies them. -/
@[expose] def factor (p : SectorParams) : Rat :=
  1 - p.coupling

/-- One evolution step of the specified dynamics: every
sector moves the declared coupling fraction of its
distance toward the common mean. This is the dynamics;
there is no other hidden update. -/
@[expose] def step (p : SectorParams) (s : SectorState) :
    SectorState :=
  ⟨fun i => s.x i + p.coupling * (mean p s - s.x i)⟩

/-- Iterated evolution: `evolve p s t` is the state
after `t` steps of the specified dynamics. -/
@[expose] def evolve (p : SectorParams) (s : SectorState) :
    Nat → SectorState
  | 0 => s
  | t + 1 => step p (evolve p s t)

/-- One driven step: the specified step followed by a
uniform density deposit `g` at every sector. The drive
moves the mean and, being uniform, touches no deviation
beyond what the step itself does. -/
@[expose] def drivenStep (p : SectorParams) (g : Rat)
    (s : SectorState) : SectorState :=
  ⟨fun i => (step p s).x i + g⟩

/-- Iterated driven evolution with constant uniform
deposit `g` at each step. -/
@[expose] def evolveDriven (p : SectorParams) (g : Rat)
    (s : SectorState) : Nat → SectorState
  | 0 => s
  | t + 1 => drivenStep p g (evolveDriven p g s t)

/-- Rational natural power used by the sector-iteration formulas. -/
@[expose] def powR (a : Rat) (t : Nat) : Rat := a ^ t

/-- Absolute value on `Rat`, defined directly so no
library absolute value is needed. -/
@[expose] def absRat (a : Rat) : Rat :=
  if 0 ≤ a then a else -a

/-- Uniform state: every sector at density `a`. -/
@[expose] def uniformState (a : Rat) : SectorState :=
  ⟨fun _ => a⟩

/-- The prepared state: every sector at the declared
critical density. Attainment of this state, and its
stability under the evolution, are the subject of the
Attainment and Stability modules. -/
@[expose] def preparedState (p : SectorParams) : SectorState :=
  uniformState p.critical

/-- Two-sector split state around a centre `c`: sector
`0` at `c + d`, sector `1` at `c - d`, every other
sector at `c`. For at least two declared sectors its mean is
exactly `c` and its variance is exactly `2 * d * d`; it
is the explicit witness behind the stability band, the
non-uniqueness of attainment, and the falsification
thresholds. -/
@[expose] def splitState (c d : Rat) : SectorState :=
  ⟨fun i => if i = 0 then c + d else if i = 1 then c - d else c⟩

/-- A state is uniform on the declared sectors when
every declared sector sits at the common mean. -/
@[expose] def UniformOn (p : SectorParams) (s : SectorState) :
    Prop :=
  ∀ i : Nat, i < p.sectors → s.x i = mean p s

/-- A state is prepared on the declared sectors when
every declared sector sits at the critical density.
This is the attainment target. -/
@[expose] def PreparedOn (p : SectorParams) (s : SectorState) :
    Prop :=
  ∀ i : Nat, i < p.sectors → s.x i = p.critical

/-! ## Rational order helpers

Core `Rat` supplies the strict product and division
comparisons; the non-strict, squared, and absolute
forms used throughout are derived here once.
-/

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

theorem sq_eq_zero_iff {a : Rat} : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact ha
    · have := sq_pos_of_ne ha
      grind
  · intro h; rw [h]; grind

theorem sq_le_one_iff {a : Rat} : a * a ≤ 1 ↔ -1 ≤ a ∧ a ≤ 1 := by
  constructor
  · intro h
    constructor
    · by_cases hc : -1 ≤ a
      · exact hc
      · have h2 : (-1 : Rat) * (-1) < a * a := by
            have := Rat.mul_pos (show (0 : Rat) < -1 - a by grind)
              (show (0 : Rat) < -1 - a by grind)
            grind
        grind
    · by_cases hc : a ≤ 1
      · exact hc
      · have h2 : (1 : Rat) * 1 < a * a := by
            have := Rat.mul_pos (show (0 : Rat) < a - 1 by grind)
              (show (0 : Rat) < a + 1 by grind)
            grind
        grind
  · intro h
    have h1 : (0 : Rat) ≤ (1 - a) * (1 + a) :=
      Rat.mul_nonneg (by grind) (by grind)
    grind

theorem sq_lt_one_iff {a : Rat} : a * a < 1 ↔ -1 < a ∧ a < 1 := by
  constructor
  · intro h
    have hle : a * a ≤ 1 := by grind
    have hb := sq_le_one_iff.mp hle
    constructor
    · by_cases hc : a = -1
      · rw [hc] at h; grind
      · grind
    · by_cases hc : a = 1
      · rw [hc] at h; grind
      · grind
  · intro h
    have h1 : (0 : Rat) < (1 - a) * (1 + a) :=
      Rat.mul_pos (by grind) (by grind)
    grind

theorem one_le_sq_iff {a : Rat} :
    1 ≤ a * a ↔ a ≤ -1 ∨ 1 ≤ a := by
  constructor
  · intro h
    by_cases hc : a ≤ -1 ∨ 1 ≤ a
    · exact hc
    · have hlt : a * a < 1 := sq_lt_one_iff.mpr ⟨by grind, by grind⟩
      grind
  · intro h
    rcases h with h | h
    · have h1 : (0 : Rat) ≤ (-1 - a) * (-1 - a) := sq_nonneg _
      grind
    · have h1 : (0 : Rat) ≤ (a - 1) * (a + 1) :=
        Rat.mul_nonneg (by grind) (by grind)
      grind

theorem one_lt_sq_iff {a : Rat} :
    1 < a * a ↔ a < -1 ∨ 1 < a := by
  constructor
  · intro h
    by_cases hc : a < -1 ∨ 1 < a
    · exact hc
    · have hle : a * a ≤ 1 :=
        sq_le_one_iff.mpr ⟨by grind, by grind⟩
      grind
  · intro h
    rcases h with h | h
    · have h1 : (0 : Rat) < (-1 - a) * (-1 - a) :=
        sq_pos_of_ne (by grind)
      grind
    · have h1 : (0 : Rat) < (a - 1) * (a + 1) :=
        Rat.mul_pos (by grind) (by grind)
      grind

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
  · rw [absRat_of_neg (show a < 0 by grind)]; grind

theorem neg_le_absRat (a : Rat) : -a ≤ absRat a := by
  have h := le_absRat (-a)
  rw [absRat_neg] at h; exact h

theorem absRat_mul (a b : Rat) :
    absRat (a * b) = absRat a * absRat b := by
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

theorem absRat_sq (a : Rat) : absRat a * absRat a = a * a := by
  by_cases h : 0 ≤ a
  · rw [absRat_of_nonneg h]
  · rw [absRat_of_neg (show a < 0 by grind)]; grind

theorem absRat_le_iff {a b : Rat} :
    absRat a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    have h1 := le_absRat a
    have h2 := neg_le_absRat a
    constructor <;> grind
  · intro h
    by_cases ha : 0 ≤ a
    · rw [absRat_of_nonneg ha]; exact h.2
    · rw [absRat_of_neg (show a < 0 by grind)]; grind

/-! ## Powers of the deviation factor -/

theorem powR_zero (a : Rat) : powR a 0 = 1 := Rat.pow_zero a

theorem powR_succ (a : Rat) (t : Nat) :
    powR a (t + 1) = a * powR a t := (Rat.pow_succ a t).trans (Rat.mul_comm _ _)

theorem powR_one (a : Rat) : powR a 1 = a := Rat.pow_one a

theorem powR_add (a : Rat) (m n : Nat) :
    powR a (m + n) = powR a m * powR a n := by
  induction m with
  | zero => rw [powR_zero]; grind
  | succ m ih =>
    have e : m + 1 + n = (m + n) + 1 := by omega
    rw [e, powR_succ, powR_succ, ih]; grind

theorem powR_mul_powR (a b : Rat) (t : Nat) :
    powR (a * b) t = powR a t * powR b t := by
  induction t with
  | zero => rw [powR_zero, powR_zero, powR_zero]; grind
  | succ t ih => rw [powR_succ, powR_succ, powR_succ, ih]; grind

theorem powR_sq (a : Rat) (t : Nat) :
    powR a t * powR a t = powR (a * a) t := by
  rw [powR_mul_powR]

theorem powR_nonneg {a : Rat} (ha : 0 ≤ a) (t : Nat) :
    0 ≤ powR a t := by
  induction t with
  | zero => rw [powR_zero]; grind
  | succ t ih => rw [powR_succ]; exact Rat.mul_nonneg ha ih

theorem powR_pos {a : Rat} (ha : 0 < a) (t : Nat) :
    0 < powR a t := by
  induction t with
  | zero => rw [powR_zero]; grind
  | succ t ih => rw [powR_succ]; exact Rat.mul_pos ha ih

theorem powR_eq_zero_iff {a : Rat} {t : Nat} :
    powR a t = 0 ↔ a = 0 ∧ t ≠ 0 := by
  induction t with
  | zero =>
    rw [powR_zero]
    constructor
    · intro h; grind
    · intro h; exact absurd rfl h.2
  | succ t ih =>
    rw [powR_succ, Rat.mul_eq_zero]
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨h, by omega⟩
      · exact ⟨(ih.mp h).1, by omega⟩
    · intro h
      exact Or.inl h.1

theorem powR_ne_zero {a : Rat} (ha : a ≠ 0) (t : Nat) :
    powR a t ≠ 0 := by
  intro h
  exact ha (powR_eq_zero_iff.mp h).1

theorem powR_absRat (a : Rat) (t : Nat) :
    absRat (powR a t) = powR (absRat a) t := by
  induction t with
  | zero =>
    rw [powR_zero, powR_zero, absRat_of_nonneg (by grind)]
  | succ t ih =>
    rw [powR_succ, powR_succ, absRat_mul, ih]

theorem powR_le_one {a : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (t : Nat) : powR a t ≤ 1 := by
  induction t with
  | zero => rw [powR_zero]
  | succ t ih =>
    rw [powR_succ]
    have h1 : a * powR a t ≤ a * 1 :=
      Rat.mul_le_mul_of_nonneg_left ih ha0
    grind

theorem powR_sq_le_one {a : Rat} (h : a * a ≤ 1) (t : Nat) :
    powR a t * powR a t ≤ 1 := by
  rw [powR_sq]
  exact powR_le_one (sq_nonneg a) h t

theorem powR_sq_lt_one {a : Rat} (h : a * a < 1) {t : Nat}
    (ht : t ≠ 0) : powR a t * powR a t < 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [powR_sq, powR_succ]
  have hnn : (0 : Rat) ≤ powR (a * a) k :=
    powR_nonneg (sq_nonneg a) k
  have hle : powR (a * a) k ≤ 1 :=
    powR_le_one (sq_nonneg a) (by grind) k
  by_cases hk : powR (a * a) k = 0
  · rw [hk]; grind
  · have hpos : 0 < powR (a * a) k := by grind
    have h2 := Rat.mul_lt_mul_of_pos_left h hpos
    grind

/-! ## Finite segment sums -/

theorem sumTo_succ (f : Nat → Rat) (n : Nat) :
    sumTo f (n + 1) = sumTo f n + f n := rfl

theorem sumTo_add (f g : Nat → Rat) (n : Nat) :
    sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_sub (f g : Nat → Rat) (n : Nat) :
    sumTo (fun i => f i - g i) n = sumTo f n - sumTo g n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_mul_left (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumTo (fun i => c * f i) n = c * sumTo f n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_const (c : Rat) (n : Nat) :
    sumTo (fun _ => c) n = (n : Rat) * c := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
      grind
    rw [hcast]; grind

theorem sumTo_congr {f g : Nat → Rat} {n : Nat}
    (h : ∀ i : Nat, i < n → f i = g i) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ,
      ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_nonneg {f : Nat → Rat} {n : Nat}
    (h : ∀ i : Nat, i < n → 0 ≤ f i) : 0 ≤ sumTo f n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

theorem sumTo_eq_zero_of_nonneg {f : Nat → Rat} {n : Nat}
    (h : ∀ i : Nat, i < n → 0 ≤ f i) (hsum : sumTo f n = 0) :
    ∀ i : Nat, i < n → f i = 0 := by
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

theorem sumTo_sq_nonneg (f : Nat → Rat) (n : Nat) :
    0 ≤ sumTo (fun i => f i * f i) n :=
  sumTo_nonneg (fun i _ => sq_nonneg (f i))

theorem sumTo_sq_eq_zero {f : Nat → Rat} {n : Nat}
    (hsum : sumTo (fun i => f i * f i) n = 0) :
    ∀ i : Nat, i < n → f i = 0 := by
  intro i hi
  have h := sumTo_eq_zero_of_nonneg
    (fun j _ => sq_nonneg (f j)) hsum i hi
  exact sq_eq_zero_iff.mp h

theorem sumTo_le {f g : Nat → Rat} {n : Nat}
    (h : ∀ i : Nat, i < n → f i ≤ g i) :
    sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

/-! ## First facts about the model quantities -/

theorem deviation_apply (p : SectorParams) (s : SectorState)
    (i : Nat) :
    deviation p s i = s.x i - mean p s := rfl

theorem sectors_cast_ne_zero {p : SectorParams}
    (hn : 0 < p.sectors) : (p.sectors : Rat) ≠ 0 := by
  exact_mod_cast (by omega : p.sectors ≠ 0)

theorem sectors_cast_pos {p : SectorParams}
    (hn : 0 < p.sectors) : (0 : Rat) < (p.sectors : Rat) := by
  by_cases h : (0 : Rat) < (p.sectors : Rat)
  · exact h
  · have hnn : (0 : Rat) ≤ (p.sectors : Rat) := by
      exact_mod_cast Nat.zero_le p.sectors
    have : (p.sectors : Rat) = 0 := by grind
    exact absurd this (sectors_cast_ne_zero hn)

theorem total_uniform (p : SectorParams) (a : Rat) :
    total p (uniformState a) = (p.sectors : Rat) * a :=
  sumTo_const a p.sectors

theorem mean_uniform {p : SectorParams} (hn : 0 < p.sectors)
    (a : Rat) : mean p (uniformState a) = a := by
  unfold mean
  rw [total_uniform]
  have hn' := sectors_cast_ne_zero hn
  grind

theorem mean_prepared {p : SectorParams} (hn : 0 < p.sectors) :
    mean p (preparedState p) = p.critical :=
  mean_uniform hn p.critical

theorem total_eq_sectors_mul_mean {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) :
    total p s = (p.sectors : Rat) * mean p s := by
  unfold mean
  have hn' := sectors_cast_ne_zero hn
  grind

theorem sum_deviation_eq_zero {p : SectorParams}
    (hn : 0 < p.sectors) (s : SectorState) :
    sumTo (deviation p s) p.sectors = 0 := by
  have h : sumTo (deviation p s) p.sectors
      = total p s - (p.sectors : Rat) * mean p s := by
    unfold deviation total
    rw [sumTo_sub, sumTo_const]
  rw [h, total_eq_sectors_mul_mean hn s]; grind

theorem deviation_uniform {p : SectorParams}
    (hn : 0 < p.sectors) (a : Rat) (i : Nat) :
    deviation p (uniformState a) i = 0 := by
  unfold deviation
  rw [mean_uniform hn a]
  change a - a = 0
  grind

theorem variance_nonneg (p : SectorParams) (s : SectorState) :
    0 ≤ variance p s :=
  sumTo_sq_nonneg (deviation p s) p.sectors

theorem variance_uniform {p : SectorParams}
    (hn : 0 < p.sectors) (a : Rat) :
    variance p (uniformState a) = 0 := by
  unfold variance
  rw [sumTo_congr (g := fun _ => (0 : Rat))
    (fun i _ => by rw [deviation_uniform hn a i]; grind)]
  rw [sumTo_const]; grind

theorem variance_prepared {p : SectorParams}
    (hn : 0 < p.sectors) :
    variance p (preparedState p) = 0 :=
  variance_uniform hn p.critical

theorem variance_eq_zero_iff {p : SectorParams}
    (s : SectorState) :
    variance p s = 0 ↔ UniformOn p s := by
  constructor
  · intro h i hi
    have hdev := sumTo_sq_eq_zero h i hi
    unfold deviation at hdev
    grind
  · intro h
    unfold variance
    rw [sumTo_congr (g := fun _ => (0 : Rat))
      (fun i hi => by
        unfold deviation
        rw [h i hi]; grind)]
    rw [sumTo_const]; grind

theorem variance_pos_iff {p : SectorParams} (s : SectorState) :
    0 < variance p s ↔ ¬ UniformOn p s := by
  have hnn := variance_nonneg p s
  constructor
  · intro h huni
    rw [(variance_eq_zero_iff s).mpr huni] at h
    grind
  · intro h
    by_cases hv : variance p s = 0
    · exact absurd ((variance_eq_zero_iff s).mp hv) h
    · grind

theorem uniformOn_uniform {p : SectorParams}
    (hn : 0 < p.sectors) (a : Rat) :
    UniformOn p (uniformState a) := by
  intro i _
  change a = mean p (uniformState a)
  rw [mean_uniform hn a]

theorem preparedOn_prepared (p : SectorParams) :
    PreparedOn p (preparedState p) := by
  intro i _
  rfl

theorem mean_eq_of_preparedOn {p : SectorParams}
    (hn : 0 < p.sectors) {s : SectorState}
    (h : PreparedOn p s) : mean p s = p.critical := by
  have htotal : total p s = (p.sectors : Rat) * p.critical := by
    unfold total
    rw [sumTo_congr (g := fun _ => p.critical) h, sumTo_const]
  unfold mean
  rw [htotal]
  have hn' := sectors_cast_ne_zero hn
  grind

theorem mean_eq_of_uniformOn_value {p : SectorParams}
    (hn : 0 < p.sectors) {s : SectorState} {a : Rat}
    (h : ∀ i : Nat, i < p.sectors → s.x i = a) :
    mean p s = a := by
  have htotal : total p s = (p.sectors : Rat) * a := by
    unfold total
    rw [sumTo_congr (g := fun _ => a) h, sumTo_const]
  unfold mean
  rw [htotal]
  have hn' := sectors_cast_ne_zero hn
  grind

theorem deviation_eq_zero_of_uniformOn {p : SectorParams}
    {s : SectorState} (h : UniformOn p s)
    {i : Nat} (hi : i < p.sectors) :
    deviation p s i = 0 := by
  unfold deviation
  rw [h i hi]; grind

theorem splitState_zero (c d : Rat) :
    (splitState c d).x 0 = c + d := rfl

theorem splitState_one (c d : Rat) :
    (splitState c d).x 1 = c - d := rfl

theorem splitState_other {c d : Rat} {i : Nat}
    (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (splitState c d).x i = c := by
  change (if i = 0 then c + d else if i = 1 then c - d else c) = c
  rw [ite_eq_right h0, ite_eq_right h1]

private theorem sumTo_split (c d : Rat) (n : Nat) :
    sumTo (splitState c d).x (n + 2) = ((n + 2 : Nat) : Rat) * c := by
  induction n with
  | zero =>
      rw [sumTo_succ, sumTo_succ, splitState_zero, splitState_one]
      change (0 : Rat) + (c + d) + (c - d) = 2 * c
      ring
  | succ n ih =>
      have hstep : n + 1 + 2 = n + 2 + 1 := by omega
      simp only [hstep]
      rw [sumTo_succ, ih, splitState_other (by omega) (by omega)]
      push_cast
      ring

private theorem total_split_of_two_le {p : SectorParams} (hn : 2 ≤ p.sectors) (c d : Rat) :
    total p (splitState c d) = (p.sectors : Rat) * c := by
  unfold total
  conv =>
    lhs
    rw [show p.sectors = (p.sectors - 2) + 2 by omega, sumTo_split]
  rw [Nat.sub_add_cancel hn]

/-- Extra sectors at the centre preserve the mean of the split witness. -/
theorem mean_split_of_two_le {p : SectorParams} (hn : 2 ≤ p.sectors) (c d : Rat) :
    mean p (splitState c d) = c := by
  rw [mean, total_split_of_two_le hn]
  exact (div_eq_iff (sectors_cast_ne_zero (by omega))).mpr (mul_comm _ _)

private theorem sumTo_split_squares (c d : Rat) (n : Nat) :
    sumTo (fun i => ((splitState c d).x i - c) ^ 2) (n + 2) = 2 * d ^ 2 := by
  induction n with
  | zero =>
      rw [sumTo_succ, sumTo_succ, splitState_zero, splitState_one]
      change (0 : Rat) + (c + d - c) ^ 2 + (c - d - c) ^ 2 = 2 * d ^ 2
      ring
  | succ n ih =>
      have hstep : n + 1 + 2 = n + 2 + 1 := by omega
      simp only [hstep]
      rw [sumTo_succ, ih, splitState_other (by omega) (by omega)]
      ring

/-- The split witness has the same squared-deviation sum at every count at least two. -/
theorem variance_split_of_two_le {p : SectorParams} (hn : 2 ≤ p.sectors) (c d : Rat) :
    variance p (splitState c d) = 2 * (d * d) := by
  unfold variance deviation
  rw [mean_split_of_two_le hn c d, show p.sectors = p.sectors - 2 + 2 by omega]
  simpa only [pow_two] using sumTo_split_squares c d (p.sectors - 2)

theorem total_split_two {p : SectorParams} (hn : p.sectors = 2) (c d : Rat) :
    total p (splitState c d) = 2 * c := by
  simpa [hn] using total_split_of_two_le (by omega : 2 ≤ p.sectors) c d

theorem mean_split_two {p : SectorParams} (hn : p.sectors = 2) (c d : Rat) :
    mean p (splitState c d) = c :=
  mean_split_of_two_le (by omega) c d

theorem variance_split_two {p : SectorParams} (hn : p.sectors = 2) (c d : Rat) :
    variance p (splitState c d) = 2 * (d * d) :=
  variance_split_of_two_le (by omega) c d

theorem not_uniformOn_split_two {p : SectorParams}
    (hn : p.sectors = 2) {c d : Rat} (hd : d ≠ 0) :
    ¬ UniformOn p (splitState c d) := by
  intro h
  have h0 := h 0 (by omega)
  rw [splitState_zero, mean_split_two hn c d] at h0
  grind

end

end LeanPool.SectorPhaseEvolution
