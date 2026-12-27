/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-!
# Photon coherence companion: finite packets over `Rat`

This is an original companion package, written by Joe Bolle
with Kai (AI assistant), to sit beside -- not replace -- the
proposal by Fierthraix in LeanPool issue #1550, "Wigner
negativity coherence floor", and its extension issues #1546
and #1548.  Fierthraix's original repository
`Fierthraix/photon-coherence-floor` (v1.0.0, MIT) is credited
as the background source of the question.  No code is copied
from that repository, and this package does not state or
claim Fierthraix's `Photon.all_budgets` or
`Photon.sharp_rank` results; those remain Fierthraix's.

What is proved here is a deliberately finite, exact-rational
analogue.  A packet is a function `Nat -> Rat` read on its
first `n` modes.  Weights or eigenvalues `w i` have a finite
mass `sumTo w n` and a purity `sumTo (fun i => w i * w i) n`.
Coherence amplitudes `c i` have a linear sum and a squared
coherence sum.  Everything is stated for those finite sums:
there is no Wigner function, no density operator, no Hilbert
space, no continuum limit, and no measured photon data in
this package.  The link from the finite analogue to any
physical coherence floor is background motivation only and
is not proved in Lean.

The finite questions answered are the ones a reviewer can
check exactly: when mass one forces purity at most one and
when equality can hold; what floor a fixed linear coherence
sum forces on the squared sum; how much squared coherence a
rank truncation drops; how a coherence budget behaves under
adding modes, truncating, and interpolating between two
packets; and which packet data the scalar summaries fail to
identify, so that a claimed floor can be falsified rather
than merely fitted.

Provenance is mixed: the question and the original proposal
are Fierthraix's (MIT background, credited above and in the
project card); this Lean development is original work by
Joe Bolle with Kai and is licensed Apache-2.0.  Joe Bolle is
the responsible author.  Claims only what Lean proves.
-/

namespace LeanPool.PhotonCoherenceCompanion

public section

/-! ## Finite sums

`sumTo f n` is the sum of `f 0, ..., f (n-1)`.  It is the
only summation device in the package, so every "finite
spectral" statement below is a statement about an explicit
finite list of rational modes, with no hidden limit. -/

/-- Sum of the first `n` values of `f`. -/
@[expose] def sumTo (f : Nat -> Rat) : Nat -> Rat
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_zero (f : Nat -> Rat) : sumTo f 0 = 0 := rfl

theorem sumTo_succ (f : Nat -> Rat) (n : Nat) :
    sumTo f (n + 1) = sumTo f n + f n := rfl

theorem sumTo_one (f : Nat -> Rat) : sumTo f 1 = f 0 := by
  simp [sumTo]; grind

theorem sumTo_two (f : Nat -> Rat) :
    sumTo f 2 = f 0 + f 1 := by
  simp [sumTo]; grind

theorem sumTo_three (f : Nat -> Rat) :
    sumTo f 3 = f 0 + f 1 + f 2 := by
  simp [sumTo]; grind

/-- Two packets agreeing on the first `n` modes have the
same finite sum, whatever they do afterwards.  This is the
basic identifiability limit of every finite summary. -/
theorem sumTo_ext {f g : Nat -> Rat} {n : Nat}
    (h : ∀ i, i < n -> f i = g i) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ,
      ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumTo_nonneg {f : Nat -> Rat} {n : Nat}
    (h : ∀ i, i < n -> 0 <= f i) :
    0 <= sumTo f n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

theorem sumTo_pos_of_term_pos {f : Nat -> Rat} {n i : Nat}
    (hi : i < n) (hpos : 0 < f i)
    (h : ∀ j, j < n -> 0 <= f j) :
    0 < sumTo f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumTo_succ]
    by_cases hin : i = n
    · subst hin
      have h1 := sumTo_nonneg
        (f := f) (n := i) (fun j hj => h j (by omega))
      grind
    · have hi' : i < n := by omega
      have h1 := ih hi' (fun j hj => h j (by omega))
      have h2 := h n (by omega)
      grind

theorem term_le_sumTo {f : Nat -> Rat} {n i : Nat}
    (hi : i < n) (h : ∀ j, j < n -> 0 <= f j) :
    f i <= sumTo f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumTo_succ]
    by_cases hin : i = n
    · subst hin
      have h1 := sumTo_nonneg
        (f := f) (n := i) (fun j hj => h j (by omega))
      grind
    · have hi' : i < n := by omega
      have h1 := ih hi' (fun j hj => h j (by omega))
      have h2 := h n (by omega)
      grind

/-- A finite sum of nonnegative terms is zero only termwise.
This is the engine behind every equality case below. -/
theorem term_eq_zero_of_sumTo_eq_zero {f : Nat -> Rat}
    {n i : Nat} (hi : i < n)
    (h : ∀ j, j < n -> 0 <= f j)
    (hsum : sumTo f n = 0) :
    f i = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumTo_succ] at hsum
    have hnn := sumTo_nonneg
      (f := f) (n := n) (fun j hj => h j (by omega))
    have hn := h n (by omega)
    by_cases hin : i = n
    · subst hin; grind
    · have hi' : i < n := by omega
      exact ih hi' (fun j hj => h j (by omega)) (by grind)

theorem sumTo_le_of_pointwise {f g : Nat -> Rat} {n : Nat}
    (h : ∀ i, i < n -> f i <= g i) :
    sumTo f n <= sumTo g n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    grind

theorem sumTo_add (f g : Nat -> Rat) (n : Nat) :
    sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_sub (f g : Nat -> Rat) (n : Nat) :
    sumTo (fun i => f i - g i) n = sumTo f n - sumTo g n := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_const_mul (a : Rat) (f : Nat -> Rat) (n : Nat) :
    sumTo (fun i => a * f i) n = a * sumTo f n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_mul_const (a : Rat) (f : Nat -> Rat) (n : Nat) :
    sumTo (fun i => f i * a) n = sumTo f n * a := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih]; grind

theorem sumTo_const (a : Rat) (n : Nat) :
    sumTo (fun _ => a) n = (n : Rat) * a := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo_succ, ih]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
    rw [hcast]; grind

theorem sumTo_zero_fun (n : Nat) :
    sumTo (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, ih]; grind

/-- Adding modes with nonnegative terms never decreases a
finite sum.  Budgets therefore cannot be rescued by
extending a packet; see the falsification module. -/
theorem sumTo_mono_n {f : Nat -> Rat} {n m : Nat}
    (hnm : n <= m) (h : ∀ i, i < m -> 0 <= f i) :
    sumTo f n <= sumTo f m := by
  obtain ⟨k, rfl⟩ := Nat.le.dest hnm
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : n + (k + 1) = (n + k) + 1 := by omega
    rw [hstep, sumTo_succ]
    have h1 := ih (by omega) (fun i hi => h i (by omega))
    have h2 := h (n + k) (by omega)
    grind

/-- Splitting a finite sum at a mode boundary: the head and
the shifted tail.  Rank truncation is this split applied to
squared amplitudes. -/
theorem sumTo_add_modes (f : Nat -> Rat) (n k : Nat) :
    sumTo f (n + k)
      = sumTo f n + sumTo (fun i => f (n + i)) k := by
  induction k with
  | zero => simp only [sumTo]; grind
  | succ k ih =>
    have hstep : n + (k + 1) = (n + k) + 1 := by omega
    rw [hstep, sumTo_succ, ih, sumTo_succ]
    grind

theorem sumTo_eq_zero_of_pointwise {f : Nat -> Rat} {n : Nat}
    (h : ∀ i, i < n -> f i = 0) :
    sumTo f n = 0 := by
  rw [← sumTo_zero_fun n]
  exact sumTo_ext h

/-! ## Squares and absolute value on `Rat`

Lean core has no square root on `Rat`, so every floor and
budget in this package is compared in squares.  That is a
feature for exactness: no rounding enters any statement. -/

theorem sq_nonneg (x : Rat) : 0 <= x * x := by
  by_cases hx : 0 <= x
  · exact Rat.mul_nonneg hx hx
  · have h := Rat.mul_nonneg (show (0 : Rat) <= -x by grind)
      (show (0 : Rat) <= -x by grind)
    grind

theorem sq_pos_of_ne {x : Rat} (h : x ≠ 0) : 0 < x * x := by
  have h1 := sq_nonneg x
  by_cases h2 : x * x = 0
  · exfalso
    by_cases hx : 0 <= x
    · by_cases hx0 : x = 0
      · exact h hx0
      · have := Rat.mul_pos (show 0 < x by grind)
          (show 0 < x by grind)
        grind
    · have := Rat.mul_pos (show (0 : Rat) < -x by grind)
        (show (0 : Rat) < -x by grind)
      grind
  · grind

theorem sq_eq_zero_iff {x : Rat} : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · have := sq_pos_of_ne hx; grind
  · intro h; rw [h]; grind

theorem sq_le_sq_of_nonneg {a b : Rat}
    (hab : a <= b) (ha : 0 <= a) :
    a * a <= b * b := by
  have h1 : a * a <= b * a :=
    Rat.mul_le_mul_of_nonneg_right hab ha
  have h2 : b * a <= b * b :=
    Rat.mul_le_mul_of_nonneg_left hab (by grind)
  grind

theorem le_of_sq_le_sq_nonneg {a b : Rat}
    (h : a * a <= b * b) (_ha : 0 <= a) (hb : 0 <= b) :
    a <= b := by
  by_cases hab : a <= b
  · exact hab
  · exfalso
    have hlt : b * b < a * a := by
      have h1 : b * b <= b * a :=
        Rat.mul_le_mul_of_nonneg_left (show b <= a by grind) hb
      have h2 : b * a < a * a :=
        Rat.mul_lt_mul_of_pos_right (show b < a by grind)
          (show (0 : Rat) < a by grind)
      grind
    grind

theorem sq_lt_sq_of_nonneg {a b : Rat}
    (hab : a < b) (ha : 0 <= a) :
    a * a < b * b := by
  have h1 : a * a <= a * b :=
    Rat.mul_le_mul_of_nonneg_left (by grind) ha
  have h2 : a * b < b * b :=
    Rat.mul_lt_mul_of_pos_right hab (show (0 : Rat) < b by grind)
  grind

theorem mul_le_mul_nonneg {a b c d : Rat}
    (hab : a <= b) (hcd : c <= d) (ha : 0 <= a) (hc : 0 <= c) :
    a * c <= b * d := by
  have h1 : a * c <= b * c :=
    Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 : b * c <= b * d :=
    Rat.mul_le_mul_of_nonneg_left hcd (by grind)
  grind

theorem le_of_mul_le_mul_pos {a b c : Rat} (hc : 0 < c)
    (h : a * c <= b * c) : a <= b := by
  by_cases hab : a <= b
  · exact hab
  · exfalso
    have hlt : b * c < a * c :=
      Rat.mul_lt_mul_of_pos_right (show b < a by grind) hc
    grind

theorem lt_of_mul_lt_mul_pos {a b c : Rat} (hc : 0 < c)
    (h : a * c < b * c) : a < b := by
  by_cases hab : a < b
  · exact hab
  · exfalso
    have hle : b * c <= a * c :=
      Rat.mul_le_mul_of_nonneg_right (show b <= a by grind) (show (0 : Rat) <= c by grind)
    grind

/-- Absolute value on `Rat`, defined here so sign-blindness
of squared coherence can be stated without Mathlib. -/
@[expose] def absRat (x : Rat) : Rat := if 0 <= x then x else -x

theorem absRat_of_nonneg {x : Rat} (h : 0 <= x) :
    absRat x = x := by simp [absRat, h]

theorem absRat_of_neg {x : Rat} (h : ¬ 0 <= x) :
    absRat x = -x := by simp [absRat, h]

theorem absRat_nonneg (x : Rat) : 0 <= absRat x := by
  unfold absRat; split <;> grind

theorem le_absRat (x : Rat) : x <= absRat x := by
  unfold absRat; split <;> grind

theorem neg_le_absRat (x : Rat) : -x <= absRat x := by
  unfold absRat; split <;> grind

theorem absRat_neg (x : Rat) : absRat (-x) = absRat x := by
  unfold absRat; split <;> split <;> grind

theorem absRat_sq (x : Rat) :
    absRat x * absRat x = x * x := by
  unfold absRat; split <;> grind

theorem absRat_eq_zero_iff {x : Rat} :
    absRat x = 0 ↔ x = 0 := by
  unfold absRat; split <;> grind

theorem sq_le_of_absRat_le {x c : Rat} (_hc : 0 <= c)
    (h : absRat x <= c) : x * x <= c * c := by
  rw [← absRat_sq x]
  exact sq_le_sq_of_nonneg h (absRat_nonneg x)

theorem absRat_le_of_sq_le {x c : Rat} (hc : 0 <= c)
    (h : x * x <= c * c) : absRat x <= c := by
  rw [← absRat_sq x] at h
  exact le_of_sq_le_sq_nonneg h (absRat_nonneg x) hc

/-! ## Packet summaries

Four scalar summaries of a finite packet.  `mass` and
`purity` read a weight/eigenvalue packet; `coherenceSum`
and `coherenceSq` read an amplitude packet.  Purity and
squared coherence are the same formula on different
interpretations, and that identification is proved, not
assumed silently. -/

/-- Total finite weight of the first `n` modes. -/
@[expose] def mass (w : Nat -> Rat) (n : Nat) : Rat :=
  sumTo w n

/-- Sum of squared weights: the finite purity analogue. -/
@[expose] def purity (w : Nat -> Rat) (n : Nat) : Rat :=
  sumTo (fun i => w i * w i) n

/-- Linear coherence sum of the first `n` amplitudes. -/
@[expose] def coherenceSum (c : Nat -> Rat) (n : Nat) : Rat :=
  sumTo c n

/-- Squared coherence sum of the first `n` amplitudes.
Budgets in this package bound this quantity. -/
@[expose] def coherenceSq (c : Nat -> Rat) (n : Nat) : Rat :=
  sumTo (fun i => c i * c i) n

theorem mass_zero (w : Nat -> Rat) : mass w 0 = 0 := rfl

theorem mass_succ (w : Nat -> Rat) (n : Nat) :
    mass w (n + 1) = mass w n + w n := rfl

theorem purity_zero (w : Nat -> Rat) : purity w 0 = 0 := rfl

theorem purity_succ (w : Nat -> Rat) (n : Nat) :
    purity w (n + 1) = purity w n + w n * w n := rfl

theorem coherenceSum_zero (c : Nat -> Rat) :
    coherenceSum c 0 = 0 := rfl

theorem coherenceSum_succ (c : Nat -> Rat) (n : Nat) :
    coherenceSum c (n + 1) = coherenceSum c n + c n := rfl

theorem coherenceSq_zero (c : Nat -> Rat) :
    coherenceSq c 0 = 0 := rfl

theorem coherenceSq_succ (c : Nat -> Rat) (n : Nat) :
    coherenceSq c (n + 1) = coherenceSq c n + c n * c n := rfl

theorem purity_eq_coherenceSq (w : Nat -> Rat) (n : Nat) :
    purity w n = coherenceSq w n := rfl

theorem coherenceSq_nonneg (c : Nat -> Rat) (n : Nat) :
    0 <= coherenceSq c n :=
  sumTo_nonneg (fun i _ => sq_nonneg (c i))

theorem purity_nonneg (w : Nat -> Rat) (n : Nat) :
    0 <= purity w n :=
  sumTo_nonneg (fun i _ => sq_nonneg (w i))

theorem mass_nonneg {w : Nat -> Rat} {n : Nat}
    (h : ∀ i, i < n -> 0 <= w i) :
    0 <= mass w n :=
  sumTo_nonneg h

theorem coherenceSq_ext {c d : Nat -> Rat} {n : Nat}
    (h : ∀ i, i < n -> c i = d i) :
    coherenceSq c n = coherenceSq d n :=
  sumTo_ext (fun i hi => by rw [h i hi])

theorem mass_ext {w v : Nat -> Rat} {n : Nat}
    (h : ∀ i, i < n -> w i = v i) :
    mass w n = mass v n :=
  sumTo_ext h

theorem purity_ext {w v : Nat -> Rat} {n : Nat}
    (h : ∀ i, i < n -> w i = v i) :
    purity w n = purity v n :=
  sumTo_ext (fun i hi => by rw [h i hi])

theorem coherenceSum_ext {c d : Nat -> Rat} {n : Nat}
    (h : ∀ i, i < n -> c i = d i) :
    coherenceSum c n = coherenceSum d n :=
  sumTo_ext h

theorem coherenceSq_mono_n (c : Nat -> Rat) {n m : Nat}
    (hnm : n <= m) :
    coherenceSq c n <= coherenceSq c m :=
  sumTo_mono_n hnm (fun i _ => sq_nonneg (c i))

theorem purity_mono_n (w : Nat -> Rat) {n m : Nat}
    (hnm : n <= m) :
    purity w n <= purity w m :=
  sumTo_mono_n hnm (fun i _ => sq_nonneg (w i))

theorem mass_mono_n {w : Nat -> Rat} {n m : Nat}
    (hnm : n <= m) (h : ∀ i, i < m -> 0 <= w i) :
    mass w n <= mass w m :=
  sumTo_mono_n hnm h

theorem coherenceSq_le_of_pointwise_sq {c d : Nat -> Rat}
    {n : Nat}
    (h : ∀ i, i < n -> c i * c i <= d i * d i) :
    coherenceSq c n <= coherenceSq d n :=
  sumTo_le_of_pointwise h

theorem coherenceSq_le_of_absRat_le {c d : Nat -> Rat}
    {n : Nat}
    (h : ∀ i, i < n -> absRat (c i) <= absRat (d i)) :
    coherenceSq c n <= coherenceSq d n := by
  apply coherenceSq_le_of_pointwise_sq
  intro i hi
  rw [← absRat_sq (c i), ← absRat_sq (d i)]
  exact sq_le_sq_of_nonneg (h i hi) (absRat_nonneg (c i))

/-- Scaling every amplitude by `a` scales squared coherence
by `a * a`; there is no linear escape from a budget. -/
theorem coherenceSq_scale (a : Rat) (c : Nat -> Rat)
    (n : Nat) :
    coherenceSq (fun i => a * c i) n
      = (a * a) * coherenceSq c n := by
  unfold coherenceSq
  rw [← sumTo_const_mul]
  apply sumTo_ext
  intro i _
  grind

theorem mass_scale (a : Rat) (w : Nat -> Rat) (n : Nat) :
    mass (fun i => a * w i) n = a * mass w n :=
  sumTo_const_mul a w n

theorem coherenceSum_scale (a : Rat) (c : Nat -> Rat)
    (n : Nat) :
    coherenceSum (fun i => a * c i) n
      = a * coherenceSum c n :=
  sumTo_const_mul a c n

theorem coherenceSq_neg (c : Nat -> Rat) (n : Nat) :
    coherenceSq (fun i => -c i) n = coherenceSq c n := by
  apply sumTo_ext
  intro i _
  grind

theorem coherenceSum_neg (c : Nat -> Rat) (n : Nat) :
    coherenceSum (fun i => -c i) n = -coherenceSum c n := by
  have h := coherenceSum_scale (-1) c n
  have hext : coherenceSum (fun i => -c i) n
      = coherenceSum (fun i => (-1) * c i) n :=
    sumTo_ext (fun i _ => by grind)
  rw [hext, h]
  grind

theorem coherenceSq_const (a : Rat) (n : Nat) :
    coherenceSq (fun _ => a) n = (n : Rat) * (a * a) :=
  sumTo_const (a * a) n

theorem coherenceSum_const (a : Rat) (n : Nat) :
    coherenceSum (fun _ => a) n = (n : Rat) * a :=
  sumTo_const a n

theorem mass_const (a : Rat) (n : Nat) :
    mass (fun _ => a) n = (n : Rat) * a :=
  sumTo_const a n

theorem purity_const (a : Rat) (n : Nat) :
    purity (fun _ => a) n = (n : Rat) * (a * a) :=
  sumTo_const (a * a) n

/-- A single squared term never exceeds the whole squared
sum: one mode alone can already break a budget. -/
theorem term_sq_le_coherenceSq {c : Nat -> Rat} {n i : Nat}
    (hi : i < n) :
    c i * c i <= coherenceSq c n :=
  term_le_sumTo hi (fun j _ => sq_nonneg (c j))

theorem term_le_mass {w : Nat -> Rat} {n i : Nat}
    (hi : i < n) (h : ∀ j, j < n -> 0 <= w j) :
    w i <= mass w n :=
  term_le_sumTo hi h

theorem coherenceSq_pos_of_term_ne {c : Nat -> Rat}
    {n i : Nat} (hi : i < n) (h : c i ≠ 0) :
    0 < coherenceSq c n :=
  sumTo_pos_of_term_pos hi (sq_pos_of_ne h)
    (fun j _ => sq_nonneg (c j))

theorem term_eq_zero_of_coherenceSq_eq_zero
    {c : Nat -> Rat} {n i : Nat} (hi : i < n)
    (h : coherenceSq c n = 0) :
    c i = 0 := by
  have h1 : c i * c i = 0 :=
    term_eq_zero_of_sumTo_eq_zero hi
      (fun j _ => sq_nonneg (c j)) h
  exact sq_eq_zero_iff.mp h1

theorem coherenceSq_eq_zero_iff {c : Nat -> Rat} {n : Nat} :
    coherenceSq c n = 0 ↔ ∀ i, i < n -> c i = 0 := by
  constructor
  · intro h i hi
    exact term_eq_zero_of_coherenceSq_eq_zero hi h
  · intro h
    apply sumTo_eq_zero_of_pointwise
    intro i hi
    rw [h i hi]; grind

end

end LeanPool.PhotonCoherenceCompanion
