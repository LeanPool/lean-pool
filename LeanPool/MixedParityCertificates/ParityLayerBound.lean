/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# The layer bound for fault-tolerant parity certificates

The rank and graph inputs are explicit. On one support the leading positions
of the evaluation images give the strictly falling positive increments. A
separate trace is used for each suffix of the support. Clearing denominators
locally gives a sharp integer optimization problem, also for zero weights.
-/

@[expose] public section
namespace ParityLayerBound

/-! ## Leading positions

Only the nonzero coordinates of the vectors are needed. A family consists of
the supports of vectors in an image space, restricted to positions below r.
For distinct labels the support of (T - t_j I)x is that of x with j erased.
-/

/-- A support pattern specified by a predicate on natural number coordinates. -/
abbrev Pattern := Nat → Prop
/-- A collection of support patterns. -/
abbrev Family := Pattern → Prop

/-- Some pattern in L has j as its least occupied coordinate. -/
def pivot (L : Family) (j : Nat) : Prop :=
  ∃ x, L x ∧ x j ∧ ∀ k, k < j → ¬ x k

/-- The natural number one if p holds and zero otherwise. -/
noncomputable def mark (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

/-- The number of indices below the given bound at which p holds. -/
noncomputable def count (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => count p n + mark (p n)

/-- The number of distinct leading positions below r attained by patterns in L. -/
noncomputable def width (r : Nat) (L : Family) := count (pivot L) r

private theorem mark_mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  by_cases hp : p
  · simp [mark, hp, h hp]
  · simp [mark, hp]

private theorem count_mono {p q : Nat → Prop} (sub : ∀ j, p j → q j) (n : Nat) :
    count p n ≤ count q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (mark_mono (sub n))

private theorem count_strict {p q : Nat → Prop} (sub : ∀ j, p j → q j)
    {n k : Nat} (hk : k < n) (miss : ¬ p k) (hit : q k) :
    count p n + 1 ≤ count q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [count, count]
    by_cases e : k = n
    · subst k
      have := count_mono sub n
      simp only [mark, ite_eq_right miss, ite_eq_left hit]
      omega
    · have h := ih (by omega)
      have m := mark_mono (sub n)
      omega

private theorem last_pivot {p : Nat → Prop} {r : Nat} (h : 0 < count p r) :
    ∃ j, j < r ∧ p j ∧ ∀ k, k < r → p k → k ≤ j := by
  induction r with
  | zero => simp [count] at h
  | succ r ih =>
    by_cases e : p r
    · exact ⟨r, by omega, e, fun _ _ _ => by omega⟩
    · simp only [count, mark, ite_eq_right e, Nat.add_zero] at h
      obtain ⟨j, hj, pj, top⟩ := ih h
      refine ⟨j, by omega, pj, ?_⟩
      intro k hk pk
      have ne : k ≠ r := fun he => e (he ▸ pk)
      exact top k (by omega) pk

private theorem first_position {p : Nat → Prop} {r : Nat} (h : ∃ j, j < r ∧ p j) :
    ∃ k, k < r ∧ p k ∧ ∀ u, u < k → ¬ p u := by
  induction r with
  | zero => obtain ⟨_, h', _⟩ := h; omega
  | succ r ih =>
    by_cases e : ∃ j, j < r ∧ p j
    · obtain ⟨k, hk, pk, low⟩ := ih e
      exact ⟨k, by omega, pk, low⟩
    · obtain ⟨j, hj, pj⟩ := h
      exact ⟨j, hj, pj, fun u hu pu => e ⟨u, by omega, pu⟩⟩

/-- U is the image at the next dimension and L the one at the current
dimension. The last field follows from zero coordinate sum in U. -/
structure ImageStep (r : Nat) (L U : Family) : Prop where
  /-- Every pattern in U also belongs to L. -/
  incl : ∀ x, U x → L x
  /-- Erasing any coordinate below r from a pattern in U gives a pattern in L. -/
  erase : ∀ x, U x → ∀ j, j < r → L (fun u => x u ∧ u ≠ j)
  /-- Any occupied coordinate below r in a pattern of U has another occupied coordinate below r. -/
  spread : ∀ x, U x → ∀ j, j < r → x j → ∃ k, k < r ∧ x k ∧ k ≠ j

/-- Erase the last possible leading coordinate in U. The remaining vector
has a leading coordinate strictly further to the right in L. -/
theorem width_drop {r : Nat} {L U : Family} (s : ImageStep r L U)
    (pos : 0 < width r U) : width r U + 1 ≤ width r L := by
  obtain ⟨j, hj, ⟨x, xu, xj, low⟩, top⟩ :=
    last_pivot (p := pivot U) (r := r) pos
  obtain ⟨i, hi, xi, ne⟩ := s.spread x xu j hj xj
  obtain ⟨k, hk, ⟨xk, nk⟩, first⟩ :=
    first_position (p := fun u => x u ∧ u ≠ j) (r := r) ⟨i, hi, xi, ne⟩
  have later : j < k := by
    have : ¬ k < j := fun h => low k h xk
    omega
  refine count_strict (p := pivot U) (q := pivot L) ?_ hk ?_ ?_
  · rintro u ⟨y, yu, hy, yl⟩
    exact ⟨y, s.incl y yu, hy, yl⟩
  · intro hp
    have := top k hk hp
    omega
  · exact ⟨_, s.erase x xu j hj, ⟨xk, nk⟩, first⟩

/-! ## Ranks on a fixed support -/

/-- Ranks starting at zero whose increments from dimension one decrease strictly until zero. -/
structure Trace where
  /-- The rank at each dimension. -/
  rho : Nat → Nat
  /-- The rank increments indexed by the new dimension, with index zero unconstrained. -/
  delta : Nat → Nat
  /-- The rank at dimension zero is zero. -/
  zero : rho 0 = 0
  /-- The rank at dimension i + 1 is the rank at dimension i plus the increment at i + 1. -/
  step : ∀ i, rho (i+1) = rho i + delta (i+1)
  /-- Every positive increment after dimension one is smaller than its predecessor. -/
  drop : ∀ i, 0 < i → 0 < delta (i+1) → delta (i+1) + 1 ≤ delta i

/-- The rank trace whose increments are the widths of the given image families. -/
noncomputable def traceOfImages (r : Nat) (rho : Nat → Nat) (L : Nat → Family)
    (zero : rho 0 = 0) (rank : ∀ i, rho (i+1) = rho i + width r (L (i+1)))
    (step : ∀ i, 0 < i → ImageStep r (L i) (L (i+1))) : Trace where
  rho := rho
  delta := fun i => width r (L i)
  zero := zero
  step := rank
  drop := fun i hi => width_drop (step i hi)

/-- A later rank increase excludes a zero increment immediately after d. -/
theorem Trace.next_pos (t : Trace) {d : Nat}
    (later : ∃ n, t.rho d < t.rho (d+n)) : 0 < t.delta (d+1) := by
  obtain ⟨k, hk⟩ := later
  by_cases pos : 0 < t.delta (d+1)
  · exact pos
  have zero : t.delta (d+1) = 0 := Nat.le_antisymm (Nat.not_lt.mp pos) (Nat.zero_le _)
  have plateau (n : Nat) : t.rho (d+n) = t.rho d ∧ t.delta (d+n+1) = 0 := by
    induction n with
    | zero => exact ⟨rfl, zero⟩
    | succ n ih =>
      change t.rho (d+n+1) = t.rho d ∧ t.delta (d+n+1+1) = 0
      constructor
      · rw [t.step (d+n), ih.2, Nat.add_zero, ih.1]
      · refine Nat.le_antisymm ?_ (Nat.zero_le _)
        apply Nat.not_lt.mp
        intro more
        have dec := t.drop (d+n+1) (by omega) more
        rw [ih.2] at dec
        omega
  rw [(plateau k).1] at hk
  exact False.elim (Nat.lt_irrefl _ hk)

theorem Trace.staircase (t : Trace) (d : Nat) (pos : 0 < t.delta (d+1)) :
    d*(d+1) + 2*d*t.delta (d+1) ≤ 2*t.rho d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have dec := t.drop (d+1) (by omega) pos
    have prev := ih (by omega)
    have mul := Nat.mul_le_mul_left (2*(d+1)) dec
    rw [t.step d]
    change (d+1)*(d+1+1) + 2*(d+1)*t.delta (d+1+1) ≤ 2*(t.rho d + t.delta (d+1))
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at mul prev ⊢
    omega

/-- The denominator-free version of the half-unit rank gap. -/
theorem Trace.gap (t : Trace) {d : Nat} (later : ∃ n, t.rho d < t.rho (d+n)) :
    2*d*t.rho (d+1) + d*(d+1) ≤ 2*(d+1)*t.rho d := by
  have st := t.staircase d (t.next_pos later)
  rw [t.step d]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at st ⊢
  omega

/-! ## Telescoping without division

The interval starts at d and includes both d and d+n. In particular n = 0
denotes a single layer. A zero value at an interior index keeps its rank gap.
-/

/-- The sum of g over the inclusive interval from d through d plus n. -/
def segment (g : Nat → Nat) : Nat → Nat → Nat
  | d, 0 => g d
  | d, n+1 => g d + segment g (d+1) n

theorem segment_mono {g h : Nat → Nat} (d n : Nat)
    (le : ∀ i, d ≤ i → i ≤ d+n → g i ≤ h i) :
    segment g d n ≤ segment h d n := by
  induction n generalizing d with
  | zero => exact le d (by omega) (by omega)
  | succ n ih =>
    rw [segment, segment]
    exact Nat.add_le_add (le d (by omega) (by omega))
      (ih (d+1) (fun i hi hi' => le i (by omega) (by omega)))

/-- The data on H_d, with top layer D = 2 + n. The split uses ranks in the
same dimension on two supports. The increase compares two ranks on exactly
one support. In particular it does not depend on a d being positive. -/
structure Layers (r n : Nat) (a : Nat → Nat) where
  /-- The rank trace for each suffix of the support. -/
  tr : Nat → Trace
  /-- The rank at dimension two on the second suffix plus three is at most twice r. -/
  initial : (tr 2).rho 2 + 3 ≤ 2*r
  /-- At layer d, rank at d equals the layer size plus rank at d on the next suffix. -/
  split : ∀ d, 2 ≤ d → d ≤ 2+n →
    (tr d).rho d = a d + (tr (d+1)).rho d
  /-- Below the top layer, the next suffix gains rank at some dimension above d. -/
  increase : ∀ d, 2 ≤ d → d < 2+n →
    ∃ k, (tr (d+1)).rho d < (tr (d+1)).rho (d+k)

/-- Integer tests for the normalized support budget. -/
def Budget (r n : Nat) (a : Nat → Nat) : Prop :=
  ∀ (p : Nat → Nat) (C : Nat), (∀ i, 2 ≤ i → i ≤ 2+n → i*p i ≤ C) →
    2*segment (fun i => p i*a i) 2 n + (2+n+1)*C ≤ 2*r*C

/-- A common denominator Q and the exact quotients P i = Q/i. -/
theorem common_test (n : Nat) :
    ∃ (Q : Nat) (P : Nat → Nat), 0 < Q ∧ ∀ i, 2 ≤ i → i ≤ 2+n → i*P i = Q := by
  induction n with
  | zero =>
    refine ⟨2, fun _ => 1, by omega, ?_⟩
    intro i lo hi
    change i*1 = 2
    omega
  | succ n ih =>
    obtain ⟨Q, P, pos, eq⟩ := ih
    refine ⟨Q*(2+n+1), fun i => if i = 2+n+1 then Q else P i*(2+n+1),
      Nat.mul_pos pos (by omega), ?_⟩
    intro i lo hi
    change i*(if i = 2+n+1 then Q else P i*(2+n+1)) = Q*(2+n+1)
    by_cases e : i = 2+n+1
    · rw [ite_eq_left e, e, Nat.mul_comm]
    · rw [ite_eq_right e, ← Nat.mul_assoc, eq i lo (by omega)]

private theorem scaled_segment {g h : Nat → Nat} (d n Q C : Nat)
    (le : ∀ i, d ≤ i → i ≤ d+n → Q*g i ≤ C*h i) :
    Q*segment g d n ≤ C*segment h d n := by
  induction n generalizing d with
  | zero => exact le d (by omega) (by omega)
  | succ n ih =>
    rw [segment, segment, Nat.mul_add Q, Nat.mul_add C]
    exact Nat.add_le_add (le d (by omega) (by omega))
      (ih (d+1) (fun i hi hi' => le i (by omega) (by omega)))

/-- All the integer tests reduce to one cleared-denominator inequality. -/
theorem budget_iff_test {r n : Nat} {a : Nat → Nat} {Q : Nat} {P : Nat → Nat}
    (pos : 0 < Q) (eq : ∀ i, 2 ≤ i → i ≤ 2+n → i*P i = Q) :
    Budget r n a ↔ 2*segment (fun i => P i*a i) 2 n + (2+n+1)*Q ≤ 2*r*Q := by
  constructor
  · intro h
    exact h P Q (fun i lo hi => Nat.le_of_eq (eq i lo hi))
  · intro h p C cap
    have cmp : Q*segment (fun i => p i*a i) 2 n ≤ C*segment (fun i => P i*a i) 2 n := by
      refine scaled_segment (g := fun i => p i*a i) (h := fun i => P i*a i) 2 n Q C ?_
      intro i lo hi
      calc
        Q*(p i*a i) = i*p i*(P i*a i) := by rw [← eq i lo hi]; ac_rfl
        _ ≤ C*(P i*a i) := Nat.mul_le_mul_right _ (cap i lo hi)
    refine Nat.le_of_mul_le_mul_left ?_ pos
    calc
      Q*(2*segment (fun i => p i*a i) 2 n + (2+n+1)*C)
          = 2*(Q*segment (fun i => p i*a i) 2 n) + C*((2+n+1)*Q) := by
            rw [Nat.mul_add Q]
            ac_rfl
      _ ≤ 2*(C*segment (fun i => P i*a i) 2 n) + C*((2+n+1)*Q) :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 cmp) (Nat.le_refl _)
      _ = C*(2*segment (fun i => P i*a i) 2 n + (2+n+1)*Q) := by
            rw [Nat.mul_add C]
            ac_rfl
      _ ≤ C*(2*r*Q) := Nat.mul_le_mul_left C h
      _ = Q*(2*r*C) := by ac_rfl

private theorem slide {d n z C b c : Nat}
    (tail : 2*(d+1)*z + (d+1)*n*C ≤ 2*C*b)
    (gap : 2*d*b + d*(d+1) ≤ 2*(d+1)*c) :
    2*d*z + d*(n+1)*C ≤ 2*C*c := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < d+1 by omega)
  calc
    (d+1)*(2*d*z + d*(n+1)*C)
        = d*(2*(d+1)*z + (d+1)*n*C) + C*(d*(d+1)) := by
            have expand : d*(n+1)*C = d*n*C+d*C := by
              rw [Nat.mul_add d n 1, Nat.mul_one, Nat.add_mul]
            have zterm : (d+1)*(2*d*z) = d*(2*(d+1)*z) := by ac_rfl
            have nterm : (d+1)*(d*n*C) = d*((d+1)*n*C) := by ac_rfl
            have unit : (d+1)*(d*C) = C*(d*(d+1)) := by ac_rfl
            rw [expand, Nat.mul_add (d+1) (2*d*z), Nat.mul_add (d+1) (d*n*C),
              ← Nat.add_assoc, zterm, nterm, unit, Nat.mul_add d (2*(d+1)*z)]
    _ ≤ d*(2*C*b) + C*(d*(d+1)) :=
      Nat.add_le_add (Nat.mul_le_mul_left d tail) (Nat.le_refl _)
    _ = C*(2*d*b + d*(d+1)) := by
      rw [Nat.mul_add C (2*d*b), show d*(2*C*b) = C*(2*d*b) by ac_rfl]
    _ ≤ C*(2*(d+1)*c) := Nat.mul_le_mul_left C gap
    _ = (d+1)*(2*C*c) := by ac_rfl

theorem Layers.charge {r n : Nat} {a : Nat → Nat} (s : Layers r n a)
    (p : Nat → Nat) (C : Nat) (bound : ∀ i, 2 ≤ i → i ≤ 2+n → i*p i ≤ C)
    (d l : Nat) (lo : 2 ≤ d) (top : d+l = 2+n) :
    2*d*segment (fun i => p i*a i) d l + d*l*C ≤ 2*C*(s.tr d).rho d := by
  induction l generalizing d with
  | zero =>
    have split := s.split d lo (by omega)
    simp only [segment, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    calc
      2*d*(p d*a d) = 2*(d*p d)*a d := by ac_rfl
      _ ≤ 2*C*a d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (bound d lo (by omega)))
      _ ≤ 2*C*(s.tr d).rho d := Nat.mul_le_mul_left _ (by omega)
  | succ l ih =>
    have tail := ih (d+1) (by omega) (by omega)
    have gap := (s.tr (d+1)).gap (s.increase d lo (by omega))
    have move := slide tail gap
    rw [segment, s.split d lo (by omega)]
    calc
      2*d*(p d*a d + segment (fun i => p i*a i) (d+1) l) + d*(l+1)*C =
          2*(d*p d)*a d + (2*d*segment (fun i => p i*a i) (d+1) l + d*(l+1)*C) := by
            rw [Nat.mul_add (2*d)]
            ac_rfl
      _ ≤ 2*C*a d + 2*C*(s.tr (d+1)).rho d :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (bound d lo (by omega)))) move
      _ = 2*C*(a d + (s.tr (d+1)).rho d) := (Nat.mul_add _ _ _).symm

theorem Layers.budget {r n : Nat} {a : Nat → Nat} (s : Layers r n a) : Budget r n a := by
  intro p C bound
  have h := s.charge p C bound 2 n (by omega) rfl
  have top := Nat.mul_le_mul_right C s.initial
  rw [Nat.add_mul] at top
  rw [Nat.mul_assoc 2 2, Nat.mul_assoc 2 n, Nat.mul_assoc 2 C, Nat.mul_comm C] at h
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-! ## The exact integer optimization problem -/

/-- The value d*r minus d*(d+1)/2 with natural number subtraction. -/
def volume (r d : Nat) := d*r - d*(d+1)/2

private theorem even_product (d : Nat) : 2*(d*(d+1)/2) = d*(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change 2*((d+1)*(d+1+1)/2) = (d+1)*(d+1+1)
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

theorem volume_identity {r d : Nat} (lo : 2 ≤ d) (hi : d ≤ r) :
    2*volume r d + d*(d+1) = d*(2*r) := by
  have ev := even_product d
  have bd := Nat.mul_le_mul_left d (show d+1 ≤ 2*r by omega)
  rw [Nat.mul_left_comm d 2 r] at bd ⊢
  unfold volume
  omega

theorem weighted_identity {r d : Nat} (lo : 2 ≤ d) (hi : d ≤ r) (u : Nat) :
    2*(u*volume r d) + (d+1)*(d*u) = 2*r*(d*u) := by
  calc
    _ = u*(2*volume r d + d*(d+1)) := by rw [Nat.mul_add u]; ac_rfl
    _ = u*(d*(2*r)) := by rw [volume_identity lo hi]
    _ = _ := by ac_rfl

/-- Maximum over 2 through D, with value zero for the empty interval. -/
def peak (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | D+1 => if 2 ≤ D+1 then max (peak g D) (g (D+1)) else 0

theorem le_peak (g : Nat → Nat) {d D : Nat} (lo : 2 ≤ d) (hi : d ≤ D) :
    g d ≤ peak g D := by
  induction D with
  | zero => omega
  | succ D ih =>
    rw [peak, ite_eq_left (by omega)]
    by_cases e : d = D+1
    · subst d
      omega
    · have := ih (by omega)
      omega

theorem peak_attained (g : Nat → Nat) {D : Nat} (h : 2 ≤ D) :
    ∃ d, 2 ≤ d ∧ d ≤ D ∧ peak g D = g d := by
  induction D with
  | zero => omega
  | succ D ih =>
    rw [peak, ite_eq_left h]
    by_cases old : 2 ≤ D
    · obtain ⟨d, lo, hi, e⟩ := ih old
      by_cases better : g (D+1) ≤ peak g D
      · exact ⟨d, lo, by omega, by omega⟩
      · exact ⟨D+1, h, Nat.le_refl _, by omega⟩
    · have e : D = 1 := by omega
      subst D
      exact ⟨2, by omega, by omega, by change max 0 (g 2) = g 2; omega⟩

/-- The maximum of w d times volume r d over 2 <= d <= min K r, or zero for an empty range. -/
def optimum (r K : Nat) (w : Nat → Nat) :=
  peak (fun d => w d * volume r d) (min K r)

theorem optimum_empty {r K : Nat} (w : Nat → Nat) (small : min K r < 2) :
    optimum r K w = 0 := by
  unfold optimum
  have e : min K r = 0 ∨ min K r = 1 := by omega
  rcases e with h | h <;> rw [h] <;> rfl

/-- z is a permitted number of copies under the integer budget. There is
also the empty support, including for orders zero and one. -/
def Feasible (r K : Nat) (w : Nat → Nat) (z : Nat) : Prop :=
  z = 0 ∨ ∃ (n : Nat) (a : Nat → Nat), 2+n ≤ min K r ∧ Budget r n a ∧
    z ≤ segment (fun i => w i*a i) 2 n

theorem Budget.upper {r K n : Nat} {a : Nat → Nat} (budget : Budget r n a)
    (range : 2+n ≤ min K r) (w : Nat → Nat) :
    segment (fun i => w i*a i) 2 n ≤ optimum r K w := by
  let f := fun i => i*w i
  obtain ⟨h, lo, hi, e⟩ := peak_attained f (D := 2+n) (by omega)
  have cap (i : Nat) (low : 2 ≤ i) (high : i ≤ 2+n) : i*w i ≤ h*w h := by
    have := le_peak f low high
    exact Nat.le_trans this (Nat.le_of_eq e)
  have b := budget w (h*w h) cap
  have mono := Nat.mul_le_mul_right (h*w h) (show h+1 ≤ 2+n+1 by omega)
  have id := weighted_identity lo (show h ≤ r by omega) (w h)
  have le : segment (fun i => w i*a i) 2 n ≤ w h*volume r h := by omega
  exact Nat.le_trans le (le_peak (fun i => w i*volume r i) lo (Nat.le_trans hi range))

/-- A single occupied layer. -/
def pureLayer (r D i : Nat) := if i = D then volume r D else 0

theorem pure_segment (r d n : Nat) (p : Nat → Nat) :
    segment (fun i => p i*pureLayer r (d+n) i) d n = p (d+n)*volume r (d+n) := by
  induction n generalizing d with
  | zero => simp [segment, pureLayer]
  | succ n ih =>
    rw [segment]
    have zero : pureLayer r (d+(n+1)) d = 0 := by
      unfold pureLayer
      rw [ite_eq_right (by omega)]
    rw [zero, Nat.mul_zero, Nat.zero_add, show d+(n+1) = d+1+n by omega]
    exact ih (d+1)

theorem pure_budget {r n : Nat} (hi : 2+n ≤ r) :
    Budget r n (pureLayer r (2+n)) := by
  intro p C cap
  rw [pure_segment]
  have le := cap (2+n) (by omega) (Nat.le_refl _)
  have gap := Nat.mul_le_mul_right (C-(2+n)*p (2+n)) (show 2+n+1 ≤ 2*r by omega)
  have id := weighted_identity (d := 2+n) (by omega) hi (p (2+n))
  rw [Nat.mul_sub, Nat.mul_sub] at gap
  have keep := Nat.mul_le_mul_left (2+n+1) le
  have endLe := Nat.mul_le_mul_left (2*r) le
  omega

/-- The normalized integer budget has exactly the conjectured maximum.
The converse uses only a pure layer, with no graph realizability premise. -/
theorem feasible_iff {r K z : Nat} {w : Nat → Nat} :
    Feasible r K w z ↔ z ≤ optimum r K w := by
  constructor
  · rintro (rfl | ⟨n, a, range, bud, le⟩)
    · exact Nat.zero_le _
    · exact Nat.le_trans le (bud.upper range w)
  · intro le
    by_cases small : min K r < 2
    · rw [optimum_empty w small] at le
      exact Or.inl (by omega)
    obtain ⟨h, lo, hi, e⟩ :=
      peak_attained (fun i => w i*volume r i) (D := min K r) (by omega)
    unfold optimum at le
    rw [e] at le
    let n := h-2
    have eq : 2+n = h := by unfold n; omega
    refine Or.inr ⟨n, pureLayer r (2+n), by omega, pure_budget (by omega), ?_⟩
    rw [pure_segment, eq]
    exact le

/-- Entry point for a nonempty support. m d is the total multiplicity on
layer d, rather than the multiplicity of a single pair. -/
theorem Layers.multigraph {r K n : Nat} {a : Nat → Nat} (s : Layers r n a)
    (range : 2+n ≤ min K r) (w m : Nat → Nat)
    (cap : ∀ d, 2 ≤ d → d ≤ 2+n → m d ≤ w d*a d) :
    segment m 2 n ≤ optimum r K w :=
  Nat.le_trans (segment_mono (g := m) (h := fun i => w i*a i) 2 n cap)
    (s.budget.upper range w)

/-- The minimum of the copy cap and f + 3 - d, with subtraction truncated at zero. -/
def totalWeight (f μ d : Nat) := min μ (f+3-d)

theorem uncapped {d : Nat} (f : Nat) (lo : 2 ≤ d) :
    totalWeight f (f+1) d = f+3-d := by
  unfold totalWeight
  omega

theorem volume_mono {r d D : Nat} (lo : 2 ≤ d) (le : d ≤ D) (hi : D ≤ r) :
    volume r d ≤ volume r D := by
  induction D with
  | zero => omega
  | succ D ih =>
    by_cases e : d = D+1
    · subst d
      exact Nat.le_refl _
    have old := ih (by omega) (by omega)
    have a := volume_identity (d := D) (r := r) (by omega) (by omega)
    have b := volume_identity (d := D+1) (r := r) (by omega) hi
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at a b
    omega

/-- The numerical simple graph specialization, including r = 0 and r = 1. -/
theorem simple_value (r f : Nat) :
    optimum r (f+2) (totalWeight f 1) = volume r (min (f+2) r) := by
  by_cases small : min (f+2) r < 2
  · rw [optimum_empty _ small, show min (f+2) r = r by omega]
    have sr : r = 0 ∨ r = 1 := by omega
    rcases sr with e | e <;> subst r <;> rfl
  have wt (i : Nat) (hi : i ≤ min (f+2) r) : totalWeight f 1 i = 1 := by
    unfold totalWeight
    omega
  let g := fun i => totalWeight f 1 i * volume r i
  have eq (i : Nat) (hi : i ≤ min (f+2) r) : g i = volume r i := by
    unfold g
    rw [wt i hi, Nat.one_mul]
  have big : 2 ≤ min (f+2) r := by omega
  change peak g (min (f+2) r) = _
  apply Nat.le_antisymm
  · obtain ⟨i, lo, hi, top⟩ := peak_attained g big
    rw [top, eq i hi]
    exact volume_mono lo hi (by omega)
  · rw [← eq _ (Nat.le_refl _)]
    exact le_peak g big (Nat.le_refl _)

theorem Layers.totalFaults {r n : Nat} {a : Nat → Nat} (s : Layers r n a)
    (f μ : Nat) (range : 2+n ≤ min (f+2) r) (m : Nat → Nat)
    (cap : ∀ d, 2 ≤ d → d ≤ 2+n → m d ≤ min μ (f+3-d)*a d) :
    segment m 2 n ≤ optimum r (f+2) (totalWeight f μ) :=
  s.multigraph range (totalWeight f μ) m cap

end ParityLayerBound
end
