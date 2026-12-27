/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PhotonCoherenceCompanion.Basic

/-!
# Finite spectral bounds: mass, purity, and the floor

A finite weight packet with nonnegative weights and total
mass one is the exact-rational shadow of a normalized
spectrum.  This module proves what that normalization alone
forces: purity at most one, equality only for a packet
concentrated on modes of weight exactly one (hence, at mass
one, a single occupied mode), a purity floor from the mode
count, and a cap bound from the largest allowed weight.

The coherence floor is the same mathematics read on
amplitudes: a fixed linear coherence sum over `n` modes
forces the squared coherence sum to be at least the square
of the linear sum divided by `n`, stated without division
as `S * S <= n * Q`.  Equality holds for a flat packet, and
conversely equality forces every mode to carry the same
amplitude.  No Wigner negativity, density operator, or
physical photon claim is made here; this is the finite
analogue that can be checked exactly, offered as a companion
to Fierthraix's proposal in LeanPool issue #1550.
-/

namespace LeanPool.PhotonCoherenceCompanion

public section

/-! ## Weights under a cap -/

/-- Pointwise cap bound: squared weights are controlled by
the cap times the weight itself. -/
theorem sq_le_cap_mul {w cap : Rat}
    (hw : 0 <= w) (hcap : w <= cap) :
    w * w <= cap * w := by
  have h : w * w <= cap * w :=
    Rat.mul_le_mul_of_nonneg_right hcap hw
  exact h

theorem purity_le_cap_mul_mass {w : Nat -> Rat} {n : Nat}
    {cap : Rat}
    (hw : ∀ i, i < n -> 0 <= w i)
    (hcap : ∀ i, i < n -> w i <= cap) :
    purity w n <= cap * mass w n := by
  have h1 : purity w n
      <= sumTo (fun i => cap * w i) n :=
    sumTo_le_of_pointwise
      (fun i hi => sq_le_cap_mul (hw i hi) (hcap i hi))
  rw [sumTo_const_mul] at h1
  exact h1

/-- Main result: a spectral cap bounds purity by cap times
mass, and at mass one by the cap itself.  A reported purity
above the cap therefore falsifies the cap, the mass, or the
nonnegativity -- it cannot be reconciled by adding modes,
since every added term obeys the same pointwise bound. -/
theorem spectral_cap_purity_le {w : Nat -> Rat} {n : Nat}
    {cap : Rat}
    (hw : ∀ i, i < n -> 0 <= w i)
    (hcap : ∀ i, i < n -> w i <= cap) :
    purity w n <= cap * mass w n
      ∧ (mass w n = 1 -> purity w n <= cap) := by
  constructor
  · exact purity_le_cap_mul_mass hw hcap
  · intro hmass
    have h := purity_le_cap_mul_mass hw hcap
    rw [hmass] at h
    grind

theorem mass_le_mode_count_mul_cap {w : Nat -> Rat}
    {n : Nat} {cap : Rat}
    (hcap : ∀ i, i < n -> w i <= cap) :
    mass w n <= (n : Rat) * cap := by
  have h1 : mass w n <= sumTo (fun _ => cap) n :=
    sumTo_le_of_pointwise hcap
  rw [sumTo_const] at h1
  exact h1

/-- At mass one, a small cap forces many modes: the mode
count times the cap must reach one.  This is the finite
counting obstruction behind any rank claim. -/
theorem mode_count_mul_cap_ge_one {w : Nat -> Rat}
    {n : Nat} {cap : Rat}
    (hcap : ∀ i, i < n -> w i <= cap)
    (hmass : mass w n = 1) :
    1 <= (n : Rat) * cap := by
  have h := mass_le_mode_count_mul_cap hcap
  rw [hmass] at h
  exact h

theorem weight_le_one_of_mass_one {w : Nat -> Rat}
    {n i : Nat} (hi : i < n)
    (hw : ∀ j, j < n -> 0 <= w j)
    (hmass : mass w n = 1) :
    w i <= 1 := by
  have h := term_le_mass hi hw
  rw [hmass] at h
  exact h

theorem purity_le_mass_of_le_one {w : Nat -> Rat} {n : Nat}
    (hw : ∀ i, i < n -> 0 <= w i)
    (hle : ∀ i, i < n -> w i <= 1) :
    purity w n <= mass w n := by
  have h := purity_le_cap_mul_mass hw hle
  grind

/-- Main result, the finite mass-one analogue: nonnegative
weights of total mass one have purity at most one.  This is
an analogue statement about finite rational packets only;
it is not Fierthraix's budget theorem and makes no claim
about a Wigner function. -/
theorem mass_one_purity_le_one {w : Nat -> Rat} {n : Nat}
    (hw : ∀ i, i < n -> 0 <= w i)
    (hmass : mass w n = 1) :
    purity w n <= 1 := by
  have hle : ∀ i, i < n -> w i <= 1 :=
    fun i hi => weight_le_one_of_mass_one hi hw hmass
  have h := purity_le_mass_of_le_one hw hle
  rw [hmass] at h
  exact h

/-! ## The equality case at mass one

The slack `mass - purity` is a sum of terms `w i * (1 - w i)`,
each nonnegative at mass one.  Equality therefore forces
every term to vanish, so every weight is `0` or `1`. -/

theorem slack_sum_eq_mass_sub_purity (w : Nat -> Rat)
    (n : Nat) :
    sumTo (fun i => w i * (1 - w i)) n
      = mass w n - purity w n := by
  induction n with
  | zero => simp only [sumTo, mass, purity]; grind
  | succ n ih =>
    rw [sumTo_succ, ih, mass_succ, purity_succ]
    grind

theorem slack_term_nonneg {w : Nat -> Rat} {n i : Nat}
    (hi : i < n)
    (hw : ∀ j, j < n -> 0 <= w j)
    (hmass : mass w n = 1) :
    0 <= w i * (1 - w i) := by
  have h1 := hw i hi
  have h2 := weight_le_one_of_mass_one hi hw hmass
  exact Rat.mul_nonneg h1 (by grind)


theorem purity_lt_one_of_interior_weight {w : Nat -> Rat}
    {n i : Nat} (hi : i < n)
    (hw : ∀ j, j < n -> 0 <= w j)
    (hmass : mass w n = 1)
    (hpos : 0 < w i) (hlt : w i < 1) :
    purity w n < 1 := by
  have htermpos : 0 < w i * (1 - w i) :=
    Rat.mul_pos hpos (by grind)
  have hsumpos :
      0 < sumTo (fun j => w j * (1 - w j)) n :=
    sumTo_pos_of_term_pos hi htermpos
      (fun j hj => slack_term_nonneg hj hw hmass)
  rw [slack_sum_eq_mass_sub_purity, hmass] at hsumpos
  grind

theorem weight_zero_or_one_of_slack_eq_zero {x : Rat}
    (hx : 0 <= x) (hx1 : x <= 1)
    (h : x * (1 - x) = 0) :
    x = 0 ∨ x = 1 := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · right
    by_cases hx1' : x = 1
    · exact hx1'
    · exfalso
      have hpos : 0 < x * (1 - x) :=
        Rat.mul_pos (by grind) (by grind)
      grind

/-- Main result: at mass one, purity equals one exactly
when every weight is `0` or `1`.  Combined with mass one,
that is a single occupied mode: maximal purity is
concentration, and any genuinely spread packet falls
strictly below the ceiling. -/
theorem mass_one_purity_eq_one_iff {w : Nat -> Rat}
    {n : Nat}
    (hw : ∀ i, i < n -> 0 <= w i)
    (hmass : mass w n = 1) :
    purity w n = 1
      ↔ ∀ i, i < n -> w i = 0 ∨ w i = 1 := by
  constructor
  · intro hpur i hi
    have hsum : sumTo (fun j => w j * (1 - w j)) n = 0 := by
      rw [slack_sum_eq_mass_sub_purity, hmass, hpur]
      grind
    have hterm : w i * (1 - w i) = 0 :=
      term_eq_zero_of_sumTo_eq_zero hi
        (fun j hj => slack_term_nonneg hj hw hmass) hsum
    exact weight_zero_or_one_of_slack_eq_zero (hw i hi)
      (weight_le_one_of_mass_one hi hw hmass) hterm
  · intro h01
    have h : purity w n = mass w n := by
      apply sumTo_ext
      intro i hi
      rcases h01 i hi with h0 | h1
      · rw [h0]; grind
      · rw [h1]; grind
    rw [h, hmass]

theorem single_mode_packet_purity_eq_one {w : Nat -> Rat}
    {n i : Nat} (hi : i < n)
    (hw : ∀ j, j < n -> 0 <= w j)
    (hmass : mass w n = 1)
    (hone : w i = 1) :
    purity w n = 1 := by
  have hle := mass_one_purity_le_one hw hmass
  have hge : w i * w i <= purity w n :=
    term_le_sumTo hi (fun j _ => sq_nonneg (w j))
  rw [hone] at hge
  grind

theorem purity_pos_of_mass_one {w : Nat -> Rat} {n : Nat}
    (_hw : ∀ i, i < n -> 0 <= w i)
    (hmass : mass w n = 1) :
    0 < purity w n := by
  by_cases hpur : purity w n = 0
  · exfalso
    have hall : ∀ i, i < n -> w i = 0 := by
      intro i hi
      have h1 : w i * w i = 0 :=
        term_eq_zero_of_sumTo_eq_zero hi
          (fun j _ => sq_nonneg (w j)) hpur
      exact sq_eq_zero_iff.mp h1
    have hmass0 : mass w n = 0 :=
      sumTo_eq_zero_of_pointwise hall
    grind
  · have h := purity_nonneg w n
    grind

/-! ## The coherence floor

Scaled deviation: `sum (n * c i - S)^2 = n * (n * Q - S^2)`
where `S` is the linear sum and `Q` the squared sum.  The
left side is a sum of squares, so the right side is
nonnegative, and cancelling the positive mode count gives
the floor.  Working with the scaled form avoids division
entirely, so the statement is exact over `Rat`. -/

theorem scaled_deviation_expansion (c : Nat -> Rat)
    (a s : Rat) (n : Nat) :
    sumTo (fun i => (a * c i - s) * (a * c i - s)) n
      = (a * a) * coherenceSq c n
        - 2 * a * s * coherenceSum c n
        + (n : Rat) * (s * s) := by
  induction n with
  | zero => simp only [sumTo, coherenceSq, coherenceSum]; grind
  | succ n ih =>
    rw [sumTo_succ, ih, coherenceSq_succ, coherenceSum_succ]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
    rw [hcast]
    grind

theorem deviation_sum_nonneg (c : Nat -> Rat) (m : Rat)
    (n : Nat) :
    0 <= sumTo (fun i => (c i - m) * (c i - m)) n :=
  sumTo_nonneg (fun i _ => sq_nonneg (c i - m))

theorem deviation_expansion (c : Nat -> Rat) (m : Rat)
    (n : Nat) :
    sumTo (fun i => (c i - m) * (c i - m)) n
      = coherenceSq c n - 2 * m * coherenceSum c n
        + (n : Rat) * (m * m) := by
  have h := scaled_deviation_expansion c 1 m n
  have hext : sumTo (fun i => (c i - m) * (c i - m)) n
      = sumTo (fun i => (1 * c i - m) * (1 * c i - m)) n :=
    sumTo_ext (fun i _ => by grind)
  rw [hext, h]
  grind

/-- Main result, the finite coherence floor: the square of
the linear coherence sum is at most the mode count times
the squared coherence sum.  A packet cannot have a large
linear coherence total spread over few modes without paying
for it in squared coherence; that payment is the floor a
budget must respect. -/
theorem coherence_floor_of_linear_sum (c : Nat -> Rat)
    (n : Nat) :
    coherenceSum c n * coherenceSum c n
      <= (n : Rat) * coherenceSq c n := by
  by_cases hn : n = 0
  · subst hn
    simp [coherenceSum, coherenceSq, sumTo]
  · have hnpos : (0 : Rat) < (n : Rat) := by
      have h : 0 < n := by omega
      exact_mod_cast h
    have hdev := sumTo_nonneg
      (f := fun i =>
        ((n : Rat) * c i - coherenceSum c n)
          * ((n : Rat) * c i - coherenceSum c n))
      (n := n) (fun i _ => sq_nonneg _)
    rw [scaled_deviation_expansion] at hdev
    have hscaled :
        0 <= (n : Rat)
          * ((n : Rat) * coherenceSq c n
            - coherenceSum c n * coherenceSum c n) := by
      grind
    have h := le_of_mul_le_mul_pos hnpos
      (a := 0)
      (b := (n : Rat) * coherenceSq c n
        - coherenceSum c n * coherenceSum c n)
      (c := (n : Rat)) (by grind)
    grind

/-- Main result: at mass one the purity floor is the
reciprocal mode count, stated as `1 <= n * purity`.  A
spread packet cannot make purity arbitrarily small at fixed
mode count; flattening is bounded below. -/
theorem purity_floor_mass_one {w : Nat -> Rat} {n : Nat}
    (hmass : mass w n = 1) :
    1 <= (n : Rat) * purity w n := by
  have h := coherence_floor_of_linear_sum w n
  have hsum : coherenceSum w n = 1 := hmass
  rw [hsum] at h
  have hpur : coherenceSq w n = purity w n := rfl
  rw [hpur] at h
  grind

theorem purity_sandwich_mass_one {w : Nat -> Rat} {n : Nat}
    (hw : ∀ i, i < n -> 0 <= w i)
    (hmass : mass w n = 1) :
    1 <= (n : Rat) * purity w n ∧ purity w n <= 1 :=
  ⟨purity_floor_mass_one hmass,
    mass_one_purity_le_one hw hmass⟩

theorem mode_count_pos_of_mass_one {w : Nat -> Rat}
    {n : Nat} (hmass : mass w n = 1) :
    0 < n := by
  by_cases hn : n = 0
  · subst hn
    simp [mass, sumTo] at hmass
  · omega

/-- Flat packet: every amplitude equal.  The floor is met
with equality, so the constant in the floor cannot be
improved at any mode count. -/
theorem flat_packet_floor_equality (a : Rat) (n : Nat) :
    coherenceSum (fun _ => a) n
        * coherenceSum (fun _ => a) n
      = (n : Rat) * coherenceSq (fun _ => a) n := by
  rw [coherenceSum_const, coherenceSq_const]
  grind

theorem flat_packet_purity (a : Rat) (n : Nat) :
    purity (fun _ => a) n = (n : Rat) * (a * a) :=
  purity_const a n

/-- Equality in the floor forces a flat packet: every mode
carries the same amplitude.  So the extremal packet is
identified by the equality case, even though the scalar
summaries alone do not identify a packet in general. -/
theorem floor_equality_forces_flat {c : Nat -> Rat}
    {n : Nat} (hn : 0 < n)
    (heq : coherenceSum c n * coherenceSum c n
      = (n : Rat) * coherenceSq c n)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    c i = c j := by
  have hnpos : (0 : Rat) < (n : Rat) := by exact_mod_cast hn
  have hsum0 :
      sumTo (fun k =>
        ((n : Rat) * c k - coherenceSum c n)
          * ((n : Rat) * c k - coherenceSum c n)) n = 0 := by
    rw [scaled_deviation_expansion]
    grind
  have hterm : ∀ k, k < n ->
      (n : Rat) * c k - coherenceSum c n = 0 := by
    intro k hk
    have h1 := term_eq_zero_of_sumTo_eq_zero hk
      (fun t _ => sq_nonneg _) hsum0
    exact sq_eq_zero_iff.mp h1
  have hi' := hterm i hi
  have hj' := hterm j hj
  have hmul : (n : Rat) * c i = (n : Rat) * c j := by grind
  by_cases hne : c i = c j
  · exact hne
  · exfalso
    by_cases hlt : c i < c j
    · have h := Rat.mul_lt_mul_of_pos_right hlt hnpos
      grind
    · have h : c j * (n : Rat) < c i * (n : Rat) :=
        Rat.mul_lt_mul_of_pos_right (show c j < c i by grind) hnpos
      grind

/-- Main result: the floor is sharp and its equality case
is exactly the flat packet, in both directions. -/
theorem equal_packet_equality_floor (a : Rat) (n : Nat) :
    coherenceSum (fun _ => a) n
        * coherenceSum (fun _ => a) n
      = (n : Rat) * coherenceSq (fun _ => a) n
    ∧ coherenceSq (fun _ => a) n = (n : Rat) * (a * a)
    ∧ coherenceSum (fun _ => a) n = (n : Rat) * a :=
  ⟨flat_packet_floor_equality a n,
    coherenceSq_const a n, coherenceSum_const a n⟩

/-! ## Rank-style caps and per-mode obstructions -/

/-- If every weight is at most `1 / r` in the scaled form
`r * w i <= 1`, then at mass one `r * purity <= 1`: purity
is capped by the reciprocal of the effective rank cap. -/
theorem rank_cap_purity_bound {w : Nat -> Rat} {n : Nat}
    {r : Rat} (_hr : 0 <= r)
    (hw : ∀ i, i < n -> 0 <= w i)
    (hcap : ∀ i, i < n -> r * w i <= 1)
    (hmass : mass w n = 1) :
    r * purity w n <= 1 := by
  have h1 : r * purity w n
      = sumTo (fun i => r * (w i * w i)) n := by
    unfold purity
    rw [sumTo_const_mul]
  have h2 : sumTo (fun i => r * (w i * w i)) n
      <= sumTo w n := by
    apply sumTo_le_of_pointwise
    intro i hi
    have hwi := hw i hi
    have hci := hcap i hi
    have h : w i * (r * w i) <= w i * 1 :=
      Rat.mul_le_mul_of_nonneg_left hci hwi
    grind
  rw [h1]
  have hmass' : sumTo w n = 1 := hmass
  grind

theorem weight_sq_le_purity {w : Nat -> Rat} {n i : Nat}
    (hi : i < n) :
    w i * w i <= purity w n :=
  term_le_sumTo hi (fun j _ => sq_nonneg (w j))

theorem purity_le_of_each_weight_sq_le {w : Nat -> Rat}
    {n : Nat} {capSq : Rat}
    (h : ∀ i, i < n -> w i * w i <= capSq) :
    purity w n <= (n : Rat) * capSq := by
  have h1 : purity w n <= sumTo (fun _ => capSq) n :=
    sumTo_le_of_pointwise h
  rw [sumTo_const] at h1
  exact h1

theorem coherenceSq_le_of_each_term_le {c : Nat -> Rat}
    {n : Nat} {capSq : Rat}
    (h : ∀ i, i < n -> c i * c i <= capSq) :
    coherenceSq c n <= (n : Rat) * capSq :=
  purity_le_of_each_weight_sq_le h

/-- A large linear sum with a small squared budget is
impossible once the mode count is fixed: this is the floor
read as a falsification test. -/
theorem linear_sum_sq_le_of_budget {c : Nat -> Rat}
    {n : Nat} {budget : Rat}
    (hbudget : coherenceSq c n <= budget) :
    coherenceSum c n * coherenceSum c n
      <= (n : Rat) * budget := by
  have hfloor := coherence_floor_of_linear_sum c n
  have hn : (0 : Rat) <= (n : Rat) := by
    have h : 0 <= n := Nat.zero_le n
    exact_mod_cast h
  have hmul : (n : Rat) * coherenceSq c n
      <= (n : Rat) * budget :=
    Rat.mul_le_mul_of_nonneg_left hbudget hn
  grind

theorem budget_ge_of_linear_sum {c : Nat -> Rat}
    {n : Nat} {budget : Rat}
    (hbudget : coherenceSq c n <= budget)
    (_hn : 0 < n) :
    coherenceSum c n * coherenceSum c n
      <= (n : Rat) * budget :=
  linear_sum_sq_le_of_budget hbudget

end

end LeanPool.PhotonCoherenceCompanion
