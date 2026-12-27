/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GalaxyRotationMirage.Regimes

/-! # Lensing discrimination, obstruction, kill criteria

Candidate model only. Claims only what Lean proves.
No added numbers: coupling, radii, and states are
declared inputs.

The mirage is testable exactly where dynamics and
lensing disagree. At declared lensing coupling `k`
below one with positive sector excess, lensing
apparent mass is strictly below dynamical apparent
mass by an exact amount. At `k = 1` the two channels
agree identically and no readout here distinguishes
sector excess from real mass: that obstruction is
proved, not hidden. Dynamics alone also cannot fix
the decomposition: the same flat level is attained
from different baryonic parameters with different
excesses and the same apparent mass. Kill criteria
are exact statements about the evolved gap, its
sign, the apparent-mass ratio, and the channel
ordering; mismatch kills, no refit.
-/

namespace LeanPool.GalaxyRotationMirage

public section

theorem lens_le_dyn {r b x k : Rat}
    (hr : 0 < r) (hx : 0 ≤ x)
    (hk1 : k ≤ 1) :
    lensApparent r b x k ≤ dynApparent r b x := by
  have h := dyn_sub_lens r b x k
  have hnn : 0 ≤ r * (1 - k) * x := by
    apply Rat.mul_nonneg _ hx
    exact Rat.mul_nonneg (by grind) (by grind)
  grind

theorem lens_lt_dyn {r b x k : Rat}
    (hr : 0 < r) (hx : 0 < x) (hk : k < 1) :
    lensApparent r b x k < dynApparent r b x := by
  have h := dyn_sub_lens r b x k
  have hpos : 0 < r * (1 - k) * x :=
    Rat.mul_pos (Rat.mul_pos hr (by grind)) hx
  grind

theorem lens_eq_dyn_iff {r b x k : Rat}
    (hr : r ≠ 0) (hx : x ≠ 0) :
    lensApparent r b x k = dynApparent r b x
      ↔ k = 1 := by
  have h := dyn_sub_lens r b x k
  constructor
  · intro heq
    have hz : r * (1 - k) * x = 0 := by grind
    cases Rat.mul_eq_zero.mp hz with
    | inl h1 =>
      cases Rat.mul_eq_zero.mp h1 with
      | inl h2 => exact absurd h2 hr
      | inr h2 => grind
    | inr h1 => exact absurd h1 hx
  · intro hk
    rw [hk]
    exact lensApparent_one r b x

theorem lens_ratio {r b x k : Rat}
    (hr : r ≠ 0) (hden : b + x ≠ 0) :
    lensApparent r b x k / dynApparent r b x
      = (b + k * x) / (b + x) := by
  unfold lensApparent dynApparent
  grind

theorem decomposition_nonunique
    {r V M1 M2 : Rat}
    (hr : r ≠ 0) (hM : M1 ≠ M2) :
    speedSq (baryonicSq M1 r)
        (excessFor V (baryonicSq M1 r)) = V
    ∧ speedSq (baryonicSq M2 r)
        (excessFor V (baryonicSq M2 r)) = V
    ∧ excessFor V (baryonicSq M1 r)
        ≠ excessFor V (baryonicSq M2 r) := by
  refine ⟨speedSq_excessFor V _, speedSq_excessFor V _,
    ?_⟩
  intro heq
  unfold excessFor baryonicSq at heq
  have : M1 / r = M2 / r := by grind
  have h1 : M1 = M2 := by
    have h := congrArg (fun t => t * r) this
    grind
  exact hM h1

theorem apparentMass_same_of_flat
    {r V M1 M2 : Rat} :
    apparentMass r V = apparentMass r V
    ∧ dynApparent r (baryonicSq M1 r)
        (excessFor V (baryonicSq M1 r))
      = dynApparent r (baryonicSq M2 r)
          (excessFor V (baryonicSq M2 r)) := by
  constructor
  · rfl
  · unfold dynApparent excessFor
    grind

theorem kill_gap_decay {p q b1 b2 x y : Rat}
    (hp : 0 < p) (hq : 0 < q) (hstab : p + q < 2)
    (hg : gap b1 b2 x y ≠ 0) :
    absR (gap b1 b2 (evolve p q b1 b2 x y 1).1
        (evolve p q b1 b2 x y 1).2)
      < absR (gap b1 b2 x y) :=
  gap_abs_decays_stable hp hq hstab hg

theorem kill_no_finite_arrival
    {p q b1 b2 x y : Rat}
    (hsum : p + q < 1) (hg : gap b1 b2 x y ≠ 0)
    (n : Nat) :
    gap b1 b2 (evolve p q b1 b2 x y n).1
        (evolve p q b1 b2 x y n).2 ≠ 0 := by
  intro hc
  have h := (finite_arrival_iff (p := p) (q := q)
    (b1 := b1) (b2 := b2) (x := x) (y := y) n).mp hc
  cases h with
  | inl h1 => exact hg h1
  | inr h1 =>
    unfold factor at h1
    grind [h1.1]

theorem lens_baryonic_of_zero_coupling
    {r M x : Rat} (hr : r ≠ 0) :
    lensApparent r (baryonicSq M r) x 0 = M := by
  have hrref : r ≠ 0 := hr
  rw [lensApparent_zero]
  unfold baryonicSq
  grind

theorem dyn_excess_over_baryonic
    {r M V : Rat} (hr : r ≠ 0) :
    dynApparent r (baryonicSq M r)
        (excessFor V (baryonicSq M r)) - M
      = apparentMass r V - M := by
  have hrref : r ≠ 0 := hr
  unfold dynApparent excessFor apparentMass
    baryonicSq
  grind


theorem lensing_discrimination
    {r b x k : Rat} (hr : 0 < r) (hb : 0 ≤ b) (hx : 0 < x) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    lensApparent r b x k ≤ dynApparent r b x
      ∧ dynApparent r b x - lensApparent r b x k
          = r * (1 - k) * x
      ∧ (lensApparent r b x k = dynApparent r b x
          ↔ k = 1)
      ∧ (k = 0 → lensApparent r b x k = r * b)
      ∧ (k < 1
          → lensApparent r b x k < dynApparent r b x) := by
  have hbref : (0 : Rat) ≤ b := hb
  have hk0ref : (0 : Rat) ≤ k := hk0
  refine ⟨lens_le_dyn hr (by grind) hk1,
    dyn_sub_lens r b x k,
    lens_eq_dyn_iff (by grind) (by grind),
    fun hk => by rw [hk]; exact lensApparent_zero r b x,
    fun hk => lens_lt_dyn hr hx hk⟩

theorem real_mass_obstruction
    {r V M1 M2 : Rat} (hr : 0 < r) (hM : M1 ≠ M2) :
    speedSq (baryonicSq M1 r)
          (excessFor V (baryonicSq M1 r)) = V
      ∧ speedSq (baryonicSq M2 r)
          (excessFor V (baryonicSq M2 r)) = V
      ∧ excessFor V (baryonicSq M1 r)
          ≠ excessFor V (baryonicSq M2 r)
      ∧ dynApparent r (baryonicSq M1 r)
            (excessFor V (baryonicSq M1 r))
          = dynApparent r (baryonicSq M2 r)
              (excessFor V (baryonicSq M2 r))
      ∧ (∀ b x : Rat,
          lensApparent r b x 1 = dynApparent r b x) := by
  have h := decomposition_nonunique (r := r)
    (V := V) (by grind) hM
  exact ⟨h.1, h.2.1, h.2.2,
    (apparentMass_same_of_flat).2,
    fun b x => lensApparent_one r b x⟩

theorem falsification_kill_criteria
    {p q b1 b2 x y r1 r2 V : Rat} (hp : 0 < p) (hq : 0 < q) (hsum : p + q < 1)
    (hg : gap b1 b2 x y ≠ 0) (h1 : 0 < r1) (h2 : r1 < r2) (hV : 0 < V) :
    absR (gap b1 b2 (evolve p q b1 b2 x y 1).1
          (evolve p q b1 b2 x y 1).2)
        < absR (gap b1 b2 x y)
      ∧ 0 ≤ gap b1 b2 (stepX p b1 b2 x y)
            (stepY q b1 b2 x y) * gap b1 b2 x y
      ∧ (∀ n : Nat,
          gap b1 b2 (evolve p q b1 b2 x y n).1
              (evolve p q b1 b2 x y n).2 ≠ 0)
      ∧ apparentMass r2 V / apparentMass r1 V
          = r2 / r1
      ∧ apparentMass r1 V < apparentMass r2 V := by
  refine ⟨gap_abs_decays_stable hp hq (by grind) hg,
    gap_no_flip_of_sum_le_one (by grind),
    fun n => kill_no_finite_arrival hsum hg n,
    apparentMass_ratio (by grind) (by grind),
    apparentMass_strict_mono_radius hV h2⟩

theorem capstone_galaxy_rotation_mirage
    {M r1 r2 p q x y k eps V : Rat} (hM : 0 < M) (h1 : 0 < r1) (h2 : r1 < r2)
    (hp : 0 < p) (hq : 0 < q) (hstab : p + q < 2) (heps : 0 < eps)
    (hV : 0 < V) (hk : k < 1) (hx : 0 < excessFor V (baryonicSq M r2)) :
    baryonicSq M r2 < baryonicSq M r1
      ∧ (∀ n : Nat,
          gap (baryonicSq M r1) (baryonicSq M r2)
              (evolve p q (baryonicSq M r1)
                (baryonicSq M r2) x y n).1
              (evolve p q (baryonicSq M r1)
                (baryonicSq M r2) x y n).2
            = powR (factor p q) n
              * gap (baryonicSq M r1)
                  (baryonicSq M r2) x y)
      ∧ (∃ n : Nat,
          absR (gap (baryonicSq M r1)
              (baryonicSq M r2)
              (evolve p q (baryonicSq M r1)
                (baryonicSq M r2) x y n).1
              (evolve p q (baryonicSq M r1)
                (baryonicSq M r2) x y n).2) < eps)
      ∧ apparentMass r2 V / apparentMass r1 V
          = r2 / r1
      ∧ lensApparent r2 (baryonicSq M r2)
            (excessFor V (baryonicSq M r2)) k
          < dynApparent r2 (baryonicSq M r2)
              (excessFor V (baryonicSq M r2)) := by
  refine ⟨baryonicSq_antitone hM h1 h2,
    fun n => gap_evolve p q _ _ x y n,
    ?_, apparentMass_ratio (by grind) (by grind),
    lens_lt_dyn (by grind) hx hk⟩
  obtain ⟨n, hn, -, -⟩ := flatness_tolerance
    (b1 := baryonicSq M r1) (b2 := baryonicSq M r2)
    (x := x) (y := y) hp hq hstab heps
  exact ⟨n, hn⟩
