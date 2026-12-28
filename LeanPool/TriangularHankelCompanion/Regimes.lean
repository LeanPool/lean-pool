/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.TriangularHankelCompanion.Perturbation
import Mathlib.Tactic.Ring

/-! # Sign regimes, bounds, and identifiability

For `0 ≤ r*s ≤ 1`, every positive-offset order-two determinant is at most
`1 / 4`. Equality is attained at offset one when `r*s = 1 / 2`. The
moment sequence from `(1, 0)` depends only on the product `r*s`, while the
second coordinate distinguishes some pairs with equal product. At offset
zero under `0 < r*s < 1`, the order-three determinant of the sequence
with added mode `t * 2 ^ n` has the sign of `t`. -/

namespace LeanPool.TriangularHankelCompanion

public section

/-- Natural casts into `Rat` are nonnegative. -/
theorem nat_cast_nonneg : ∀ n : Nat, (0 : Rat) ≤ (n : Rat)
  | 0 => by grind
  | n + 1 => by
      have ih := nat_cast_nonneg n
      have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
        grind
      rw [hc]
      grind

/-- Successor cast into `Rat`. -/
theorem nat_cast_succ (n : Nat) :
    ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind

/-! ## Attainment of the three sign regimes -/

/-- Main result 7.  All three sign regimes of the `2 x 2` Hankel determinant are
attained by explicit parameter pairs, with exact values: `(r, s) = (1, 1 / 2)` gives
`1 / 2` at offset zero and stays positive; `(0, 1)` gives `0` at every
offset; `(1, -1)`, in the signed extension, gives `-1` and stays negative.
The `3 x 3` determinant vanishes for all three.  No regime is only a limit
of parameter pairs. -/
theorem attainment_three_regimes :
    (hankel2 (moments 1 (1 / 2)) 0 = 1 / 2
      ∧ ∀ n : Nat, 0 < hankel2 (moments 1 (1 / 2)) n)
    ∧ (∀ n : Nat, hankel2 (moments 0 1) n = 0)
    ∧ (hankel2 (moments 1 (-1)) 0 = -1
      ∧ ∀ n : Nat, hankel2 (moments 1 (-1)) n < 0)
    ∧ (∀ n : Nat, hankel3 (moments 1 (1 / 2)) n = 0
      ∧ hankel3 (moments 0 1) n = 0
      ∧ hankel3 (moments 1 (-1)) n = 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hankel2_moments_zero]
    grind
  · intro n
    exact hankel2_pos_of_physical (by grind) (by grind) n
  · intro n
    exact (hankel2_eq_zero_iff 0 1 n).mpr (Or.inl rfl)
  · rw [hankel2_moments_zero]
    grind
  · intro n
    exact hankel2_neg_of_negative_product (by grind) n
  · intro n
    exact ⟨(hankel3_eq_zero 1 (1 / 2) 1 0 n).2,
      (hankel3_eq_zero 0 1 1 0 n).2,
      (hankel3_eq_zero 1 (-1) 1 0 n).2⟩

/-- Every rational value is attained as an initial determinant: the transfer `(r, s)
= (v, 1)` has initial determinant exactly `v`.  The determinant map is
surjective onto `Rat`, so no value is excluded a priori. -/
theorem hankel2_zero_surjective (v : Rat) :
    hankel2 (moments v 1) 0 = v := by
  rw [hankel2_moments_zero]
  grind

/-- Every nonnegative value is attained inside the nonnegative quadrant: `(r, s) =
(v, 1)` with `v ≥ 0`. -/
theorem hankel2_zero_surjective_physical {v : Rat}
    (hv : 0 ≤ v) :
    0 ≤ v ∧ hankel2 (moments v 1) 0 = v :=
  ⟨hv, hankel2_zero_surjective v⟩

/-! ## The sharp quarter bound -/

/-- The determinant after one step of evolution is `(r * s) * (1 - r * s)`, the
product whose maximum is the quarter bound. -/
theorem hankel2_one (r s : Rat) :
    hankel2 (moments r s) 1 = (r * s) * (1 - r * s) := by
  rw [hankel2_moments_formula]
  grind

/-- Main result 8.  Sharp bound: in the closed range `0 ≤ r * s ≤ 1`,
the determinant at every offset from one row on is at most `1 / 4`; equality
is attained at `(r, s) = (1, 1 / 2)` at offset one; and no smaller constant
works.  The initial determinant is exempt, and must be: at `r * s = 1` it
equals `1`, so the bound is a statement about the evolved determinant, with
the exemption itself attained. -/
theorem sharp_quarter_bound {r s : Rat}
    (h0 : 0 ≤ r * s) (h1 : r * s ≤ 1) (n : Nat) :
    hankel2 (moments r s) (n + 1) ≤ 1 / 4
      ∧ hankel2 (moments 1 (1 / 2)) 1 = 1 / 4
      ∧ (∀ C : Rat, C < 1 / 4 →
          ¬ hankel2 (moments 1 (1 / 2)) 1 ≤ C)
      ∧ hankel2 (moments 1 1) 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hankel2_moments_formula]
    have hpow : (1 - r * s) ^ (n + 1)
        = (1 - r * s) ^ n * (1 - r * s) := by grind
    rw [hpow]
    have hquarter : (r * s) * (1 - r * s) ≤ 1 / 4 :=
      mul_le_quarter_of_sum_le_one h0 (by grind) (by grind)
    have hnn : 0 ≤ (r * s) * (1 - r * s) :=
      Rat.mul_nonneg h0 (by grind)
    have hpowle : (1 - r * s) ^ n ≤ 1 :=
      pow_le_one (by grind) (by grind) n
    have hpow_nn : 0 ≤ (1 - r * s) ^ n :=
      pow_nonneg (by grind) n
    have hle : ((r * s) * (1 - r * s)) * (1 - r * s) ^ n
        ≤ ((r * s) * (1 - r * s)) * 1 :=
      Rat.mul_le_mul_of_nonneg_left hpowle hnn
    grind
  · rw [hankel2_one]
    grind
  · intro C hC hle
    rw [hankel2_one] at hle
    grind
  · rw [hankel2_moments_zero]
    grind

/-- Equality case of the quarter bound at offset one: the determinant `1 / 4` at offset one
holds exactly at the critical product `r * s = 1 / 2`. -/
theorem quarter_equality_iff {r s : Rat}
    (_h0 : 0 ≤ r * s) (_h1 : r * s ≤ 1) :
    hankel2 (moments r s) 1 = 1 / 4 ↔ r * s = 1 / 2 := by
  rw [hankel2_one]
  constructor
  · intro h
    have hsq : (2 * (r * s) - 1) * (2 * (r * s) - 1) = 0 := by
      grind
    have hzero := eq_zero_of_sq_eq_zero hsq
    grind
  · intro h
    rw [h]
    grind

/-- The evolved determinant is not monotone in the product `r * s`: it rises to
`1 / 4` at `r * s = 1 / 2` and falls to `0` at `r * s = 1`.  Any claim that
larger coupling always means larger determinant is falsified by these two
attained parameter pairs. -/
theorem hankel2_one_not_monotone_in_product :
    hankel2 (moments 1 1) 1 < hankel2 (moments 1 (1 / 2)) 1
      ∧ hankel2 (moments 1 1) 1 = 0 := by
  rw [hankel2_one, hankel2_one]
  constructor <;> grind

/-! ## Monotonicity in the parameters -/

/-- State monotonicity in normalized shunt conductance: with `0 ≤ r ≤ r'`, `s ≥ 0`, and
nonnegative initial state, both boundary coordinates of the `r'` transfer
dominate those of the `r` transfer at every row count, by induction on rows. -/
theorem stateFrom_monotone_in_shunt_conductance {r r' s a b : Rat}
    (hr : 0 ≤ r) (hle : r ≤ r') (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ n : Nat, momentsFrom r s a b n ≤ momentsFrom r' s a b n
      ∧ currentFrom r s a b n ≤ currentFrom r' s a b n
      ∧ 0 ≤ momentsFrom r s a b n
      ∧ 0 ≤ currentFrom r s a b n
  | 0 => by
      rw [momentsFrom_zero, momentsFrom_zero, currentFrom_zero,
        currentFrom_zero]
      exact ⟨by grind, by grind, ha, hb⟩
  | n + 1 => by
      have ih := stateFrom_monotone_in_shunt_conductance hr hle hs ha hb n
      have hm1 := momentsFrom_succ r s a b n
      have hm2 := momentsFrom_succ r' s a b n
      have hc1 := currentFrom_succ r s a b n
      have hc2 := currentFrom_succ r' s a b n
      have hsy : s * currentFrom r s a b n
          ≤ s * currentFrom r' s a b n :=
        Rat.mul_le_mul_of_nonneg_left ih.2.1 hs
      have hrx : r * momentsFrom r s a b n
          ≤ r' * momentsFrom r' s a b n :=
        mul_le_mul_nonneg hle ih.1 hr ih.2.2.1
      have hnn := stateFrom_nonneg hr hs ha hb (n + 1)
      refine ⟨by grind, by grind, hnn.1, hnn.2⟩

/-- Main result 10. Monotonicity in normalized shunt conductance: raising the normalized shunt
conductance in the nonnegative quadrant at fixed `s` never lowers any moment or any second
coordinate, and the second coordinate at the first row rises strictly and exactly with `r`, so
the monotonicity is attained as strict where it can be. -/
theorem moments_monotone_in_shunt_conductance {r r' s : Rat}
    (hr : 0 ≤ r) (hle : r ≤ r') (hs : 0 ≤ s) (n : Nat) :
    moments r s n ≤ moments r' s n
      ∧ current r s n ≤ current r' s n
      ∧ current r s 1 = r ∧ current r' s 1 = r' := by
  have h := stateFrom_monotone_in_shunt_conductance (a := 1) (b := 0)
    hr hle hs (by grind) (by grind) n
  exact ⟨h.1, h.2.1, current_one r s, current_one r' s⟩

/-- State monotonicity in normalized series resistance, the dual statement with the
channels exchanged. -/
theorem stateFrom_monotone_in_series_resistance {r s s' a b : Rat}
    (hs : 0 ≤ s) (hle : s ≤ s') (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ n : Nat, momentsFrom r s a b n ≤ momentsFrom r s' a b n
      ∧ currentFrom r s a b n ≤ currentFrom r s' a b n
      ∧ 0 ≤ momentsFrom r s a b n
      ∧ 0 ≤ currentFrom r s a b n
  | 0 => by
      rw [momentsFrom_zero, momentsFrom_zero, currentFrom_zero,
        currentFrom_zero]
      exact ⟨by grind, by grind, ha, hb⟩
  | n + 1 => by
      have ih := stateFrom_monotone_in_series_resistance hs hle hr ha hb n
      have hm1 := momentsFrom_succ r s a b n
      have hm2 := momentsFrom_succ r s' a b n
      have hc1 := currentFrom_succ r s a b n
      have hc2 := currentFrom_succ r s' a b n
      have hsy : s * currentFrom r s a b n
          ≤ s' * currentFrom r s' a b n :=
        mul_le_mul_nonneg hle ih.2.1 hs ih.2.2.2
      have hrx : r * momentsFrom r s a b n
          ≤ r * momentsFrom r s' a b n :=
        Rat.mul_le_mul_of_nonneg_left ih.1 hr
      have hnn := stateFrom_nonneg hr hs ha hb (n + 1)
      refine ⟨by grind, by grind, hnn.1, hnn.2⟩

/-- Monotonicity in normalized series resistance for the transfer from `(1, 0)`. -/
theorem moments_monotone_in_series_resistance {r s s' : Rat}
    (hs : 0 ≤ s) (hle : s ≤ s') (hr : 0 ≤ r) (n : Nat) :
    moments r s n ≤ moments r s' n
      ∧ current r s n ≤ current r s' n := by
  have h := stateFrom_monotone_in_series_resistance (a := 1) (b := 0)
    hs hle hr (by grind) (by grind) n
  exact ⟨h.1, h.2.1⟩

/-- Determinant monotonicity at offset zero: the initial determinant `r * s` is
monotone in each parameter in the specified parameter range, in contrast to the
evolved determinant, which is not monotone in the product. -/
theorem hankel2_zero_monotone {r r' s : Rat}
    (_hr : 0 ≤ r) (hle : r ≤ r') (hs : 0 ≤ s) :
    hankel2 (moments r s) 0 ≤ hankel2 (moments r' s) 0 := by
  rw [hankel2_moments_zero, hankel2_moments_zero]
  exact Rat.mul_le_mul_of_nonneg_right hle hs

/-! ## Non-identifiability: only the product is seen -/

/-- Same product, same moments: if `r * s = r' * s'` the two transfer from `(1, 0)`s have
identical moment sequences.  Proof by two-step induction through the shared
recurrence and shared initial moments `1, 1`. -/
theorem moments_eq_of_product_eq {r s r' s' : Rat}
    (h : r * s = r' * s') :
    ∀ n : Nat, moments r s n = moments r' s' n := by
  let recurrence := transferRecurrence (1 - r * s)
  have hleft : recurrence.IsSolution (moments r s) :=
    (transferRecurrence_isSolution _ _).mpr (moments_recurrence r s)
  have hright : recurrence.IsSolution (moments r' s') :=
    (transferRecurrence_isSolution _ _).mpr (by simpa only [h] using moments_recurrence r' s')
  have heq := (recurrence.eq_iff_eqOn_range_order _ _ hleft hright).mpr (by
    intro n hn
    have hn' : n < 2 := Finset.mem_range.mp hn
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · rw [moments_zero, moments_zero]
    · rw [moments_one, moments_one])
  exact fun n => congrFun heq n

/-- Swapped parameters give identical moments, the special case `r * s = s * r`
of product invariance. -/
theorem moments_swap (r s : Rat) (n : Nat) :
    moments r s n = moments s r n :=
  moments_eq_of_product_eq (by grind) n

/-- Main result 11.  Non-identifiability: the parameter pairs `(r, s) = (2, 3)` and `(3,
2)` have identical moment sequences and therefore identical `2 x 2` and `3 x
3` Hankel determinants at every offset, yet they are different parameter pairs: their
second coordinates already differ at the first row (`2` against `3`).  No Hankel data
of the moment sequence, finite or infinite, can distinguish them. -/
theorem swap_nonidentifiability :
    (∀ n : Nat, moments 2 3 n = moments 3 2 n)
      ∧ (∀ n : Nat, hankel2 (moments 2 3) n
          = hankel2 (moments 3 2) n)
      ∧ (∀ n : Nat, hankel3 (moments 2 3) n
          = hankel3 (moments 3 2) n)
      ∧ current 2 3 1 = 2 ∧ current 3 2 1 = 3
      ∧ current 2 3 1 ≠ current 3 2 1 := by
  refine ⟨fun n => moments_swap 2 3 n, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [hankel2_apply, hankel2_apply, moments_swap 2 3 n,
      moments_swap 2 3 (n + 1), moments_swap 2 3 (n + 2)]
  · intro n
    rw [hankel3_apply, hankel3_apply, moments_swap 2 3 n,
      moments_swap 2 3 (n + 1), moments_swap 2 3 (n + 2),
      moments_swap 2 3 (n + 3), moments_swap 2 3 (n + 4)]
  · exact current_one 2 3
  · exact current_one 3 2
  · rw [current_one, current_one]
    grind

/-- A third transfer with the same moments: `(1, 6)` shares the product `6` with
`(2, 3)` and `(3, 2)`, so the non-identifiability fiber contains at least
three explicit parameter pairs with three different first second coordinates. -/
theorem product_fiber_three_grids :
    (∀ n : Nat, moments 1 6 n = moments 2 3 n)
      ∧ current 1 6 1 = 1 ∧ current 2 3 1 = 2
      ∧ current 3 2 1 = 3 := by
  refine ⟨fun n => moments_eq_of_product_eq (by grind) n,
    current_one 1 6, current_one 2 3, current_one 3 2⟩

/-- What the moments do identify is exactly the product: the initial determinant
recovers `r * s`, and parameter pairs with different products have different second
moments. -/
theorem product_identified_by_moments {r s r' s' : Rat}
    (h : ∀ n : Nat, moments r s n = moments r' s' n) :
    r * s = r' * s' := by
  have h2 := h 2
  rw [moments_two, moments_two] at h2
  grind

/-! ## Injected boundary mode and the 3 x 3 determinant -/

/-- Moment sequence with an injected boundary mode of amplitude `t` and ratio
`2`: the specified transfer plus a third channel.  This is the minimal extension
that can break the vanishing of the `3 x 3` determinant. -/
@[expose] def perturbedMoments (r s t : Rat) (n : Nat) : Rat :=
  moments r s n + t * 2 ^ n

/-- With no injection the perturbed sequence is the transfer sequence itself. -/
theorem perturbedMoments_zero_amplitude (r s : Rat)
    (n : Nat) :
    perturbedMoments r s 0 n = moments r s n := by
  unfold perturbedMoments
  grind

/-- Exact `3 x 3` determinant of the perturbed sequence at offset zero: `t * (r
* s) * (1 - r * s) * (1 - r * s)`. Each factor has a meaning: amplitude,
coupling product, and squared distance from criticality. -/
theorem hankel3_perturbed_zero (r s t : Rat) :
    hankel3 (perturbedMoments r s t) 0
      = t * (r * s) * ((1 - r * s) * (1 - r * s)) := by
  rw [show perturbedMoments r s t = (fun k => moments r s k + t * 2 ^ k) from rfl,
    hankel3_add_geometric
      ((transferRecurrence_isSolution _ _).mpr (moments_recurrence r s)),
    hankel2_moments_zero, transferRecurrence_charPoly_eval]
  ring

/-- At offset zero the `t * 2 ^ n` injection gives the stated determinant.
When `0 < r * s < 1`, its sign is the sign of `t`. At `(r, s) = (1, 1/2)`,
amplitudes `1, 0, -1` give `1 / 8, 0, -1 / 8`. -/
theorem perturbed_hankel3_formula_sign (r s t : Rat) :
    hankel3 (perturbedMoments r s t) 0
        = t * (r * s) * ((1 - r * s) * (1 - r * s))
      ∧ (0 < r * s → r * s < 1 → 0 < t →
          0 < hankel3 (perturbedMoments r s t) 0)
      ∧ (0 < r * s → r * s < 1 → t < 0 →
          hankel3 (perturbedMoments r s t) 0 < 0)
      ∧ hankel3 (perturbedMoments 1 (1 / 2) 1) 0 = 1 / 8
      ∧ hankel3 (perturbedMoments 1 (1 / 2) 0) 0 = 0
      ∧ hankel3 (perturbedMoments 1 (1 / 2) (-1)) 0
        = -1 / 8 := by
  refine ⟨hankel3_perturbed_zero r s t, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpos hlt ht
    rw [hankel3_perturbed_zero]
    have hsq : 0 < (1 - r * s) * (1 - r * s) :=
      sq_pos_of_ne (by grind)
    exact Rat.mul_pos (Rat.mul_pos ht hpos) hsq
  · intro hpos hlt ht
    rw [hankel3_perturbed_zero]
    have hsq : 0 < (1 - r * s) * (1 - r * s) :=
      sq_pos_of_ne (by grind)
    have hprod := Rat.mul_pos
      (show (0 : Rat) < -t by grind)
      (Rat.mul_pos hpos hsq)
    grind
  · rw [hankel3_perturbed_zero]
    grind
  · rw [hankel3_perturbed_zero]
    grind
  · rw [hankel3_perturbed_zero]
    grind

/-- At criticality `r * s = 1` even the injected mode cannot move the `3 x 3`
determinant at offset zero: the squared factor `(1 - r * s) * (1 - r * s)`
kills it. Critical parameter pairs are blind to this channel at the first window. -/
theorem hankel3_perturbed_critical {r s t : Rat}
    (h : r * s = 1) :
    hankel3 (perturbedMoments r s t) 0 = 0 := by
  rw [hankel3_perturbed_zero, h]
  grind

/-- With no coupling the injected mode also cannot move the `3 x 3` determinant:
a pure geometric channel alone has vanishing Hankel determinants, as `Basic`
shows. -/
theorem hankel3_perturbed_no_coupling {r s t : Rat}
    (h : r * s = 0) :
    hankel3 (perturbedMoments r s t) 0 = 0 := by
  rw [hankel3_perturbed_zero, h]
  grind

/-! ## Growth bounds -/

/-- Lower growth bound: in the specified parameter range the moment after `n + 1` rows is at
least `1` plus the row-length sum of the `n`-row triangle times `r * s`. The bound is attained
at `n = 1` and `n = 2`. -/
theorem moments_lower_bound_nodes {r s : Rat}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∀ n : Nat, 1 + (nodes n : Rat) * (r * s)
      ≤ moments r s (n + 1)
  | 0 => by
      rw [moments_one]
      have hnodes0 : nodes 0 = 0 := nodes_small.1
      rw [hnodes0]
      grind
  | n + 1 => by
      have ih := moments_lower_bound_nodes hr hs n
      have hinc := moments_increment_unit r s (n + 1)
      have hcur := current_ge_linear hr hs (n + 1)
      have hcast : ((n + 1 : Nat) : Rat) * r * s
          = ((n + 1 : Nat) : Rat) * (r * s) := by grind
      have hprod : s * (((n + 1 : Nat) : Rat) * r)
          ≤ s * current r s (n + 1) :=
        Rat.mul_le_mul_of_nonneg_left hcur hs
      have hnodes : nodes (n + 1) = nodes n + (n + 1) := by
        grind [nodes]
      have hcast2 : ((nodes (n + 1) : Nat) : Rat)
          = (nodes n : Rat) + ((n + 1 : Nat) : Rat) := by
        rw [hnodes]
        grind
      rw [hcast2]
      grind

/-- Comparison of coordinates: in the specified parameter range the second coordinate after `n`
rows is at most `n * r` times the moment, cross-multiplied.  The boundary
ratio is therefore controlled by the row count. -/
theorem current_le_linear_mul_moments {r s : Rat}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∀ n : Nat, current r s n ≤ (n : Rat) * r * moments r s n
  | 0 => by
      rw [current_zero]
      grind
  | n + 1 => by
      have ih := current_le_linear_mul_moments hr hs n
      have hcstep := current_succ_unit r s n
      have hmono := (moments_monotone_in_size hr hs n).1
      have hm_nn := moments_nonneg hr hs n
      have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
        grind
      have h1 : (n : Rat) * r * moments r s n
          ≤ (n : Rat) * r * moments r s (n + 1) :=
        Rat.mul_le_mul_of_nonneg_left hmono
          (Rat.mul_nonneg (nat_cast_nonneg n) hr)
      have h3 : r * moments r s n
          ≤ r * moments r s (n + 1) :=
        Rat.mul_le_mul_of_nonneg_left hmono hr
      have h2 : ((n : Rat) + 1) * r * moments r s (n + 1)
          = (n : Rat) * r * moments r s (n + 1)
            + r * moments r s (n + 1) := by grind
      rw [hcast, h2]
      grind

/-- Scaling the initial state scales the whole moment sequence: boundary
amplitude is a pure multiplier, so determinant sign is amplitude-independent
for the `2 x 2` block. -/
theorem momentsFrom_scale (r s a b c : Rat) :
    ∀ n : Nat, momentsFrom r s (c * a) (c * b) n
        = c * momentsFrom r s a b n
      ∧ currentFrom r s (c * a) (c * b) n
        = c * currentFrom r s a b n
  | 0 => by
      rw [momentsFrom_zero, momentsFrom_zero, currentFrom_zero,
        currentFrom_zero]
      constructor <;> grind
  | n + 1 => by
      have ih := momentsFrom_scale r s a b c n
      have hm1 := momentsFrom_succ r s (c * a) (c * b) n
      have hm2 := momentsFrom_succ r s a b n
      have hc1 := currentFrom_succ r s (c * a) (c * b) n
      have hc2 := currentFrom_succ r s a b n
      constructor <;> grind

end

end LeanPool.TriangularHankelCompanion
