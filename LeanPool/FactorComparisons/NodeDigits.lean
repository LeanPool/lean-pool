/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.MarkerState
public import LeanPool.FactorComparisons.DigitAtoms

/-!
# Comparing the edge relations across radices

Transfer graph edges between large bases and update a node from the successive low digits of an
actual query.
-/

@[expose] public section

namespace MarkerExact

variable {k R L : Nat}

/-! The digit sum lies below twice the base. Test the two special
residues before taking the remainder. -/
private theorem ends {s : Nat} (hs : s < 2*k) :
    (s % k = 0 ↔ s = 0 ∨ s = k) ∧
    (s % k + 1 = k ↔ s = k-1 ∨ s+1 = 2*k) := by
  by_cases h : s < k
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : s ≥ k),
      Nat.mod_eq_of_lt (by omega : s-k < k)]
  omega

theorem DigitAtoms.advance_eq {d e u f : Nat} (p : DigitAtoms k e d R f u)
    (hd : d < k) (he : e < k) (hu : u < R) (hf : f < R) (t : Track) :
    advance k d e t = advance R u f t := by
  have hi := Bool.toNat_le t.carry
  have old := ends (by omega : d + e + t.carry.toNat < 2*k)
  have new := ends (by omega : u + f + t.carry.toNat < 2*R)
  have hit : (d+e+t.carry.toNat)%k = 0 ↔ (u+f+t.carry.toNat)%R = 0 := by
    rw [old.1, new.1, p.at_zero _ hi, p.at_base _ hi]
  have near : (d+e+t.carry.toNat)%k+1 = k ↔ (u+f+t.carry.toNat)%R+1 = R := by
    rw [old.2, new.2, p.before_base _ hi, p.at_top _ hi]
  simp only [advance, decide_eq_decide.mpr p.zero, decide_eq_decide.mpr (p.carry _ hi),
    decide_eq_decide.mpr hit, decide_eq_decide.mpr near]

private theorem edge_transfer (hk : 9 ≤ k) (hR : 9 ≤ R) {t t' : Node} :
    edge k t t' → edge R t t' := by
  rintro ⟨a, ha, b, hb, e, he, next, flag, rfl⟩
  obtain ⟨u, v, f, hu, hv, hf, ze, eq, left, right⟩ :=
    digits_transfer_large hk hR ha hb he
  refine ⟨u, hu, v, hv, f, hf, next, ?_, ?_⟩
  · simpa only [decide_eq_decide.mpr (not_congr ze)] using flag
  · simp only [stepNode, decide_eq_decide.mpr eq,
      left.advance_eq ha he hu hf, right.advance_eq hb he hv hf]

/-- The set of possible edges is independent of the base from nine onward.
The statement covers all nodes, including nodes that are unreachable. -/
theorem edge_iff_large (hk : 9 ≤ k) (hR : 9 ≤ R) (t t' : Node) :
    edge k t t' ↔ edge R t t' :=
  ⟨edge_transfer hk hR, edge_transfer hR hk⟩

/-! Split a number into a low remainder and the next digit. -/
private theorem bool_and {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : p ↔ q ∧ r) : decide p = (decide q && decide r) :=
  Bool.eq_iff_iff.mpr (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h)

private theorem packed_zero (hL : 1 ≤ L) (r d : Nat) :
    r + L*d = 0 ↔ r = 0 ∧ d = 0 := by
  simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero]
  omega

private theorem packed_carry {r d : Nat} (hr : r < L) :
    L*k ≤ r + L*d ↔ k ≤ d := by
  constructor
  · intro h
    by_cases good : k ≤ d
    · exact good
    have bound := Nat.mul_le_mul_left L (show d+1 ≤ k by omega)
    rw [Nat.mul_succ] at bound
    omega
  · intro h
    have := Nat.mul_le_mul_left L h
    omega

private theorem packed_near {r d : Nat} (hr : r < L) (hd : d < k) :
    r + L*d + 1 = L*k ↔ r+1 = L ∧ d+1 = k := by
  have bound := Nat.mul_le_mul_left L hd
  rw [Nat.mul_succ] at bound
  constructor
  · intro h
    refine ⟨by omega, Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) ?_⟩
    rw [Nat.mul_succ]
    omega
  · rintro ⟨e, eq⟩
    rw [← eq, Nat.mul_succ]
    omega

private theorem packed_mod {r d : Nat} (hr : r < L) (hk : 2 ≤ k) :
    (r + L*d) % (L*k) = r + L*(d%k) := by
  have bound := Nat.mul_le_mul_left L (Nat.mod_lt d (by omega : 0 < k))
  rw [Nat.mul_succ] at bound
  rw [← Nat.add_mod_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (by omega)]

private theorem carry_split (hL : 1 ≤ L) (a n : Nat) :
    a%L + n%L = (a+n)%L + L * (track L a n).carry.toNat := by
  have := Nat.mod_lt a hL
  have := Nat.mod_lt n hL
  simp only [track, Nat.add_mod a n L]
  by_cases h : L ≤ a%L + n%L
  · rw [decide_eq_true h, Nat.mod_eq_sub_mod h,
        Nat.mod_eq_of_lt (by omega : a%L + n%L - L < L)]
    simp
    omega
  · rw [decide_eq_false h, Nat.mod_eq_of_lt (by omega : a%L + n%L < L)]
    simp

/-- Low residues account for the incoming carry. The high digit of the
sum and the old two residue flags determine the two new flags. -/
theorem track_step (hL : 1 ≤ L) (hk : 2 ≤ k) (a n : Nat) :
    track (L*k) a n =
      advance k ((a/L)%k) ((n/L)%k) (track L a n) := by
  let h := (a/L)%k + (n/L)%k + (track L a n).carry.toNat
  have hr := Nat.mod_lt (a+n) hL
  have hs : a%(L*k) + n%(L*k) = (a+n)%L + L*h := by
    unfold h
    rw [Nat.mod_mul, Nat.mod_mul, Nat.mul_add, Nat.mul_add]
    have := carry_split hL a n
    omega
  have hm : (a+n)%(L*k) = (a+n)%L + L*(h%k) := by
    rw [Nat.add_mod a n (L*k), hs, packed_mod hr hk]
  simp only [track, advance, Track.mk.injEq]
  refine ⟨bool_and ?_, decide_eq_decide.mpr ?_, bool_and ?_, bool_and ?_⟩
  · rw [Nat.mod_mul]
    exact packed_zero hL _ _
  · rw [hs]
    exact packed_carry hr
  · rw [hm]
    exact packed_zero hL _ _
  · rw [hm]
    exact packed_near hr (Nat.mod_lt h (by omega : 0 < k))

private theorem packed_equal (L k a b : Nat) :
    a%(L*k) = b%(L*k) ↔ a%L = b%L ∧ (a/L)%k = (b/L)%k := by
  constructor
  · intro e
    have lo := congrArg (· % L) e
    have hi := congrArg (· / L) e
    simp only [Nat.mod_mul_right_mod] at lo
    simp only [Nat.mod_mul_right_div_self] at hi
    exact ⟨lo, hi⟩
  · rintro ⟨lo, hi⟩
    rw [Nat.mod_mul, Nat.mod_mul, lo, hi]

theorem state_step (hL : 1 ≤ L) (hk : 2 ≤ k) (a b n : Nat) :
    state (L*k) a b n =
      stepNode k ((a/L)%k) ((b/L)%k) ((n/L)%k) (decide (L*k ≤ n)) (state L a b n) := by
  simp only [state, stepNode, Node.mk.injEq]
  exact ⟨True.intro, bool_and (packed_equal L k a b), track_step hL hk a n, track_step hL hk b n⟩

theorem state_future (hL : 1 ≤ L) (hk : 2 ≤ k) (a b n : Nat) :
    (state L a b n).future = (decide ((n/L)%k ≠ 0) || decide (L*k ≤ n)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [state, Bool.or_eq_true, decide_eq_true_eq]
  by_cases big : L*k ≤ n
  · have bound := Nat.mul_le_mul_left L hk
    rw [Nat.mul_two] at bound
    omega
  · have small : n/L < k := (Nat.div_lt_iff_lt_mul hL).mpr (by rw [Nat.mul_comm]; omega)
    rw [Nat.mod_eq_of_lt small]
    have low : n/L < 1 ↔ n < L := by
      simpa using (Nat.div_lt_iff_lt_mul (x := n) (y := 1) hL)
    have nonneg : 0 ≤ n/L := Nat.zero_le _
    omega

/-- Every actual query supplies a graph edge at every positive scale. -/
theorem state_edge (hL : 1 ≤ L) (hk : 2 ≤ k) (a b n : Nat) :
    edge k (state L a b n) (state (L*k) a b n) := by
  have pos : 0 < k := by omega
  exact ⟨_, Nat.mod_lt (a/L) pos, _, Nat.mod_lt (b/L) pos, _, Nat.mod_lt (n/L) pos,
    _, state_future hL hk a b n, state_step hL hk a b n⟩

end MarkerExact
