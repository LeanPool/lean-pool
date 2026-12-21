/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SharpPolynomial

/-! Lower degree threshold for every elementary abelian p-group. -/

@[expose] public section

noncomputable section
namespace Twist.Sharp

section Embed
variable {p m d : ℕ} [NeZero p] [NeZero m]

/-- Embed p-th roots as m-th roots by scaling exponents when m = p d. -/
def inflate (h : m = p * d) : ZMod p →+ ZMod m where
  toFun a := ((a.val * d : ℕ) : ZMod m)
  map_zero' := by simp
  map_add' a b := by
    rcases lt_or_ge (a.val + b.val) p with h₁ | h₁
    · rw [ZMod.val_add_of_lt h₁, add_mul, Nat.cast_add]
    have he := ZMod.val_add_val_of_le h₁
    have h0 : ((p * d : ℕ) : ZMod m) = 0 := by rw [← h, ZMod.natCast_self]
    rw [← Nat.cast_add, ← add_mul, he, add_mul, Nat.cast_add, h0, add_zero]

theorem inflate_val (h : m = p * d) (x : ZMod p) : (inflate h x).val = x.val * d := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => NeZero.ne m (by simp [h, e])
  exact ZMod.val_natCast_of_lt ((Nat.mul_lt_mul_of_pos_right x.val_lt hd).trans_eq h.symm)

theorem inflate_injective (h : m = p * d) : Function.Injective (inflate h) := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => NeZero.ne m (by simp [h, e])
  intro a b e
  have he := congrArg ZMod.val e
  rw [inflate_val, inflate_val] at he
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_right hd he)

theorem angle_inflate (h : m = p * d) (x : ZMod p) : angle (inflate h x) = angle x := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => NeZero.ne m (by simp [h, e])
  rw [angle, inflate_val, angle, show (m : ℝ) = p * (d : ℝ) by exact_mod_cast h, Nat.cast_mul]
  rw [← mul_assoc, mul_div_mul_right _ _ (by positivity : (d : ℝ) ≠ 0)]

end Embed

/-- Positive half of the forbidden residues, including the midpoint. -/
def forbidden (p : ℕ) := Finset.Icc ((p + 3) / 4) (p / 2)

theorem forbidden_card (p : ℕ) : (forbidden p).card = p / 2 + 1 - (p + 3) / 4 := by
  rw [forbidden, Nat.card_Icc]

variable {p k m : ℕ} [Fact p.Prime] [NeZero m]

private theorem forbidden_ne_zero (b : ℕ) (h : b ∈ forbidden p) : (b : ZMod p) ≠ 0 := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp h
  have hp := (Fact.out : p.Prime).two_le
  intro e
  have he := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at he
  omega

private theorem positive_small (a : ZMod p) (h : 4 * a.val < p) : 0 < Real.cos (angle a) := by
  have hh : 4 * (a.val : ℝ) < p := by exact_mod_cast h
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply Real.cos_pos_of_mem_Ioo
  unfold angle
  constructor
  · exact lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) (by positivity)
  · rw [div_lt_iff₀ hp]
    linarith only [mul_lt_mul_of_pos_left hh Real.pi_pos]

private theorem positive_of_avoids (a : ZMod p)
    (ha : ∀ b ∈ forbidden p, a ≠ b) (hn : ∀ b ∈ forbidden p, -a ≠ b) :
    0 < Real.cos (angle a) := by
  have hp := (Fact.out : p.Prime).pos
  have small (x : ZMod p) (hx : ∀ b ∈ forbidden p, x ≠ b) (hle : 2 * x.val ≤ p) :
      0 < Real.cos (angle x) := by
    apply positive_small
    by_contra! h
    exact hx x.val (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (by rw [ZMod.natCast_zmod_val])
  by_cases h : 2 * a.val ≤ p
  · exact small a ha h
  have h0 : a ≠ 0 := by intro e; simp [e] at h
  have hneg := small (-a) hn (by rw [ZMod.neg_val, ite_eq_right h0]; omega)
  rw [← zero_sub a, ← periodic_sub _ Real.cos_add_two_pi] at hneg
  simpa [angle] using hneg

/-- If the signed degree is too small, the graph has a nontrivial
strictly stable character. The target exponent can be any multiple of p. -/
theorem exists_stable_prime {T : Finset (Cube p k)} (hc : (cayley T).Connected)
    (hm : p ∣ m) (h : (cayley T).degree 0 * (forbidden p).card < (p - 1) * k) :
    ∃ χ : Cube p k →+ ZMod m, χ ≠ 0 ∧ CharStable T χ := by
  obtain ⟨d, hd⟩ := hm
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  obtain ⟨x, hx, hgood⟩ := avoids_residues _ _ forbidden_ne_zero h
  refine ⟨(inflate hd).comp (dot x), ?_, char_stable_of_positive hc ?_⟩
  · intro e
    apply dot_nonzero hx
    apply AddMonoidHom.ext
    intro u
    apply inflate_injective hd
    exact (DFunLike.congr_fun e u).trans (map_zero _).symm
  · intro u v huv
    have ha : u - v ∈ (cayley T).neighborFinset 0 := by
      rw [SimpleGraph.mem_neighborFinset]
      simp only [cayley, SimpleGraph.fromRel_adj,
        zero_sub, sub_zero, neg_sub]
      exact ⟨(sub_ne_zero.mpr huv.1).symm, huv.2.symm⟩
    have hb : v - u ∈ (cayley T).neighborFinset 0 := by
      rw [SimpleGraph.mem_neighborFinset]
      simp only [cayley, SimpleGraph.fromRel_adj,
        zero_sub, sub_zero, neg_sub]
      exact ⟨(sub_ne_zero.mpr huv.symm.1).symm, huv.2⟩
    unfold charAngle
    rw [periodic_sub _ Real.cos_add_two_pi, ← map_sub, AddMonoidHom.comp_apply, angle_inflate]
    refine positive_of_avoids _ (hgood _ ha) ?_
    rw [← map_neg, neg_sub]
    exact hgood _ hb

/-- No nonzero stable character in the group-order convention forces the
polynomial lower bound on degree. -/
theorem degree_lower {T : Finset (Cube p k)} (hc : (cayley T).Connected)
    (hn : ∀ χ : Cube p k →+ ZMod (Fintype.card (Cube p k)), χ ≠ 0 → ¬CharStable T χ) :
    (p - 1) * k ≤ (cayley T).degree 0 * (forbidden p).card := by
  by_contra! h
  have hk : 0 < k := by
    by_contra! hk
    simp [Nat.eq_zero_of_le_zero hk] at h
  have hm : p ∣ Fintype.card (Cube p k) := by
    rw [card]
    exact dvd_pow_self p hk.ne'
  obtain ⟨χ, hχ, hs⟩ := exists_stable_prime hc hm h
  exact hn χ hχ hs

end Twist.Sharp
