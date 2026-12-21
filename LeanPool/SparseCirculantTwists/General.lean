/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.GeneralCount
public import LeanPool.SparseCirculantTwists.GeneralDual

/-!
# Stable characters on finite abelian Cayley graphs

A character is represented by its exponents modulo the order of the group.
Its angle is a real lift in [0, 2π). The count uses finite Pontryagin duality.
-/

@[expose] public section

noncomputable section
namespace Twist

section Group
variable {G : Type} [AddGroup G] [Fintype G] [DecidableEq G]
variable {m : ℕ} [NeZero m]

/-- Embed the exponents into the additive circle ℝ / ℤ. -/
def torusChar (χ : G →+ ZMod m) : G →+ UnitAddCircle := ZMod.toAddCircle.comp χ

omit [Fintype G] [DecidableEq G] in
theorem torusChar_ne_zero {χ : G →+ ZMod m} (h : χ ≠ 0) : torusChar χ ≠ 0 := by
  intro e
  apply h
  ext g
  apply ZMod.toAddCircle_eq_zero.mp
  exact DFunLike.congr_fun e g

omit [Fintype G] [DecidableEq G] in
theorem torusChar_angle (χ : G →+ ZMod m) (u : G) :
    torusChar χ u = ↑(charAngle χ u / (2 * Real.pi) : ℝ) := by
  rw [torusChar, AddMonoidHom.comp_apply, ZMod.toAddCircle_apply, charAngle, angle]
  congr 1
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  field_simp [Real.pi_ne_zero]

/-- The strict transverse Hessian condition for character phases. -/
def CharStable (T : Finset G) (χ : G →+ ZMod m) : Prop :=
  ∀ x : G → ℝ, x ≠ 0 → ∑ u, x u = 0 → 0 < form (cayley T) (charAngle χ) x

/-- Every character is an equilibrium. Reflection pairs the edge terms,
and a self - inverse jump pairs with itself. -/
theorem char_equilibrium (T : Finset G) (χ : G →+ ZMod m) :
    field (cayley T) (charAngle χ) = 0 := by
  funext u
  let r := fun v : G => u - v + u
  have hr (v) : r v - u = u - v := by unfold r; rw [add_sub_cancel_right]
  have hr' (v) : u - r v = v - u := by
    unfold r
    rw [sub_eq_add_neg u (_ + u), neg_add_rev, ← add_assoc, add_neg_cancel, zero_add, neg_sub]
  have hi (v) : r (r v) = v := by
    change u - r v + u = v
    rw [hr', sub_add_cancel]
  have maps : ∀ v ∈ (cayley T).neighborFinset u, r v ∈ (cayley T).neighborFinset u := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at *
    simp only [cayley, SimpleGraph.fromRel_adj] at *
    refine ⟨fun e => hv.1 ?_, ?_⟩
    · exact sub_eq_zero.mp (by rw [← hr v, ← e, sub_self])
    · rw [hr, hr']
      exact hv.2.symm
  suffices h : field (cayley T) (charAngle χ) u = -field (cayley T) (charAngle χ) u by
    change _ = (0 : ℝ)
    linarith
  unfold field charAngle
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' r r maps maps (fun v _ => hi v) (fun v _ => hi v) ?_
  intro v _
  rw [← Real.sin_neg, neg_sub, periodic_sub _ Real.sin_add_two_pi,
    periodic_sub _ Real.sin_add_two_pi, ← map_sub, ← map_sub, hr']

omit [NeZero m] in
theorem char_stable_of_positive {T : Finset G} {χ : G →+ ZMod m}
    (hc : (cayley T).Connected)
    (hp : ∀ u v, (cayley T).Adj u v → 0 < Real.cos (charAngle χ u - charAngle χ v)) :
    CharStable T χ := by
  intro x hx hs
  obtain ⟨i, j, hij, hne⟩ := edge_variation hc x hx hs
  have nonneg (u v) (hv : v ∈ (cayley T).neighborFinset u) :
      0 ≤ Real.cos (charAngle χ u - charAngle χ v) * (x u - x v) ^ 2 :=
    mul_nonneg (hp u v (((cayley T).mem_neighborFinset _ _).mp hv)).le (sq_nonneg _)
  unfold form
  refine div_pos (Finset.sum_pos' (fun u _ => Finset.sum_nonneg (nonneg u))
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (nonneg i) ⟨j,
    ((cayley T).mem_neighborFinset _ _).mpr hij, ?_⟩⟩) (by norm_num)
  exact mul_pos (hp _ _ hij) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

end Group

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {m : ℕ} [NeZero m]

omit [DecidableEq G] in
private theorem finite_exponents : Finite (G →+ ZMod (Fintype.card G)) :=
  Finite.of_injective (fun χ : G →+ ZMod (Fintype.card G) => (χ : G → ZMod (Fintype.card G)))
    DFunLike.coe_injective

/-- Counting positive characters applies even on disconnected graphs. -/
theorem count_positive_characters (T : Finset G) :
    (Fintype.card G ⌈/⌉ (2 ^ (cayley T).degree 0 : ℕ)) - 1 ≤
      {χ : G →+ ZMod (Fintype.card G) | χ ≠ 0 ∧ ∀ u v, (cayley T).Adj u v →
        0 < Real.cos (charAngle χ u - charAngle χ v)}.ncard := by
  let := finite_exponents (G := G)
  have h := count_positive_parameters T charExponent
  rw [AddChar.card_eq] at h
  apply h.trans
  refine Set.ncard_le_ncard_of_injOn charExponent ?_ charExponent_injective.injOn
  intro ψ hψ
  exact ⟨fun e => hψ.1 (charExponent_injective (e.trans (map_zero charExponent).symm)), hψ.2⟩

/-- Connectivity lets us count the opposite character separately. -/
theorem count_positive_characters_double {T : Finset G} (hc : (cayley T).Connected) :
    2 * ((Fintype.card G ⌈/⌉ (2 ^ (cayley T).degree 0 : ℕ)) - 1) ≤
      {χ : G →+ ZMod (Fintype.card G) | χ ≠ 0 ∧ ∀ u v, (cayley T).Adj u v →
        0 < Real.cos (charAngle χ u - charAngle χ v)}.ncard := by
  let := finite_exponents (G := G)
  have h := count_positive_parameters_double hc charExponent charExponent_injective
  rw [AddChar.card_eq] at h
  apply h.trans
  refine Set.ncard_le_ncard_of_injOn charExponent ?_ charExponent_injective.injOn
  intro ψ hψ
  exact ⟨fun e => hψ.1 (charExponent_injective (e.trans (map_zero charExponent).symm)), hψ.2⟩

/-- The stable characters counted here are distinct and nontrivial. -/
theorem count_stable_characters {T : Finset G} (hc : (cayley T).Connected) :
    2 * ((Fintype.card G ⌈/⌉ (2 ^ (cayley T).degree 0 : ℕ)) - 1) ≤
      {χ : G →+ ZMod (Fintype.card G) | χ ≠ 0 ∧ CharStable T χ}.ncard := by
  let := finite_exponents (G := G)
  apply (count_positive_characters_double hc).trans
  refine Set.ncard_le_ncard ?_
  exact fun _ h => ⟨h.1, char_stable_of_positive hc h.2⟩

/-- The main Cayley statement. The phase map for χ is the real representative
of 2π times its nonzero torus homomorphism, by torusChar_angle. -/
theorem exists_stable_character {T : Finset G}
    (hc : (cayley T).Connected) (h : 2 ^ (cayley T).degree 0 < Fintype.card G) :
    ∃ χ : G →+ ZMod (Fintype.card G), torusChar χ ≠ 0 ∧
      field (cayley T) (charAngle χ) = 0 ∧ CharStable T χ := by
  let := finite_exponents (G := G)
  have hceil : 1 < Fintype.card G ⌈/⌉ (2 ^ (cayley T).degree 0 : ℕ) := by
    by_contra! hc'
    have := (ceilDiv_le_iff_le_mul (by positivity : 0 < (2 ^ (cayley T).degree 0 : ℕ))).mp hc'
    rw [mul_one] at this
    exact not_le_of_gt h this
  have hp := lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 2) (Nat.sub_pos_of_lt hceil))
    (count_stable_characters hc)
  obtain ⟨χ, hχ, hs⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp
  exact ⟨χ, torusChar_ne_zero hχ, char_equilibrium T χ, hs⟩

/-- The cyclic specialization of the count recovers the original theorem. -/
theorem exists_cyclic_from_count {T : Finset (ZMod m)} (hc : (circulant T).Connected)
    (h : 2 ^ (circulant T).degree 0 < m) :
    ∃ p : ZMod m, p ≠ 0 ∧ Stable T p := by
  have hceil : 1 < m ⌈/⌉ (2 ^ (circulant T).degree 0 : ℕ) := by
    by_contra! hc'
    have := (ceilDiv_le_iff_le_mul (by positivity : 0 < (2 ^ (circulant T).degree 0 : ℕ))).mp hc'
    rw [mul_one] at this
    exact not_le_of_gt h this
  have hp := lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 2) (Nat.sub_pos_of_lt hceil))
    (count_stable_twists hc)
  exact (Set.ncard_pos (Set.toFinite _)).mp hp

end Twist
