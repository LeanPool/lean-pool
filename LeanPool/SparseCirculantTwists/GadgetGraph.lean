/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Gadget

/-! # Gadget Graph -/

@[expose] public section

noncomputable section
namespace Twist.Gadget

variable {b r : ℕ} {B : ℝ} {J : Finset ℕ}

/-- Interpret the natural jump lengths of a gadget as residues modulo its base. -/
def jumps (b : ℕ) (J : Finset ℕ) : Finset (ZMod b) := J.image Nat.cast

section Graph
private theorem inj (h : Robust b r B J) :
    Set.InjOn (fun a : ℕ => (a : ZMod b)) J := by
  intro a ha d hd he
  have ht : a < b := by have := (h.small a ha).2; omega
  have ht' : d < b := by have := (h.small d hd).2; omega
  have e := congrArg ZMod.val he
  simpa only [ZMod.val_natCast_of_lt ht, ZMod.val_natCast_of_lt ht'] using e

private theorem val (h : Robust b r B J) {x : ZMod b} (hx : x ∈ jumps b J) :
    x ≠ 0 ∧ 2 * x.val < b := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hp, hl⟩ := h.small a ha
  rw [Ne, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt (by omega)]
  exact ⟨hp.ne', hl⟩

variable [NeZero b]

private theorem disj (h : Robust b r B J) :
    Disjoint (jumps b J) ((jumps b J).image Neg.neg) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
  have e := (val h hx).2
  obtain ⟨hn, hl⟩ := val h ha
  rw [ZMod.neg_val, ite_eq_right hn] at e
  omega

private theorem neighbors (h : Robust b r B J) :
    (circulant (jumps b J)).neighborFinset 0 = jumps b J ∪ (jumps b J).image Neg.neg := by
  ext a
  rw [mem_jumps, Finset.mem_union]
  constructor
  · rintro ⟨_, h' | h'⟩
    · exact Or.inr (Finset.mem_image.mpr ⟨-a, h', neg_neg a⟩)
    · exact Or.inl h'
  · rintro (h' | h')
    · exact ⟨(val h h').1, Or.inr h'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h'
      exact ⟨neg_ne_zero.mpr (val h hd).1, Or.inl (by rwa [neg_neg])⟩

theorem degree (h : Robust b r B J) (x : ZMod b) :
    (circulant (jumps b J)).degree x = 2 * J.card := by
  rw [degree_eq_zero_vertex, ← SimpleGraph.card_neighborFinset_eq_degree, neighbors h,
    Finset.card_union_of_disjoint (disj h), Finset.card_image_of_injective _ neg_injective,
    jumps, Finset.card_image_of_injOn (inj h), two_mul]

theorem connected (h : Robust b r B J) : (circulant (jumps b J)).Connected := by
  let a : ZMod b := r
  have ha : a ∈ jumps b J := Finset.mem_image_of_mem _ h.pivot
  have hu : IsUnit a := (ZMod.isUnit_iff_coprime _ _).2 h.unit
  have hne := (val h ha).1
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨0, ?_⟩
  have aux (k : ℕ) : (circulant (jumps b J)).Reachable 0 ((k : ZMod b) * a) := by
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      rw [circulant, SimpleGraph.fromRel_adj]
      exact ⟨by simp [hne], Or.inr (by simpa using ha)⟩
  intro v
  obtain ⟨u, he⟩ := hu
  have h' := aux (v * ↑(u⁻¹)).val
  rw [ZMod.natCast_zmod_val, ← he, mul_assoc, Units.inv_mul, mul_one] at h'
  exact h'

theorem mode_eq (h : Robust b r B J) (p k : ℕ) :
    modeSum (jumps b J) (↑p) (↑k) = 2 * score b J p k := by
  rw [modeSum, neighbors h, Finset.sum_union (disj h), Finset.sum_image neg_injective.injOn]
  simp only [cos_neg_jump, ← two_mul]
  rw [jumps, Finset.sum_image (inj h)]
  unfold score
  simp only [twist, mul_comm (↑p : ZMod b), mul_comm (↑k : ZMod b),
    ← Nat.cast_mul, wave_cast]

theorem negative (h : Robust b r B J) {p : ZMod b} (hp : p ≠ 0) :
    ∃ k : ZMod b, k ≠ 0 ∧ modeSum (jumps b J) p k < 0 := by
  have hn : ¬ b ∣ p.val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact hp
  obtain ⟨k, s, _, hk⟩ := h.test _ hn
  have he := mode_eq h p.val k
  rw [ZMod.natCast_zmod_val] at he
  have hneg : modeSum (jumps b J) p ↑k < 0 := by
    linarith only [he, hk, mul_nonneg h.budget.le (sq_nonneg ((s : ℝ) / b))]
  refine ⟨k, ?_, hneg⟩
  intro e
  rw [e] at hneg
  simp [modeSum, twist, angle] at hneg

theorem minimum_le (h : Robust b r B J) : minNoStableDegree b ≤ 2 * J.card := by
  apply Nat.sInf_le
  refine ⟨jumps b J, connected h, degree h 0, ?_⟩
  intro p hp hs
  obtain ⟨_, _, hk⟩ := negative h hp
  obtain ⟨x, hx, hz, hn⟩ := negative_direction_of_mode hk
  exact (not_lt_of_ge hn.le) (hs x hx hz)

end Graph

theorem repeat_block (h : Robust b r B J) (m : ℕ) (hm : 0 < m) :
    ∃ K, Robust (b ^ m) (r ^ m) B K ∧ K.card = m * J.card := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h0 : m = 0
    · subst m
      simpa using (show ∃ K, Robust b r B K ∧ K.card = J.card from ⟨J, h, rfl⟩)
    obtain ⟨K, g, hK⟩ := ih (by omega)
    have h1 := h.unit.pow_right m
    rw [pow_succ, pow_succ]
    refine ⟨join (b ^ m) r K J, compose g h h1 (h.unit.pow_left m), ?_⟩
    rw [card_join g h h1, hK, Nat.succ_mul]

theorem liminf_le (h : Robust b r B J) :
    Filter.liminf degreeLogRatio Filter.atTop ≤ (2 * (J.card : ℝ)) / Real.logb 2 b := by
  apply Filter.liminf_le_of_le
  · apply Filter.isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
    apply Filter.Eventually.of_forall
    intro n
    unfold degreeLogRatio
    split
    · exact le_rfl
    · rename_i hh
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
      exact div_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hn)
  · intro x hx
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hx
    have hpow : N ≤ b ^ (N + 1) :=
      (Nat.le_succ _).trans (Nat.lt_pow_self h.base).le
    have he := hN _ hpow
    obtain ⟨K, g, hK⟩ := repeat_block h (N + 1) (by omega)
    let : NeZero (b ^ (N + 1)) := ⟨by have := g.base; omega⟩
    have hh : 1 < (b : ℝ) := by exact_mod_cast h.base
    have hl := Real.logb_pos (show (1 : ℝ) < 2 by norm_num) hh
    have hp : (0 : ℝ) < ↑(N + 1 : ℕ) := by positivity
    rw [degreeLogRatio, dite_eq_right (NeZero.ne _), Nat.cast_pow, Real.logb_pow] at he
    apply he.trans
    rw [div_le_div_iff₀ (mul_pos hp hl) hl, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hl.le
    have ht : (minNoStableDegree (b ^ (N + 1)): ℝ) ≤ 2 * ↑K.card := by exact_mod_cast minimum_le g
    rw [hK, Nat.cast_mul] at ht
    linarith only [ht]

end Twist.Gadget
