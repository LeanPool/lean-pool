/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeAnchor

/-! Reduction from unrestricted relative growth to the working
conditions in a quotient. The kernel is absorbed by the lifting theorem. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {u D n c k a b t m : ℕ}
variable {G F : Type} [Group G] [DecidableEq G] [Group F] [DecidableEq F] {S : Finset G}


namespace Frame
variable (h : Frame u D)
include h

open Classical in
theorem reach_four : D ^ 4 ≤ reach u D :=
  Nat.pow_le_pow_right h.dp ((show 4 ≤ u by have := h.big; omega).trans (h.u_pow (by decide)))

open Classical in
theorem height_bound : D ^ (u ^ 11) * (mesh u) ^ (mesh u) < 2 ^ (stop u) := by
  rw [h.exp, mesh, stop, ← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have a : bits u * u ^ 11 ≤ 2 ^ u := by
    rw [bits, ← pow_add]
    exact (Nat.pow_le_pow_right h.up (by decide)).trans h.dominates
  have b : u ^ 13 * 2 ^ (u ^ 13) ≤ 2 ^ (u ^ 14) := by
    refine (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := u ^ 13)).le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (h.add_pow 13)
  have c := a.trans (Nat.pow_le_pow_right (by decide) (h.u_pow (by decide : 0 < 14)))
  have d : 2 ^ (u ^ 14) + 2 ^ (u ^ 14) ≤ 2 ^ (u ^ 15) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.add_le_add_left (Nat.one_le_pow _ _ h.up) _).trans (h.add_pow 14))
  exact ((Nat.add_le_add c b).trans d).trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right h.two (by decide)))

open Classical in
theorem large_radius : 6 * D ≤ reach u D := by
  have l := h.large
  exact (Nat.mul_le_mul_right _ (by omega : 6 ≤ D)).trans ((sq D).symm.le.trans
    ((Nat.pow_le_pow_right h.dp (by decide : 2 ≤ 4)).trans h.reach_four))

open Classical in
theorem ample (bt : b ≤ t) (dt : D ≤ t) :
    (2 * stop u + (b + b)) * stop u + (b + b) ≤ t * (reach u D + 1) := by
  have le := h.stop_le.trans dt
  have v := Nat.mul_le_mul (by omega : 2 * stop u + (b + b) ≤ 4 * t) h.stop_le
  have w := Nat.mul_le_mul_left t h.large_radius
  have c : t ≤ t * D := Nat.le_mul_of_pos_right _ h.dp
  rw [mul_add, mul_one]
  rw [show 4 * t * D = 4 * (t * D) by ring] at v
  rw [show t * (6 * D) = 6 * (t * D) by ring] at w
  omega

open Classical in
omit h in
theorem wide_size (s : Alphabet S) (vol : Relative S u (outer u D))
    (p : 0 < b) (le : m ≤ outer u D) :
    (S ^ m).card ≤ D ^ (u ^ 11) * (S ^ b).card := by
  have e : (S ^ m).card ≤ (outer u D) ^ u * S.card :=
    (card_at s (le.trans (Nat.le_self_pow (by decide : growthVolumeExponent ≠ 0) _))).trans vol
  rw [Frame.outer_volume] at e
  exact e.trans (Nat.mul_le_mul_left _ (by simpa using card_at s (show 1 ≤ b from p)))

open Classical in
theorem narrow_size (s : Alphabet S) (vol : Relative S u (outer u D))
    (w : Anchor S u D b t) (le : m ≤ outer u D) :
    (S ^ m).card ≤ (D ^ (u ^ 11) * (mesh u) ^ (mesh u)) * (narrow S (500 * t) b).card := by
  have pos := h.dp.trans_le w.large
  have bnd := narrow_dense s (by unfold mesh; positivity) w.net
  rw [mul_assoc]
  exact (Frame.wide_size s vol pos le).trans (Nat.mul_le_mul_left _ bnd)

open Classical in
theorem cleanup (s : Alphabet S) (top : gen S = ⊤)
    (vol : Relative S u (outer u D)) (w : Anchor S u D b t) :
    ∃ T ⊆ S ^ (outer u D), (gen T).Normal ∧ FiniteDown (gen T) ∧
      gen (narrow S (500 * t) b) ≤ gen T := by
  let B := narrow S (500 * t) b
  have bt : b ≤ t := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ (u ^ 8))).trans w.low
  have dt := w.large.trans bt
  have bs : B ⊆ S ^ (b + b) := filter_subset _ _
  have small := h.narrow_size s vol w ((h.ample bt dt).trans w.high)
  have pos : 0 < B.card := card_pos.mpr ⟨_, (narrow_alpha s _ _).unit⟩
  obtain ⟨i, hi, norm⟩ := normal_stage s top bs (small.trans_lt
    (Nat.mul_lt_mul_of_pos_right h.height_bound pos))
  have it := hi.le.trans (h.stop_le.trans dt)
  refine ⟨spin S B i, (spin_sub s bs i).trans (pow_subset_pow_right s.unit ?_),
    norm, narrow_down s h.gt it (h.narrow_room w.low) w.base, gen_mono (spin_base s)⟩
  have p := h.dp
  have lim : 4 ≤ reach u D := by have := h.large_radius; omega
  exact (show 2 * i + (b + b) ≤ t * 4 by omega).trans
    ((Nat.mul_le_mul_left _ (lim.trans (Nat.le_succ _))).trans w.high)

open Classical in
theorem ready_image (s : Alphabet S) (vol : Relative S u (outer u D))
    (w : Anchor S u D b t) (q : G →* F)
    (inc : gen (narrow S (500 * t) b) ≤ q.ker) :
    Ready ((S ^ t).image q) u D := by
  have bt : b ≤ t := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ (u ^ 8))).trans w.low
  have dt := w.large.trans bt
  have p := h.dp.trans_le dt
  have a := w.high
  rw [mul_add, mul_one] at a
  refine ⟨alpha_image q (s.power t), image_growth q s (by omega : t * 201 + t ≤ 1000 * t) w.base,
    image_growth q s le_rfl w.localSize,?_,?_,?_⟩
  · have v := Frame.wide_size s vol p a
    exact (image_growth q s le_rfl v).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right h.dp (Nat.pow_le_pow_right h.up (by decide))))
  · have ub : t * reach u D + (b + b) ≤ (outer u D) ^ growthVolumeExponent := by
      have pos := h.scale.large
      have z := (Nat.mul_le_mul_right _ (by omega : 2 ≤ outer u D)).trans
        ((sq _).symm.le.trans (Nat.pow_le_pow_right h.scale.lp (by decide : 2 ≤
            growthVolumeExponent)))
      omega
    have vol' : (S ^ ((outer u D) ^ growthVolumeExponent)).card ≤ D ^ (u ^ 11) * (S ^ b).card := by
      unfold Relative at vol
      rw [Frame.outer_volume] at vol
      exact vol.trans (Nat.mul_le_mul_left _ (by simpa using card_at s (show 1 ≤ b from
          h.dp.trans_le w.large)))
    have dense := narrow_dense s (by unfold mesh; positivity) w.net
    have e := vol'.trans (Nat.mul_le_mul_left _ dense)
    rw [← mul_assoc] at e
    refine (image_bound q s ub (filter_subset _ _) inc e
      (card_pos.mpr ⟨_, (narrow_alpha s _ _).unit⟩)).trans_lt ?_
    exact h.height_bound.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right h.up (by decide))))
  obtain ⟨V, l, v, z⟩ := w.cutoff
  exact ⟨V, l, v, image_volume q s le_rfl z⟩

end Frame
end BGT.Gap
