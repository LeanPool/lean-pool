/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.ExplicitExponents
public import LeanPool.EffectiveBGT.RelativeReduction

/-! The quotient series suffices for the unrestricted relative conclusion. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

variable {u D n c k a b t m : ℕ}
variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}


namespace Frame
variable (h : Frame u D)
include h

open Classical in
theorem series_room (le : n ≤ u ^ 50) : (n + 1) * u ^ 40 ≤ (u ^ 40) ^ adaptedRankExponent := by
  have z : 1 ≤ u ^ 50 := Nat.one_le_pow _ _ h.up
  have e := (show n + 1 ≤ u ^ 50 + u ^ 50 by omega).trans (h.add_pow 50)
  rw [← pow_mul]
  refine (Nat.mul_le_mul_right _ e).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right h.up (by decide : 51 + 40 ≤ 40 * adaptedRankExponent)

open Classical in
theorem reduce (s : Alphabet S) (top : gen S = ⊤)
    (vol : Relative S u (outer u D)) (reduced : ReducedGap u D) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H := by
  obtain ⟨b, t, w⟩ := h.anchor s vol
  obtain ⟨T, ts, norm, d, sub⟩ := h.cleanup s top vol w
  let q := QuotientGroup.mk' (gen T)
  have ker : gen T = q.ker := (QuotientGroup.ker_mk' _).symm
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  let A := (S ^ t).image q
  have ready := h.ready_image s vol w q (sub.trans ker.le)
  obtain ⟨n, hn, chain⟩ := reduced ready
  have room : A ^ (D ^ 4) ⊆ (S ^ (outer u D)).image q := by
    unfold A
    rw [← image_pow, ← pow_mul]
    exact image_mono _ (pow_subset_pow_right s.unit
      ((Nat.mul_le_mul_left _ (h.reach_four.trans (Nat.le_succ _))).trans w.high))
  have lift := chain.preimage q sur ker ts d room
  have bt : b ≤ t := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ (u ^ 8))).trans w.low
  rw [power_image_gen q s top sur (h.dp.trans_le (w.large.trans bt)), Subgroup.comap_top] at lift
  have v : Relative S (u ^ 40) (outer u D) := vol.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h.scale.lp (h.u_pow (by decide))))
  obtain ⟨H, _, fi, nil⟩ := (lift.lift v h.scale s (h.series_room hn)).2
  exact ⟨H, fi.finiteIndex, nil⟩

open Classical in
theorem product_budget :
    ((2 * growth u) ^ slabExponent + 1) ^ (shifts u) * 100 ≤ D ^ (u ^ 8) := by
  have big := h.big
  have p := h.up
  have gp := h.gp
  have k := h.gt
  have m : (2 * growth u) ^ slabExponent + 1 ≤ (growth u) ^ (2 * slabExponent + 1) := by
    have le := Nat.one_le_pow slabExponent (2 * growth u) (by positivity)
    calc
      _ ≤ (2 * growth u) ^ slabExponent * 2 := by omega
      _ ≤ (growth u * growth u) ^ slabExponent * growth u :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ k) _) k
      _ = _ := by rw [← sq, ← pow_mul, ← pow_succ]
  have z : shifts u ≤ 2 * (u ^ 3 * bits u) := by
    have a := Nat.mul_pos (pow_pos p 3) h.bits_pos
    unfold shifts
    omega
  have e := (Nat.pow_le_pow_left m (shifts u)).trans
    (Nat.pow_le_pow_right (pow_pos gp _) z)
  have bd : 100 ≤ (growth u) ^ (u ^ 3 * bits u) := by
    have a : u ≤ growth u := (Nat.lt_two_pow_self (n := u)).le.trans
      (Nat.pow_le_pow_right (by decide) (h.u_pow (by decide)))
    exact (by omega : 100 ≤ growth u).trans (Nat.le_self_pow
      (Nat.mul_pos (pow_pos p 3) h.bits_pos).ne' _)
  apply (Nat.mul_le_mul e bd).trans
  rw [growth, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, h.exp, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = bits u * u ^ 7 * 10003 := by
      unfold slabExponent
      ring
    _ ≤ bits u * u ^ 7 * u := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [mul_assoc, ← pow_succ]

open Classical in
theorem active_word (v : Ready S u D) (t : Alphabet T)
    (bad : ¬FiniteDown (gen T)) (bound : a ≤ D ^ (u + 2)) :
    ∃ x ∈ (spin S T (span u)) ^ (D ^ (u ^ 8) / 100), x ∉ S ^ (4 * a) := by
  have big := h.big
  have large := h.large
  have base : (S ^ (200 + 1)).card ≤ growth u * (S ^ 1).card := by rw [pow_one]; exact v.base
  have le : 4 * a + 200 ≤ D ^ (4 * u) := by
    have e : 1 ≤ D ^ (u + 2) := Nat.one_le_pow _ _ h.dp
    exact (show 4 * a + 200 ≤ D ^ (u + 2) * 204 by omega).trans
      ((Nat.mul_le_mul_left _ (by omega : 204 ≤ D)).trans
        ((pow_succ _ _).symm.le.trans (Nat.pow_le_pow_right h.dp (by omega))))
  have p : 0 < S.card := card_pos.mpr ⟨_, v.alpha.unit⟩
  have hi : D ^ (u ^ 3) < 2 ^ (shifts u) := by
    rw [h.exp, ← pow_mul, mul_comm (bits u), shifts]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have size := ((card_at v.alpha le).trans v.localSize).trans_lt
    (Nat.mul_lt_mul_of_pos_right hi p)
  have sz : (S ^ (4 * a + 200)).card < 2 ^ (shifts u) * (S ^ 200).card :=
    size.trans_le (Nat.mul_le_mul_left _ (by simpa using card_at v.alpha (by decide : 1 ≤ 200)))
  obtain ⟨x, hx, out⟩ := pool_escape v.alpha t (by decide) h.gp base bad _ sz
  exact ⟨x, (spin_alpha v.alpha t _).pad hx ((Nat.le_div_iff_mul_le (by decide)).mpr
    h.product_budget), out⟩

end Frame
end BGT.Gap
