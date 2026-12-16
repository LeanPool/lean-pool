/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasiRankStatement
public import LeanPool.EffectiveBGT.RankBound

/-! Logarithmic generator rank in the torsion-free case and
modulo the finite torsion subgroup in general. -/

@[expose] public noncomputable section
namespace BGT
open Layers Root Finset
open scoped Pointwise


variable {G : Type} [Group G] [DecidableEq G] {K : ℝ} {A X : Finset G}

open Classical in
theorem Root.trim (sym : ∀ a ∈ A, a⁻¹ ∈ A) (card : (X.card : ℝ) ≤ K) (cov : A ^ 2 ⊆ X * A) :
    ∃ B : Finset G, B ⊆ A ^ 3 ∧ (B.card : ℝ) ≤ K ∧ A ^ 2 ⊆ B * A := by
  refine ⟨X ∩ A ^ 3, inter_subset_right, (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans
      card,?_⟩
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_mul.mp (cov hx)
  have f : y * z * z⁻¹ ∈ A ^ 3 := by rw [pow_succ]; exact mul_mem_mul hx (sym _ hz)
  exact mul_mem_mul (mem_inter.mpr ⟨hy, by simpa using f⟩) hz

open Classical in
theorem corollary12ModuloTorsion : Corollary12ModuloTorsion := by
  intro K _ k u G inst dec A one sym cover
  obtain ⟨X, card, cov⟩ := cover
  have cx : X.card ≤ k := (Nat.cast_le.mp (card.trans (Nat.le_ceil _))).trans (le_max_right _ _)
  obtain ⟨lo, lim⟩ := quasi_scale k
  have h := global_covered one sym (trim sym card cov)
  obtain ⟨T, alpha, st, ⟨I, hn, fin, sub, d, a⟩, room, sz, c, few⟩ := rank_set h lo lim
  obtain ⟨J, nj, le, fj, torsion, tf, nil⟩ := finite_factor fin a
  obtain ⟨r, bd, cls, rk⟩ := image_rank one sym cov cx lim alpha.unit st room
    (QuotientGroup.mk' J) (QuotientGroup.mk'_surjective _) tf nil
  let V := Layers.span T
  have low : Group.IsNilpotent (V ⧸ I) := ⟨d, a.top⟩
  exact ⟨V, I, J, hn, nj, T, r, alpha.unit, alpha.inv, st, room _ le_rfl, rfl, sz, c, few,
    fin, sub, low, Global.virtually I low, le, fj, torsion, bd, cls, fun S => rk S le_top⟩

open Classical in
theorem corollary12TorsionFree : Corollary12TorsionFree := by
  intro K _ k u G inst dec torsion A one sym cover
  obtain ⟨X, card, cov⟩ := cover
  have cx : X.card ≤ k := (Nat.cast_le.mp (card.trans (Nat.le_ceil _))).trans (le_max_right _ _)
  obtain ⟨lo, lim⟩ := quasi_scale k
  have h := global_covered one sym (trim sym card cov)
  obtain ⟨T, alpha, st, ⟨I, hn, fin, _, d, a⟩, room, sz, c, few⟩ := rank_set h lo lim
  let V := Layers.span T
  have free : Aperiodic G := fun x n p e => torsion _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, p, e⟩)
  have tf := free.subgroup V
  have inj : Function.Injective (QuotientGroup.mk' I) := by
    intro x y e
    have m : x * y⁻¹ ∈ I := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' I _ = 1
      rw [map_mul, map_inv, e, mul_inv_cancel]
    obtain ⟨n, p, u⟩ := isOfFinOrder_iff_pow_eq_one.mp (finite_order I m)
    exact mul_inv_eq_one.mp (tf p u)
  have low : Group.IsNilpotent (V ⧸ I) := ⟨d, a.top⟩
  have nil : Group.IsNilpotent V :=
    Group.nilpotent_of_mulEquiv (MulEquiv.ofBijective (QuotientGroup.mk' I)
      ⟨inj, QuotientGroup.mk'_surjective _⟩).symm
  obtain ⟨r, bd, cls, rk⟩ := image_rank one sym cov cx lim alpha.unit st room
    (MonoidHom.id V) Function.surjective_id tf nil
  exact ⟨V, T, r, alpha.unit, alpha.inv, st, room _ le_rfl, rfl, sz, c, few, bd, cls, fun S => rk
      S le_top⟩

end BGT
