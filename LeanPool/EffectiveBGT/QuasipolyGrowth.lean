/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyScale
public import LeanPool.EffectiveBGT.QuasipolyGrowthStatement

/-! The growth argument passes from a slow ball to the square of that
ball, then uses the number of left cosets rather than an index in the
whole group. -/

@[expose] public noncomputable section
namespace BGT.Root
open Finset Gap Real
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {R b D u t : ℕ} {d : ℝ}

open Classical in
theorem Few.at_scale (H : Few b D) (s : Alphabet S) (top : gen S = ⊤)
    (lo : b ≤ u) (slow : ((S ^ (5 * t)).card : ℝ) ≤ (↑(2 ^ u : ℕ) : ℝ) * (S ^ t).card)
    (few : 2 ^ (u ^ D) < t) :
    ∃ V : Subgroup G, V.FiniteIndex ∧ Group.IsNilpotent V := by
  have growth : (((S ^ t) ^ 5).card : ℝ) ≤ (↑(2 ^ u : ℕ) : ℝ) * (S ^ t).card := by
    rw [← pow_mul, Nat.mul_comm t 5]
    exact slow
  obtain ⟨X, xs, sz, cover⟩ := Balls.centers (s.power t).unit (s.power t).inv growth
  rw [Nat.floor_natCast] at sz
  have sub : X ⊆ ((S ^ t) ^ 2) ^ 3 := by
    rw [← pow_mul]
    exact xs.trans (pow_subset_pow_right (s.power t).unit (by decide : 4 ≤ 2 * 3))
  have cov : ((S ^ t) ^ 2) ^ 2 ⊆ X * (S ^ t) ^ 2 := by rw [← pow_mul]; exact cover
  obtain ⟨U, ⟨N, _, fi, nil⟩, cost⟩ := H u lo G _ ((s.power t).power 2) ⟨X, sub, sz, cov⟩
  have c : Covers U (gen S) := by
    by_contra nc
    have large := coset_many s U nc (t * 2)
    rw [pow_mul] at large
    exact not_lt_of_ge (show t ≤ t * 2 + 1 by omega) (lt_of_le_of_lt (large.trans cost) few)
  rw [top] at c
  exact ⟨N, (fi.trans c).finiteIndex, nil⟩

open Classical in
theorem Few.growth (H : Few b D) (bp : 4 ≤ b) (dp : 2 ≤ D)
    (s : Alphabet S) (top : gen S = ⊤) (big : 16 ≤ R)
    (bound : d * (16 * b) ≤ (log R) ^ ((1 : ℝ) / D))
    (vol : ((S ^ R).card : ℝ) ≤ (R : ℝ) ^ d * S.card) :
    ∃ V : Subgroup G, V.FiniteIndex ∧ Group.IsNilpotent V := by
  rcases le_or_gt d (1 / 2) with low|high
  · have : Finite G := Balls.small_growth s.unit s.inv top big low vol
    exact ⟨⊥, inferInstance, inferInstance⟩
  obtain ⟨u, lo, price, cap⟩ := growth_parameter bp dp big high bound
  obtain ⟨n, q, np, qp, room, enough, few⟩ := clean_scales big dp (bp.trans lo) price cap
  have v := vol.trans (mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg _))
  obtain ⟨t, nt, slow⟩ := Balls.pigeonhole s.unit (by positivity) np qp room v
  exact H.at_scale s top lo slow (few.trans_le nt)

open Classical in
theorem Few.standard (H : Few (2 ^ 32) D) (dp : 2 ≤ D) : QuasipolyGrowth D := by
  intro G inst dec S one sym top R big vol
  apply H.growth (by decide) dp ⟨one, sym⟩ top big _ vol
  rw [show (16 : ℝ)*↑(2 ^ 32 : ℕ) = 68719476736 by norm_num]
  exact (div_mul_cancel₀ _ (by norm_num : (68719476736 : ℝ) ≠ 0)).le

end BGT.Root

namespace BGT

theorem corollary14Quasipoly : Corollary14Quasipoly := Root.whole_few.standard (by decide)
theorem corollary14Chart : Corollary14Chart := Root.chart_few.standard (by decide)

end BGT
