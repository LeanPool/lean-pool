/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# The Euler characteristic of a compact convex set cut into convex pieces

If a nonempty compact convex set in a finite-dimensional real normed space is partitioned into
finitely many relatively open convex pieces, then the sum of `(-1) ^ dim` over the pieces is `1`.

The proof is by induction on the dimension. All the pieces are cut by the hyperplanes `h = t`
parallel to a fixed one. The induction hypothesis gives the sum for each section, and the sum for
the set is read off from the jumps of these functions of `t`.

## Main definitions

* `EulerRelation.IsConvexPiece`: a relatively open convex set with a given space of directions.

## Main statements

* `EulerRelation.sum_neg_one_pow_finrank_eq_one`: the sum over the pieces is `1`.
-/

@[expose] public section

open Finset

namespace EulerRelation

/-! ### Jumps of integer-valued functions on the line -/

/-- The jumps `g x - g (x + 0)` of a function on the line have the sum `e`: on every
finite set that is large enough, the differences `g x - g (x + δ)` sum to `e` for all small
`δ > 0`. -/
def HasJumpSum (g : ℝ → ℤ) (e : ℤ) : Prop :=
  ∃ T₀ : Finset ℝ, ∀ T, T₀ ⊆ T → ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
    ∑ x ∈ T, (g x - g (x + δ)) = e

theorem HasJumpSum.unique {g : ℝ → ℤ} {e e' : ℤ} (h : HasJumpSum g e) (h' : HasJumpSum g e') :
    e = e' := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT'⟩ := h'
  obtain ⟨d, hd, h1⟩ := hT (T ∪ T') subset_union_left
  obtain ⟨d', hd', h2⟩ := hT' (T ∪ T') subset_union_right
  have h3 : 0 < min d d' / 2 := by positivity
  have h4 : min d d' / 2 < min d d' := half_lt_self (by positivity)
  rw [← h1 _ h3 (h4.trans_le (min_le_left _ _)), h2 _ h3 (h4.trans_le (min_le_right _ _))]

theorem HasJumpSum.sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℤ} {e : ι → ℤ}
    (h : ∀ j ∈ s, HasJumpSum (g j) (e j)) : HasJumpSum (fun t ↦ ∑ j ∈ s, g j t) (∑ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, fun T _ ↦ ⟨1, one_pos, by simp⟩⟩
  | insert j s hj ih =>
    obtain ⟨T, hT⟩ := h j (mem_insert_self j s)
    obtain ⟨T', hT'⟩ := ih fun i hi ↦ h i (mem_insert_of_mem hi)
    refine ⟨T ∪ T', fun R hR ↦ ?_⟩
    obtain ⟨d, hd, h1⟩ := hT R (subset_union_left.trans hR)
    obtain ⟨d', hd', h2⟩ := hT' R (subset_union_right.trans hR)
    refine ⟨min d d', by positivity, fun δ h0 h3 ↦ ?_⟩
    rw [sum_insert hj, ← h1 δ h0 (h3.trans_le (min_le_left _ _)),
      ← h2 δ h0 (h3.trans_le (min_le_right _ _)), ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [sum_insert hj]
    ring

theorem exists_forall_add_lt (T : Finset ℝ) (p : ℝ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ x ∈ T, x < p → x + δ < p := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert y T _ ih =>
    obtain ⟨d, hd, h⟩ := ih
    by_cases hy : y < p
    · refine ⟨min d (p - y), lt_min hd (sub_pos.2 hy), fun δ h0 h1 x hx hxp ↦ ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · linarith [h1.trans_le (min_le_right _ _)]
      · exact h δ h0 (h1.trans_le (min_le_left _ _)) x hx hxp
    · refine ⟨d, hd, fun δ h0 h1 x hx hxp ↦ ?_⟩
      rcases mem_insert.1 hx with rfl | hx
      · exact absurd hxp hy
      · exact h δ h0 h1 x hx hxp

open Classical in
theorem hasJumpSum_point (p : ℝ) (e : ℤ) : HasJumpSum (fun t ↦ if t = p then e else 0) e := by
  refine ⟨{p}, fun T hT ↦ ?_⟩
  obtain ⟨d, hd, h⟩ := exists_forall_add_lt T p
  refine ⟨d, hd, fun δ h0 h1 ↦ ?_⟩
  rw [sum_congr rfl (g := fun x ↦ if x = p then e else 0) fun x hx ↦ ?_]
  · rw [sum_ite_eq' T p, ite_eq_left (hT (mem_singleton_self p))]
  · have : x + δ ≠ p := fun h2 ↦ (h δ h0 h1 x hx (by linarith)).ne h2
    simp [this]

open Classical in
theorem hasJumpSum_Ioo {a b : ℝ} (hab : a < b) (e : ℤ) :
    HasJumpSum (fun t ↦ if a < t ∧ t < b then -e else 0) e := by
  refine ⟨{a}, fun T hT ↦ ?_⟩
  obtain ⟨d, hd, h⟩ := exists_forall_add_lt T a
  obtain ⟨d', hd', h'⟩ := exists_forall_add_lt T b
  refine ⟨min d d', by positivity, fun δ h0 h1 ↦ ?_⟩
  rw [sum_congr rfl (g := fun x ↦ if x = a then e else 0) fun x hx ↦ ?_]
  · rw [sum_ite_eq' T a, ite_eq_left (hT (mem_singleton_self a))]
  · have k1 := h δ h0 (h1.trans_le (min_le_left _ _)) x hx
    have k2 := h' δ h0 (h1.trans_le (min_le_right _ _)) x hx
    dsimp only
    rcases lt_trichotomy x a with hx | rfl | hx
    · rw [ite_eq_right fun h ↦ hx.not_gt h.1, ite_eq_right fun h ↦ (k1 hx).not_gt h.1,
        ite_eq_right hx.ne, sub_self]
    · rw [ite_eq_right fun h ↦ h.1.false, ite_eq_left ⟨by linarith, k2 hab⟩, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hx.ne']
      by_cases hb : x < b
      · rw [ite_eq_left ⟨hx, hb⟩, ite_eq_left ⟨by linarith, k2 hb⟩, sub_self]
      · rw [ite_eq_right fun h ↦ hb h.2, ite_eq_right fun h ↦ hb (by linarith [h.2]), sub_self]

open Classical in
theorem hasJumpSum_Icc {a b : ℝ} (hab : a ≤ b) :
    HasJumpSum (fun t ↦ if a ≤ t ∧ t ≤ b then 1 else 0) 1 := by
  refine ⟨{b}, fun T hT ↦ ?_⟩
  obtain ⟨d, hd, h⟩ := exists_forall_add_lt T a
  obtain ⟨d', hd', h'⟩ := exists_forall_add_lt T b
  refine ⟨min d d', by positivity, fun δ h0 h1 ↦ ?_⟩
  rw [sum_congr rfl (g := fun x ↦ if x = b then 1 else 0) fun x hx ↦ ?_]
  · rw [sum_ite_eq' T b, ite_eq_left (hT (mem_singleton_self b))]
  · have k1 := h δ h0 (h1.trans_le (min_le_left _ _)) x hx
    have k2 := h' δ h0 (h1.trans_le (min_le_right _ _)) x hx
    dsimp only
    rcases lt_trichotomy x b with hx | rfl | hx
    · rw [ite_eq_right hx.ne]
      by_cases ha : a ≤ x
      · rw [ite_eq_left ⟨ha, hx.le⟩, ite_eq_left ⟨by linarith, (k2 hx).le⟩, sub_self]
      · rw [ite_eq_right fun h ↦ ha h.1,
          ite_eq_right fun h ↦ (k1 (not_le.1 ha)).not_ge h.1, sub_self]
    · rw [ite_eq_left ⟨hab, le_rfl⟩,
        ite_eq_right fun h ↦ by linarith [h.2], ite_eq_left rfl, sub_zero]
    · rw [ite_eq_right fun h ↦ hx.not_ge h.2,
        ite_eq_right fun h ↦ by linarith [h.2], ite_eq_right hx.ne', sub_self]

/-! ### Relatively open convex pieces and their hyperplane sections -/

section Pieces

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A nonempty convex set `C` that is contained in a translate of the subspace `W` and is open in
the directions of `W`. -/
structure IsConvexPiece (C : Set V) (W : Submodule ℝ V) : Prop where
  nonempty : C.Nonempty
  convex : Convex ℝ C
  sub_mem : ∀ x ∈ C, ∀ y ∈ C, x - y ∈ W
  move : ∀ x ∈ C, ∀ w ∈ W, ∃ ε > 0, ∀ s : ℝ, |s| < ε → x + s • w ∈ C

theorem IsConvexPiece.slice {C : Set V} {W : Submodule ℝ V} (hC : IsConvexPiece C W) (h : V →ₗ[ℝ] ℝ)
    {t : ℝ} (ht : ∃ x ∈ C, h x = t) : IsConvexPiece (C ∩ {x | h x = t}) (W ⊓ LinearMap.ker h) where
  nonempty := ht
  convex := hC.convex.inter (convex_hyperplane h.isLinear t)
  sub_mem x hx y hy := ⟨hC.sub_mem x hx.1 y hy.1, by
    have h1 : h x = t := hx.2
    have h2 : h y = t := hy.2
    simp [h1, h2]⟩
  move x hx w hw := by
    obtain ⟨ε, h0, hε⟩ := hC.move x hx.1 w hw.1
    refine ⟨ε, h0, fun s hs ↦ ⟨hε s hs, ?_⟩⟩
    have h1 : h x = t := hx.2
    have h2 : h w = 0 := hw.2
    simp [h1, h2]

/-- A linear form that is bounded and not constant on a convex piece takes an open interval of
values. -/
theorem IsConvexPiece.image {C : Set V} {W : Submodule ℝ V} (hC : IsConvexPiece C W) (h : V →ₗ[ℝ] ℝ)
    (hW : ∃ w ∈ W, h w ≠ 0) (hb : BddBelow (h '' C)) (hB : BddAbove (h '' C)) :
    ∃ a b : ℝ, a < b ∧ ∀ t, (∃ x ∈ C, h x = t) ↔ a < t ∧ t < b := by
  obtain ⟨w, hw, hw0⟩ := hW
  -- the value may be changed a little both ways
  have key : ∀ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, h y < h x ∧ h x < h z := by
    intro x hx
    obtain ⟨ε, h0, hε⟩ := hC.move x hx w hw
    have p1 := hε (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have p2 := hε (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    have e1 : h (x + (ε / 2) • w) = h x + ε / 2 * h w := by simp
    have e2 : h (x + (-(ε / 2)) • w) = h x - ε / 2 * h w := by simp [sub_eq_add_neg]
    rcases lt_or_gt_of_ne hw0 with hn | hp
    · have : ε / 2 * h w < 0 := mul_neg_of_pos_of_neg (by positivity) hn
      exact ⟨_, p1, _, p2, by linarith, by linarith⟩
    · have : 0 < ε / 2 * h w := by positivity
      exact ⟨_, p2, _, p1, by linarith, by linarith⟩
  have hI : (h '' C).OrdConnected := (hC.convex.linear_image h).ordConnected
  have low : ∀ x ∈ C, sInf (h '' C) < h x := fun x hx ↦ by
    obtain ⟨y, hy, -, -, h1, -⟩ := key x hx
    exact (csInf_le hb ⟨y, hy, rfl⟩).trans_lt h1
  have high : ∀ x ∈ C, h x < sSup (h '' C) := fun x hx ↦ by
    obtain ⟨-, -, z, hz, -, h1⟩ := key x hx
    exact h1.trans_le (le_csSup hB ⟨z, hz, rfl⟩)
  obtain ⟨x₀, hx₀⟩ := hC.nonempty
  refine ⟨sInf (h '' C), sSup (h '' C), (low x₀ hx₀).trans (high x₀ hx₀), fun t ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨low x hx, high x hx⟩
  · rintro ⟨h1, h2⟩
    have hne : (h '' C).Nonempty := ⟨_, x₀, hx₀, rfl⟩
    obtain ⟨u, hu, hu'⟩ := exists_lt_of_csInf_lt hne h1
    obtain ⟨v, hv, hv'⟩ := exists_lt_of_lt_csSup hne h2
    exact hI.out hu hv ⟨hu'.le, hv'.le⟩

theorem finrank_inf_ker [FiniteDimensional ℝ V] (W : Submodule ℝ V) (h : V →ₗ[ℝ] ℝ)
    (hW : ∃ w ∈ W, h w ≠ 0) :
    Module.finrank ℝ ↥(W ⊓ LinearMap.ker h) + 1 = Module.finrank ℝ W := by
  obtain ⟨w, hw, hw0⟩ := hW
  have h1 := LinearMap.finrank_range_add_finrank_ker (h.domRestrict W)
  have h2 : LinearMap.range (h.domRestrict W) = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective fun h3 ↦ hw0 ?_)
    simpa using LinearMap.congr_fun h3 ⟨w, hw⟩
  have h3 : LinearMap.ker (h.domRestrict W) =
      Submodule.comap W.subtype (W ⊓ LinearMap.ker h) := by
    ext x; simp
  rw [h2, finrank_top, Module.finrank_self, h3,
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at h1
  lia

end Pieces

section Compact

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If a nonempty compact convex set is partitioned into finitely many relatively open convex
pieces, the sum of `(-1) ^ dim` over the pieces is `1`. -/
theorem sum_neg_one_pow_finrank_eq_one [FiniteDimensional ℝ V] {ι : Type*} (n : ℕ) :
    ∀ (U : Submodule ℝ V), Module.finrank ℝ U = n →
    ∀ K : Set V, IsCompact K → Convex ℝ K → K.Nonempty → (∀ x ∈ K, ∀ y ∈ K, x - y ∈ U) →
    ∀ (s : Finset ι) (C : ι → Set V) (W : ι → Submodule ℝ V), (∀ j ∈ s, IsConvexPiece (C j) (W j)) →
    (∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ C i, x ∈ C j → i = j) → (∀ x, x ∈ K ↔ ∃ j ∈ s, x ∈ C j) →
    ∑ j ∈ s, (-1 : ℤ) ^ Module.finrank ℝ (W j) = 1 := by
  classical
  induction n with
  | zero =>
    intro U hU K _ _ ⟨x, hx⟩ hKU s C W hC hd hK
    have hU0 : U = ⊥ := Submodule.finrank_eq_zero.1 hU
    obtain ⟨j, hj, hxj⟩ := (hK x).1 hx
    have hs : s = {j} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi ↦ ?_⟩
      obtain ⟨y, hy⟩ := (hC i hi).nonempty
      have h1 := hKU y ((hK y).2 ⟨i, hi, hy⟩) x hx
      rw [hU0, Submodule.mem_bot, sub_eq_zero] at h1
      exact hd i hi j hj x (h1 ▸ hy) hxj
    have hW : W j = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun w hw ↦ ?_
      obtain ⟨ε, h0, hε⟩ := (hC j hj).move x hxj w hw
      have h1 := hKU _ ((hK _).2 ⟨j, hj, hε (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)⟩)
        x hx
      rw [hU0, Submodule.mem_bot, add_sub_cancel_left, smul_eq_zero] at h1
      exact h1.resolve_left (by positivity)
    rw [hs, sum_singleton, hW, finrank_bot, pow_zero]
  | succ n ih =>
    intro U hU K hKc hKv hKn hKU s C W hC hd hK
    -- a linear form that is not constant
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ U, u ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot (by
      rintro rfl; simp at hU)
    obtain ⟨h, hhu⟩ : ∃ h : V →ₗ[ℝ] ℝ, h u ≠ 0 := by
      by_contra! h1
      exact hu0 ((Module.forall_dual_apply_eq_zero_iff ℝ u).1 h1)
    have hU' : Module.finrank ℝ ↥(U ⊓ LinearMap.ker h) = n := by
      have := finrank_inf_ker U h ⟨u, hu, hhu⟩
      lia
    have hcont : Continuous h := h.continuous_of_finiteDimensional
    obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hKn hcont.continuousOn
    obtain ⟨x₁, hx₁, hmax⟩ := hKc.exists_isMaxOn hKn hcont.continuousOn
    have hsub : ∀ j ∈ s, ∀ x ∈ C j, x ∈ K := fun j hj x hx ↦ (hK x).2 ⟨j, hj, hx⟩
    -- the pieces met by the hyperplane `h = t`
    have hsec : ∀ t : ℝ, ∑ j ∈ s, (if ∃ x ∈ C j, h x = t then
        (-1 : ℤ) ^ Module.finrank ℝ ↥(W j ⊓ LinearMap.ker h) else 0) =
        if h x₀ ≤ t ∧ t ≤ h x₁ then 1 else 0 := by
      intro t
      rw [← sum_filter]
      split_ifs with ht
      · obtain ⟨y, hy, hyt⟩ : t ∈ h '' K :=
          (hKv.linear_image h).ordConnected.out ⟨x₀, hx₀, rfl⟩ ⟨x₁, hx₁, rfl⟩ ht
        refine ih (U ⊓ LinearMap.ker h) hU' (K ∩ {x | h x = t})
          (hKc.inter_right (isClosed_eq hcont continuous_const))
          (hKv.inter (convex_hyperplane h.isLinear t)) ⟨y, hy, hyt⟩ ?_ _
          (fun j ↦ C j ∩ {x | h x = t}) _ ?_ ?_ ?_
        · rintro a ⟨ha, ha'⟩ c ⟨hc, hc'⟩
          refine ⟨hKU a ha c hc, ?_⟩
          have h1 : h a = t := ha'
          have h2 : h c = t := hc'
          simp [h1, h2]
        · intro j hj
          exact (hC j (mem_filter.1 hj).1).slice h (mem_filter.1 hj).2
        · intro i hi j hj x hx hx'
          exact hd i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 x hx.1 hx'.1
        · intro x
          constructor
          · rintro ⟨hx, hx'⟩
            obtain ⟨j, hj, hxj⟩ := (hK x).1 hx
            exact ⟨j, mem_filter.2 ⟨hj, x, hxj, hx'⟩, hxj, hx'⟩
          · rintro ⟨j, hj, hxj, hx'⟩
            exact ⟨hsub j (mem_filter.1 hj).1 x hxj, hx'⟩
      · rw [filter_eq_empty_iff.2, sum_empty]
        rintro j hj ⟨x, hx, rfl⟩
        exact ht ⟨hmin (hsub j hj x hx), hmax (hsub j hj x hx)⟩
    -- the jumps of both sides
    have h1 : HasJumpSum (fun t ↦ ∑ j ∈ s, (if ∃ x ∈ C j, h x = t then
        (-1 : ℤ) ^ Module.finrank ℝ ↥(W j ⊓ LinearMap.ker h) else 0))
        (∑ j ∈ s, (-1 : ℤ) ^ Module.finrank ℝ (W j)) := by
      refine HasJumpSum.sum s fun j hj ↦ ?_
      by_cases hW : ∃ w ∈ W j, h w ≠ 0
      · obtain ⟨a, b, hab, hi⟩ := (hC j hj).image h hW
          ⟨h x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin (hsub j hj x hx)⟩
          ⟨h x₁, by rintro _ ⟨x, hx, rfl⟩; exact hmax (hsub j hj x hx)⟩
        simp only [hi]
        have e : (-1 : ℤ) ^ Module.finrank ℝ ↥(W j ⊓ LinearMap.ker h) =
            -(-1 : ℤ) ^ Module.finrank ℝ (W j) := by
          rw [← finrank_inf_ker (W j) h hW, pow_succ]; ring
        rw [e]
        exact hasJumpSum_Ioo hab _
      · push Not at hW
        obtain ⟨x, hx⟩ := (hC j hj).nonempty
        have e : W j ⊓ LinearMap.ker h = W j := inf_eq_left.2 fun w hw ↦ hW w hw
        have hi : ∀ t, (∃ y ∈ C j, h y = t) ↔ t = h x := by
          refine fun t ↦ ⟨?_, fun ht ↦ ⟨x, hx, ht.symm⟩⟩
          rintro ⟨y, hy, rfl⟩
          have := hW _ ((hC j hj).sub_mem y hy x hx)
          rwa [map_sub, sub_eq_zero] at this
        simp only [hi]
        rw [e]
        exact hasJumpSum_point _ _
    simp only [hsec] at h1
    exact h1.unique (hasJumpSum_Icc (hmin hx₁))

end Compact

end EulerRelation
