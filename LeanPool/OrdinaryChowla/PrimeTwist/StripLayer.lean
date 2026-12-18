/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.StripBudget

/-!
# A layer of consecutive coefficients

An arbitrarily large upper coefficient can be replaced by the center
of an additive bin. The normalized error depends only on that width and
the chosen normal. No bound on the lower coefficient is needed.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {J : ℕ} {X U A : ι → ℝ}
  {S T : Finset ι} {E : Edges ι} {W L v : α → ℝ} {a R K Y Q D b Δ : ℝ}

/-- A valid lifted representative of the edge displacement. -/
def EdgeLift (W : α → ℝ) (K Δ : ℝ) (v : α → ℝ) : Prop :=
  (∀ t, |v t| ≤ K) ∧ (∀ t, ∃ m : ℤ, v t + W t * Δ = (m : ℝ))

/-- A test of two consecutive real coefficients. The upper coefficient
moves by at most D across an edge. The lower one then transforms by a
linear function of the displacement up to error D. -/
structure LayerTest (W L : α → ℝ) (K R D Δ b x y : ℝ) : Prop where
  move : |x - y| ≤ D
  large : 128 * (R + 1) * D ≤ |x| ∨ ∃ t, 128 * (R + 1) * D ≤ |L t|
  edge : ∃ v, EdgeLift W K Δ v ∧ |b + y * Δ - ∑ t, L t * v t| ≤ D

theorem exists_strip_normal (a : ℝ) (L : α → ℝ) {M : ℝ} (hM : 0 < M)
    (hl : M ≤ |a| ∨ ∃ t, M ≤ |L t|) :
    ∃ s : ℝ, M ≤ s ∧ StripNormal (a / s) (fun t => L t / s) := by
  let F := insert |a| (univ.image fun t => |L t|)
  have ha : |a| ∈ F := mem_insert_self _ _
  have hv : ∀ t, |L t| ∈ F := fun t =>
    mem_insert_of_mem (mem_image_of_mem _ (mem_univ t))
  let s := F.max' ⟨_, ha⟩
  have hmax : ∀ x ∈ F, x ≤ s := fun x hx => le_max' _ _ hx
  have hs : M ≤ s := hl.elim (fun h => h.trans (hmax _ ha))
    (fun ⟨t, ht⟩ => ht.trans (hmax _ (hv t)))
  have hs₀ := hM.trans_le hs
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hs₀]
    exact (div_le_one hs₀).mpr (hmax _ ha)
  · intro t
    rw [abs_div, abs_of_pos hs₀]
    exact (div_le_one hs₀).mpr (hmax _ (hv t))
  · have sm : s ∈ F := max'_mem _ _
    rcases mem_insert.mp sm with h | h
    · left
      rw [abs_div, abs_of_pos hs₀, ← h, div_self hs₀.ne']
      norm_num
    · obtain ⟨t, _, ht⟩ := mem_image.mp h
      refine Or.inr ⟨t, ?_⟩
      rw [abs_div, abs_of_pos hs₀, ht, div_self hs₀.ne', mul_one]
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]

theorem LayerTest.normal {x y : ℝ} (he : LayerTest W L K R D Δ b x y)
    (hD : 0 < D) (hR : 0 ≤ R) (ha : |x - a| ≤ D) :
    ∃ s : ℝ, 96 * (R + 1) * D ≤ s ∧ StripNormal (a / s) (fun t => L t / s) := by
  refine exists_strip_normal _ _ (by positivity) ?_
  have hh : 96 * (R + 1) * D + D ≤ 128 * (R + 1) * D := by nlinarith
  rcases he.large with hx | ⟨t, ht⟩
  · left
    have hm : |x| ≤ |x - a| + |a| := by simpa using abs_add_le (x - a) a
    linarith
  · exact Or.inr ⟨t, by linarith⟩

theorem LayerTest.strip {x y s u w : ℝ} (he : LayerTest W L K R D Δ (u - w) x y)
    (hs : 0 < s) (hΔ : |Δ| ≤ 1) (ha : |x - a| ≤ D) :
    InStrip (a / s) (fun t => L t / s) W K (3 * D / s) (u / s - w / s) Δ := by
  obtain ⟨v, ⟨hv, hm⟩, h⟩ := he.edge
  refine ⟨v, hv, hm, ?_⟩
  have hya : |a - y| ≤ 2 * D :=
    (show |a - y| ≤ |a - x| + |x - y| by
      simpa using abs_add_le (a - x) (x - y)).trans (by rw [abs_sub_comm a]; linarith [he.move])
  have hid :
      u / s - w / s + a / s * Δ - ∑ t, L t / s * v t =
        ((u - w + y * Δ - ∑ t, L t * v t) + (a - y) * Δ) / s := by
    simp_rw [div_mul_eq_mul_div, ← sum_div]
    ring
  rw [hid, abs_div, abs_of_pos hs]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hs.le
  rw [abs_mul]
  linarith [(mul_le_of_le_one_right (abs_nonneg (a - y)) hΔ).trans hya]

theorem StripBudget.layer_bin (h : StripBudget W Y Q K R J)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hD : 0 < D)
    (ha : ∀ i ∈ S, |A i - a| ≤ D)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q⦄, (p, q) ∈ E i j →
      LayerTest W L K R D (delta Y X i j p q) (U i - U j) (A i) (A j)) :
    ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      stripCost Q J * ((S.card : ℝ) + T.card) := by
  by_cases hn : ∃ i ∈ S, ∃ j ∈ T, (E i j).Nonempty
  · obtain ⟨i, hi, j, hj, ⟨p, q⟩, hpq⟩ := hn
    obtain ⟨s, hs, hs'⟩ :=
      (he i hi j hj hpq).normal hD h.R_nonneg (ha i hi)
    have hR := h.R_nonneg
    have hs₀ : 0 < s := lt_of_lt_of_le (by positivity) hs
    have hτ : R * (3 * D / s) ≤ 1 / 32 := by
      rw [← mul_div_assoc, div_le_iff₀ hs₀]
      nlinarith
    refine h.charge (b := fun i => U i / s) (c := fun j => U j / s) hp hτ hs' ?_
    exact fun x hx y hy _ _ hxy =>
      (he x hx y hy hxy).strip hs₀ ((delta_small hp hxy).trans (by norm_num)) (ha x hx)
  · have hzero : ∑ i ∈ S, ∑ j ∈ T, (E i j).card = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => card_eq_zero.mpr ?_
      exact not_nonempty_iff_eq_empty.mp (fun hE => hn ⟨i, hi, j, hj, hE⟩)
    rw [hzero, Nat.cast_zero, zero_div]
    exact mul_nonneg (stripCost_nonneg _ _) (by positivity)

end Chowla.PrimeTwist.Spectrum
