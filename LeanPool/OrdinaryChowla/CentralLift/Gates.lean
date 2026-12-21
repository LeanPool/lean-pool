/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Failures
public import LeanPool.OrdinaryChowla.CentralLift.Starts

/-! # Simultaneous transport and regularity over all radii -/

@[expose] public section

namespace Chowla.CentralLift

open Finset Chowla.Clusters Chowla.Lift
noncomputable section

variable {α ι : Type*} {F : System α ι} {E G : Edges α} {σ θ ξ : ℝ} {r i : ℕ}

/-- The terminal radius bounds every constant used through a lifting round. -/
structure Sized (F : System α ι) (σ θ : ℝ) : Prop where
  ready : F.Ready F.initial σ θ
  packing : (F.packConst (F.radii F.initial 11) : ℝ) ≤ F.N ^ ((9 : ℝ) / 10)
  movement : 2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) ≤ F.N ^ ((9 : ℝ) / 10)

theorem Sized.pack_error (h : Sized F σ θ) :
    (F.packConst (F.radii F.initial 11) : ℝ) * F.N ^ ((2 : ℝ) / 100) ≤ F.weak * F.N := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.packing (Real.rpow_nonneg hp.le _)).trans
  unfold System.weak Frame.weak
  rw [← Real.rpow_add hp, show F.pos.N ^ ((-1 : ℝ) / 10000) * F.N =
    F.N ^ ((-1 : ℝ) / 10000 + 1) by rw [Real.rpow_add hp, Real.rpow_one]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

theorem Sized.movement_error (h : Sized F σ θ) :
    2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) * F.N ^ ((105 : ℝ) / 100) ≤
      F.weak * F.N ^ 2 := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.movement (Real.rpow_nonneg hp.le _)).trans
  unfold System.weak Frame.weak
  rw [← Real.rpow_add hp, show F.pos.N ^ ((-1 : ℝ) / 10000) * F.N ^ 2 =
    F.N ^ ((-1 : ℝ) / 10000 + 2) by rw [Real.rpow_add hp, Real.rpow_two]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem Sized.cover (h : Sized F σ θ) (hi : i ≤ 11) :
    ∃ K bad, F.Covers (F.radii F.initial i) F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular (F.radii F.initial i) F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst (F.radii F.initial 11) : ℝ) *
        Fintype.card α * F.N ^ ((2 : ℝ) / 100) := by
  classical
  have hc := h.ready.nonneg.trans (F.radii_ge h.ready.nonneg i)
  have hs := F.small_mono (F.le_grow (hc.trans (F.le_outer hc))) (h.ready.small hi)
  have hle : (F.packConst (F.radii F.initial i) : ℝ) ≤ (F.packConst (F.radii F.initial 11) : ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left _
      (width_mono (mul_le_mul_of_nonneg_left (F.outer_mono
        (F.radii_mono h.ready.nonneg hi)) (by norm_num))))
  have hk := (hle.trans h.packing).trans (Real.rpow_le_rpow_of_exponent_le h.ready.hN
    (by norm_num : (9 : ℝ) / 10 ≤ 98 / 100))
  obtain ⟨K, bad, hK, hb, hr, hsize, he⟩ := F.covering_power hc hs h.ready.hN hk
    h.ready.width_threshold
  exact ⟨K, bad, hK, hb, hr, hsize, he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) (Real.rpow_nonneg h.ready.pos.le _))⟩

omit [DecidableEq α] in
theorem Sized.exceptions (h : Sized F σ θ) (hr : r ∈ F.P) (hi : i ≤ 11) :
    ((F.exceptional (F.outer (F.radii F.initial i)) r F.cutoff).card : ℝ) ≤
      2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) *
        Fintype.card α * F.N ^ ((105 : ℝ) / 100) := by
  classical
  have hc := h.ready.nonneg.trans (F.radii_ge h.ready.nonneg i)
  have hs := F.small_mono (F.le_grow (hc.trans (F.le_outer hc))) (h.ready.small hi)
  have hle := F.outer_mono (F.radii_mono h.ready.nonneg hi)
  have hm : F.moveConst (F.outer (F.radii F.initial i)) ≤
      F.moveConst (F.outer (F.radii F.initial 11)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (width_mono
      (mul_le_mul_of_nonneg_left hle (by norm_num))))
      (Nat.add_le_add (Nat.pow_le_pow_left (width_mono hle) _)
        (Nat.pow_le_pow_left (width_mono hle) _))
  apply (F.exceptional_power hr hs).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.ready.pos.le _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num)

omit [DecidableEq α] in
theorem Sized.exception_sum (h : Sized F σ θ) (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∑ r ∈ F.P, ((F.exceptional (F.outer (F.radii F.initial i)) r F.cutoff).card : ℝ) ≤
      ξ * Fintype.card α * F.N ^ 3 := by
  classical
  calc
    _ ≤ ∑ _ ∈ F.P, (ξ * F.N ^ 2 * Fintype.card α) := by
      refine sum_le_sum fun r hr => (h.exceptions hr (show i ≤ 11 by omega)).trans ?_
      rw [mul_right_comm _ (Fintype.card α : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (h.movement_error.trans (mul_le_mul_of_nonneg_right hξ (sq_nonneg _))) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; unfold System.N System.P Frame.N; ring

omit [DecidableEq α] in
theorem Sized.regular_set (h : Sized F σ θ) :
    ∃ B : ℕ → Finset α,
      (∀ r, ∀ x ∉ B r, F.Regular (F.radii F.initial 11) F.threshold (x, r)) ∧
      ∑ r ∈ F.P, ((B r).card : ℝ) ≤ F.weak * Fintype.card α * F.N := by
  classical
  obtain ⟨_, bad, _, _, hr, _, hb⟩ := h.cover (i := 11) le_rfl
  let B := fun r => univ.filter fun x => (x, r) ∈ bad
  refine ⟨B, fun r x hx => hr _ (fun hz => hx (mem_filter.mpr ⟨mem_univ _, hz⟩)), ?_⟩
  have hle : ∑ r ∈ F.P, (B r).card ≤ bad.card := by
    calc
      _ ≤ ∑ r ∈ F.P, (bad.filter (fun z => z.2 = r)).card := by
        refine sum_le_sum fun r _ => card_le_card_of_injOn (fun x => (x, r)) ?_ ?_
        · exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
        · exact (Prod.mk_left_injective r).injOn
      _ ≤ _ := by
        rw [sum_card_fiberwise_eq_card_filter _ _ Prod.snd]
        exact card_filter_le _ _
  have hle' : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ bad.card := by exact_mod_cast hle
  apply (hle'.trans hb).trans
  rw [mul_right_comm _ (Fintype.card α : ℝ), mul_right_comm F.weak]
  exact mul_le_mul_of_nonneg_right h.pack_error (Nat.cast_nonneg _)

theorem Sized.one_gate (h : Sized F σ θ) (he : F.Respects E)
    (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ E' ≤ remove E (D r), ∀ V, F.Gate E E' V r ξ (F.radii F.initial i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 4 * ξ * Fintype.card α * F.N ^ 3 := by
  obtain ⟨K, _, hc, _, _, hk, _⟩ := h.cover (i := i) (by omega)
  let A := fun r => F.exceptional (F.outer (F.radii F.initial i)) r F.cutoff
  let B := failed E F.P K ξ
  refine ⟨fun r => A r ∪ B r, ?_, ?_⟩
  · intro r E' hle V
    refine ⟨K, hc, ?_⟩
    intro x y p q _ _ hp
    obtain ⟨hpq, hn, _⟩ := mem_remove.mp (hle x y hp)
    exact ⟨hpq, fun h => hn (mem_union_left _ h),
      useful_of_not_failed (F.labelling he) hpq (fun h => hn (mem_union_right _ h))⟩
  calc
    _ ≤ ∑ r ∈ F.P, (((A r).card : ℝ) + (B r).card) :=
      sum_le_sum fun r _ => by exact_mod_cast card_union_le (A r) (B r)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add (h.exception_sum hi hξ)
        (failed_count (F.labelling he) (h.ready.weak_pos.le.trans hξ) K hk)).trans
        (le_of_eq (by unfold System.N System.P Frame.N; ring))

theorem Sized.all_gates (h : Sized F σ θ) (he : F.Respects E) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ i ≤ 10, ∀ E' ≤ remove E (D r), ∀ V, F.Gate E E' V r ξ (F.radii F.initial i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 44 * ξ * Fintype.card α * F.N ^ 3 := by
  choose D hg hs using fun i : Fin 11 => h.one_gate he (i := i.val) (by omega) hξ
  let T := fun r => univ.biUnion (fun i => D i r)
  refine ⟨T, ?_, ?_⟩
  · intro r i hi E' he'
    let j : Fin 11 := ⟨i, by omega⟩
    apply hg j r
    rintro x y ⟨p, q⟩ hp
    obtain ⟨h1, h2, h3⟩ := mem_remove.mp (he' x y hp)
    have sub : D j r ⊆ T r := subset_biUnion_of_mem (fun k => D k r) (mem_univ j)
    exact mem_remove.mpr ⟨h1, fun h => h2 (sub h), fun h => h3 (sub h)⟩
  calc
    _ ≤ ∑ i : Fin 11, ∑ r ∈ F.P, ((D i r).card : ℝ) :=
      sum_biUnion_card F.P univ (fun r i => D i r)
    _ ≤ ∑ _ : Fin 11, 4 * ξ * Fintype.card α * F.N ^ 3 := sum_le_sum fun i _ => hs i
    _ = _ := by simp; ring

end
end Chowla.CentralLift
