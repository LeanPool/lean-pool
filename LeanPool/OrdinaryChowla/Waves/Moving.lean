/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.System
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging over the start of a block -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

variable {W : Waves} {H X : ℕ} {a : Word}

private theorem scaled_sum {ι : Type*} (s : Finset ι) (F : ι → Word)
    (h : ∀ i ∈ s, F i ∈ W.atoms) : W.Scaled s.card (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Waves.Scaled.zero W 0)
  | @insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, Nat.cast_succ, add_comm (s.card : ℝ)]
    exact (Waves.Scaled.atom (h x (mem_insert_self ..))).add
      (ih fun i hi => h _ (mem_insert_of_mem hi)) zero_le_one (Nat.cast_nonneg _)

/-- Sum of the words planted on the selected translated intervals. -/
def bunch (S : Finset ℕ) (H : ℕ) (w : ℕ → Word) : Word :=
  ∑ x ∈ S, plant x H (w x)

theorem bunch_apply (S : Finset ℕ) (H : ℕ) (w : ℕ → Word) (n : ℕ) :
    bunch S H w n = ∑ x ∈ S, plant x H (w x) n := by
  simp [bunch, Finset.sum_apply]

/-- At most 2H starts can affect an aligned H-block. -/
theorem aligned_bunch (S : Finset ℕ) (H : ℕ) (w : ℕ → Word)
    (hw : ∀ x ∈ S, plant x H (w x) ∈ W.atoms) :
    W.Aligned H (2 * (H : ℝ)) (bunch S H w) where
  nonneg := by positivity
  at_zero := by simp [bunch_apply, plant]
  read i := by
    let T := S ∩ Ico (i * H - H) ((i + 1) * H)
    have hT : T.card ≤ 2 * H := by
      apply (card_le_card (inter_subset_right (s₁ := S) (s₂ := Ico (i * H - H)
        ((i + 1) * H)))).trans
      rw [Nat.card_Ico, Nat.add_mul, one_mul]
      omega
    have hsub : T ⊆ S := inter_subset_left
    have he : cut (i * H) ((i + 1) * H) (bunch S H w) =
        cut (i * H) ((i + 1) * H) (bunch T H w) := by
      funext n
      unfold cut
      split
      · rename_i hn
        rw [bunch_apply, bunch_apply]
        symm
        refine sum_subset hsub fun x hx hx' => ?_
        simp only [T, mem_inter, hx, true_and, mem_Ico] at hx'
        exact ite_eq_right (by omega : ¬ (x < n ∧ n ≤ x + H))
      rfl
    rw [he]
    exact ((scaled_sum T (fun x => plant x H (w x))
      (fun x hx => hw x (hsub hx))).restrict _ _).mono (by positivity) (by exact_mod_cast hT)

/-- The arithmetic weight m is a sum of terminal interval cutoffs. -/
def timesIndex (N : ℕ) (a : Word) : Word := ∑ k ∈ range N, cut k N a

theorem timesIndex_apply {n N : ℕ} (hn : n ≤ N) (a : Word) :
    timesIndex N a n = n * a n := by
  rw [timesIndex, Finset.sum_apply]
  simp only [cut, hn, and_true, ← sum_filter]
  have hf : (range N).filter (fun k => k < n) = range n := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [hf, sum_const, card_range, nsmul_eq_mul]

theorem timesIndex_zero {n N : ℕ} (hn : N < n) (a : Word) :
    timesIndex N a n = 0 := by
  simp [timesIndex, Finset.sum_apply, cut, not_le.mpr hn]

theorem aligned_timesIndex (N : ℕ) {K : ℝ} (h : W.Aligned H K a) :
    W.Aligned H (N * K) (timesIndex N a) := by
  simpa only [timesIndex, sum_const, card_range, nsmul_eq_mul] using
    (Waves.Aligned.sum (range N) (w := fun _ => K) (v := fun k => cut k N a)
      (fun k _ => h.cut_mem k _))

theorem ip_timesIndex (N : ℕ) (f a : Word) : ip f (timesIndex N a) =
    ∑ n ∈ Ioc 0 N, f n * conj (a n) := by
  rw [ip, tsum_eq_sum (s := Ioc 0 N)]
  · apply sum_congr rfl
    intro n hn
    obtain ⟨hn, hN⟩ := mem_Ioc.mp hn
    rw [timesIndex_apply hN, map_mul, map_natCast]
    have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  intro n hn
  by_cases h : n = 0
  · simp [h]
  rw [mem_Ioc] at hn
  simp [timesIndex_zero (by omega : N < n)]

theorem ip_bunch {N : ℕ} (S : Finset ℕ) (H : ℕ) (w : ℕ → Word)
    (hs : ∀ x ∈ S, x + H ≤ N) (f : Word) :
    ip f (timesIndex N (bunch S H w)) =
      ∑ x ∈ S, ∑ i : Fin H, f (x + i.val + 1) * conj (w x i.val) := by
  simp only [ip_timesIndex, bunch_apply, map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_subset (show Ioc x (x + H) ⊆ Ioc 0 N from Ioc_subset_Ioc (Nat.zero_le x) (hs x hx))]
  · symm
    refine sum_bij (fun i _ => x + i.val + 1) ?_ ?_ ?_ ?_
    · intro i _
      rw [mem_Ioc]
      omega
    · intro i _ j _ hij
      exact Fin.ext (by omega)
    · intro n hn
      rw [mem_Ioc] at hn
      exact ⟨⟨n - x - 1, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro i _
      simp [plant, show x + i.val + 1 ≤ x + H by omega, show x + i.val + 1 - x - 1 = i.val by omega]
  · intro n _ hn
    rw [mem_Ioc] at hn
    simp [plant, hn]

theorem moving_to_best (S : Finset ℕ) (hX : H ≤ X) (hH : 0 < H)
    (hs : ∀ x ∈ S, X ≤ x ∧ x < 2 * X + 1)
    (w : ℕ → Word) (hw : ∀ x ∈ S, plant x H (w x) ∈ W.atoms) (f : Word) :
    (∑ x ∈ S, ∑ i : Fin H, f (x + i.val + 1) * conj (w x i.val)).re ≤
      6 * (X : ℝ) * H * best W f (3 * X / 2) H 1 := by
  let a := timesIndex (3 * X) (bunch S H w)
  have ha : W.Aligned H (↑(3 * X : ℕ) * (2 * (H : ℝ))) a :=
    aligned_timesIndex _ (aligned_bunch _ _ _ hw)
  have hwin : InWindow (3 * (X : ℝ) / 2) 1 a := by
    intro n hn
    have hN : n ≤ 3 * X := le_of_not_gt fun h => hn (timesIndex_zero h _)
    have hlow : X < n := by
      by_contra! h
      apply hn
      rw [show a = timesIndex (3 * X) (bunch S H w) from rfl, timesIndex_apply hN, bunch_apply]
      refine mul_eq_zero_of_right _ ?_
      apply sum_eq_zero
      intro x hx
      have := (hs x hx).1
      exact ite_eq_right (by omega : ¬ (x < n ∧ n ≤ x + H))
    rw [Real.rpow_one]
    have h1 : (X : ℝ) < n := by exact_mod_cast hlow
    have h2 : (n : ℝ) ≤ 3 * X := by exact_mod_cast hN
    constructor <;> linarith
  have h := ip_le_cost_mul_best (f := f) hH hwin ha
  dsimp [a] at h
  rw [ip_bunch _ _ _ (fun x hx => by have := hs x hx; omega)] at h
  push_cast at h
  linarith only [h]

end Chowla.Wave
