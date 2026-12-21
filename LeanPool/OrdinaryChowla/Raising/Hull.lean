/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Raising.Inputs

/-! # Shifting and averaging scaled wave words -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Raise

open Levels Entropy.Row

variable {W : Waves} {K : ℝ} {a : Word}

lemma Relative.read_scaled (h : Relative W) (u : ℕ) (ha : W.Scaled K a) :
    W.Scaled K (read u a) := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact ⟨read u x, Waves.hull_map (read u) (continuous_pi fun n => continuous_apply (u + n))
    (by intros; rfl) (fun _ => h.read_mem u) hx, rfl⟩

lemma Relative.plant_scaled (h : Relative W) (u n : ℕ) (ha : W.Scaled K a) :
    W.Scaled K (plant u n a) := by
  obtain ⟨x, hx, rfl⟩ := ha
  have hc : Continuous (plant u n) := by
    refine continuous_pi fun j => ?_
    by_cases hj : u < j ∧ j ≤ u + n
    · simpa only [plant, ite_eq_left hj] using
        (continuous_apply (j - u - 1) : Continuous fun v : Word => v (j - u - 1))
    · simp only [plant, ite_eq_right hj]
      exact continuous_const
  have hl : ∀ (s t : ℝ) (a b : Word),
      plant u n (s • a + t • b) = s • plant u n a + t • plant u n b := by
    intro s t a b
    funext j
    by_cases hj : u < j ∧ j ≤ u + n <;> simp [plant, hj]
  refine ⟨plant u n x, Waves.hull_map _ hc hl (fun _ => h.plant_mem u n) hx, ?_⟩
  funext j
  by_cases hj : u < j ∧ j ≤ u + n <;> simp [plant, hj]

lemma scaled_sum {I : Type*} (s : Finset I) {k : I → ℝ} {f : I → Word}
    (hk : ∀ i ∈ s, 0 ≤ k i) (hf : ∀ i ∈ s, W.Scaled (k i) (f i)) :
    W.Scaled (∑ i ∈ s, k i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Waves.Scaled.zero W 0
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    have hk' : ∀ i ∈ s, 0 ≤ k i := fun i hi => hk i (mem_insert_of_mem hi)
    exact (hf j (mem_insert_self ..)).add
      (ih hk' (fun i hi => hf i (mem_insert_of_mem hi))) (hk j (mem_insert_self ..))
      (sum_nonneg hk')

lemma scaled_average {I : Type*} [Fintype I] {w : I → ℝ} {f : I → Word}
    (hK : 0 ≤ K) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    (hf : ∀ i, W.Scaled K (f i)) :
    W.Scaled K (fun n => cav w (fun i => f i n)) := by
  have hs : W.Scaled (∑ i, w i * K) (∑ i, w i • f i) :=
    scaled_sum univ (fun i _ => mul_nonneg (hw i) hK) (fun i _ => (hf i).scale (w i))
  rw [← sum_mul] at hs
  have he : (fun n => cav w (fun i => f i n)) = ∑ i, w i • f i := by
    funext n
    simp only [cav, Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
  rw [he]
  exact hs.mono (mul_nonneg (sum_nonneg fun i _ => hw i) hK)
    (mul_le_of_le_one_left hK hw1)

/-- Every interval of length `h` beginning at a positive coordinate can be
read from at most two aligned lower blocks. -/
lemma Relative.segment (h : Relative W) {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (ha : W.Aligned l K a) :
    ∃ v : Word, W.Scaled (2 * K) v ∧ ∀ t < l, v t = -a (m + t) := by
  let j := (m - 1) / l
  have h₁ : j * l ≤ m - 1 := Nat.div_mul_le_self _ _
  have h₂ : m - 1 < j * l + l := Nat.lt_div_mul_add hl
  let b := cut (j * l) ((j + 2) * l) a
  have hb : W.Scaled (2 * K) b := by simpa only [Nat.cast_ofNat] using ha.cover j 2
  refine ⟨read m (-b), h.read_scaled _ hb.neg, ?_⟩
  intro t ht
  have hij : j * l < m + t ∧ m + t ≤ (j + 2) * l := by rw [add_mul]; omega
  simp [read, b, cut, hij]

end Chowla.Raise
