/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Tilt
import Mathlib.Tactic.FieldSimp

/-! # Bounding the tilted weights by a product of local roots -/

public section

namespace LiebAll.Cycles.Mesh

open Bands Finset

variable {n l k r i j : ℕ} {β q N : ℝ}

theorem exists_mesh (l : ℕ) (hr : 0 < r) (F : ℕ → ℝ) :
    ∃ f : ℕ → ℝ, (∀ i < l, ∃ j < r, i*r < (j+1)*l ∧ f i = F j) ∧
      ∀ i < l, ∀ j < r, i*r < (j+1)*l → f i ≤ F j := by
  let s (i : ℕ) := (range r).filter (fun j => i*r < (j+1)*l)
  have hs (i : ℕ) (hi : i < l) : (s i).Nonempty := by
    refine ⟨r-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    rw [Nat.sub_add_cancel hr, Nat.mul_comm r]
    exact Nat.mul_lt_mul_of_pos_right hi hr
  refine ⟨fun i => if hi : i < l then (s i).inf' (hs i hi) F else 0,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,h⟩ := exists_mem_eq_inf' (hs i hi) F
    obtain ⟨hj₁,hj₂⟩ := mem_filter.mp hj
    exact ⟨j,mem_range.mp hj₁,hj₂,by dsimp only; rw [dite_eq_left hi,h]⟩
  intro i hi j hj hij
  dsimp only
  rw [dite_eq_left hi]
  exact inf'_le _ (mem_filter.mpr ⟨mem_range.mpr hj,hij⟩)

/-- The linear contribution to the coefficient bound at order N. -/
@[expose] noncomputable def linearRate (N : ℝ) := 225/(16*N)

/-- The pairing contribution to the coefficient bound, capped before normalization by the order and
slope. -/
@[expose] noncomputable def pairRate (β N q : ℝ) (r j : ℕ) :=
  min (q*(j+1)/r + 2/N) (3/20) / (4*β^2*N)

private theorem pair_fraction (hn : 961 ≤ n) (hN : 0 < N) (hNn : N ≤ n)
    (hq : (l : ℝ) ≤ q * n) (hr : 0 < r) (hij : i * r < (j + 1) * l) (hk : 2 * k ≤ i) :
    (pairFactor (n/2) k)^2 * 4 / ((i+2:ℝ)*n) ≤ min (q*(j+1)/r + 2/N) (3/20) := by
  have hp : (0:ℝ) < n := hN.trans_le hNn
  have hi : (i:ℝ)*r < (j+1:ℝ)*l := by exact_mod_cast hij
  refine le_min ?_ ?_
  · have h₁ : (i:ℝ)/n ≤ q*(j+1)/r := by
      rw [div_le_div_iff₀ hp (Nat.cast_pos.mpr hr)]
      linarith only [hi,mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (j+1:ℝ))]
    have h₂ : (2:ℝ)/n ≤ 2/N := by gcongr
    apply le_trans _ (add_le_add h₁ h₂)
    rw [← add_div]
    field_simp
    linarith only [pair_le_local (by omega : 0 < n/2) hk]
  rw [div_le_iff₀ (by positivity)]
  linarith only [pair_le_global (by omega : 480 ≤ n/2) (by omega : 2*(n/2) ≤ n) hk]

theorem pairRate_ge (hn : 961 ≤ n) (hN : 0 < N) (hNn : N ≤ n)
    (hq : (l : ℝ) ≤ q * n) (hr : 0 < r) (hij : i * r < (j + 1) * l) (hk : 2 * k ≤ i)
    (hβ : 0 < β) :
    (pairFactor (n/2) k)^2 / ((i+2:ℝ)*β^2*(n:ℝ)^2) ≤ pairRate β N q r j := by
  have hp : (0:ℝ) < n := hN.trans_le hNn
  have ht := pair_fraction hn hN hNn hq hr hij hk
  have hpos := le_trans (by positivity : (0:ℝ) ≤ (pairFactor (n/2) k)^2 * 4 / ((i+2:ℝ)*n)) ht
  apply le_trans _ (div_le_div₀ hpos ht (by positivity)
    (show 4*β^2*N ≤ 4*β^2*(n:ℝ) by gcongr))
  exact le_of_eq (by field_simp)

private theorem linearRate_ge (hN : 0 < N) (hNn : N ≤ n) (i : ℕ) :
    ((i+1:ℝ)/(i+2)) * (225/(16*n:ℝ)) ≤ linearRate N := by
  have hp : (0:ℝ) < n := hN.trans_le hNn
  apply (mul_le_of_le_one_left (by positivity)
    ((div_le_one (by positivity : 0 < (i+2:ℝ))).mpr (by linarith : (i+1:ℝ) ≤ i+2))).trans
  unfold linearRate
  gcongr

private theorem tilted_le_prod (hn : 961 ≤ n) (hN : 0 < N) (hNn : N ≤ n)
    (hβ : 0 < β) (f : ℕ → ℝ) (hf : ∀ i < l, 0 ≤ f i)
    (hs : ∀ i, i + 2 ≤ l → ∀ k, 2 * k ≤ i →
      linearRate N * f i + (pairFactor (n / 2) k) ^ 2 / ((i + 2 : ℝ) * β ^ 2 * (n : ℝ) ^ 2) ≤ f i *
        f (i + 1))
    (z : ℕ) (hz : z ≤ l) (k : ℕ) :
    tilted n z k β ≤ ∏ i ∈ range z, f i := by
  have hp (z : ℕ) (hz : z ≤ l) : 0 ≤ ∏ i ∈ range z, f i :=
    prod_nonneg fun i hi => hf i ((mem_range.mp hi).trans_le hz)
  induction z using Nat.twoStepInduction generalizing k with
  | zero =>
    cases k with
    | zero => simp [tilted, normalized, derangementCount_zero_zero]
    | succ k => rw [tilted_impossible (by omega)]; exact hp _ hz
  | one =>
    cases k with
    | zero =>
      apply le_trans _ (hp _ hz)
      simp [tilted,normalized,derangementCount_succ_zero]
    | succ k => rw [tilted_impossible (by omega)]; exact hp _ hz
  | more i ih₀ ih₁ =>
    cases k with
    | zero =>
      apply le_trans _ (hp _ hz)
      simp [tilted,normalized,derangementCount_succ_zero]
    | succ k =>
      by_cases hk : 2*k ≤ i
      · rw [tilted_step (by omega : 2 ≤ n) hβ]
        apply le_trans (add_le_add (mul_le_mul (linearRate_ge hN hNn i)
          (ih₁ (by omega) _) (tilted_nonneg ..) (by unfold linearRate; positivity))
          (mul_le_mul_of_nonneg_left (ih₀ (by omega) _) (by positivity)))
        rw [prod_range_succ f (i+1), prod_range_succ f i, mul_assoc _ (f i) (f (i+1))]
        apply le_trans _ (mul_le_mul_of_nonneg_left (hs i hz k hk) (hp i (by omega)))
        exact le_of_eq (by ring)
      rw [tilted_impossible (by omega)]
      exact hp _ hz

theorem tilted_product (hn : 961 ≤ n) (hN : 0 < N) (hNn : N ≤ n)
    (hq : (l : ℝ) ≤ q * n) (hr : 0 < r) (hβ : 0 < β)
    (F : ℕ → ℝ) (hf : ∀ j < r, 0 ≤ F j)
    (hstep : ∀ j < r, linearRate N * F j + pairRate β N q r j ≤ (F j) ^ 2)
    (k : ℕ) :
    (tilted n l k β)^r ≤ (∏ j ∈ range r, F j)^l := by
  obtain ⟨f,hf₁,hf₂⟩ := exists_mesh l hr F
  have hpos (i : ℕ) (hi : i < l) : 0 ≤ f i := by
    obtain ⟨j,hj,_,he⟩ := hf₁ i hi
    exact he.symm ▸ hf j hj
  apply le_trans _ (compare f F hr hpos hf₂)
  apply pow_le_pow_left₀ (tilted_nonneg ..)
  apply tilted_le_prod hn hN hNn hβ f hpos _ l le_rfl k
  intro i hi c hc
  have hm : f i ≤ f (i+1) := by
    obtain ⟨j,hj,hij,he⟩ := hf₁ (i+1) (by omega)
    rw [he]
    exact hf₂ i (by omega) j hj ((Nat.mul_le_mul_right _ (Nat.le_succ i)).trans_lt hij)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (hpos i (by omega)))
  obtain ⟨j,hj,hij,he⟩ := hf₁ i (by omega)
  rw [he, ← sq]
  exact le_trans (add_le_add le_rfl (pairRate_ge hn hN hNn hq hr hij hc hβ)) (hstep j hj)

end LiebAll.Cycles.Mesh
