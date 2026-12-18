/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.CoverEpi

/-!
# Local control of a homotopy by closed dyadic intervals

A Lebesgue number for one track controls the choice of a cover member
on each closed time interval. Compactness of that interval gives a
tube, and finitely many tubes give a common neighbourhood of the
starting parameter. Refinement preserves the chosen cover members.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
namespace WhiteheadDirect

variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem trackCover (U : J → Set Y) (op : ∀ i, IsOpen (U i))
    (cov : ∀ y, ∃ i, y ∈ U i) (H : C(I × X, Y)) (x : X) :
    ∃ (V : Set X) (n : ℕ) (p : ℕ → J), IsOpen V ∧ x ∈ V ∧
      ∀ k : ℕ, k < 2 ^ n → ∀ t : I, (k : ℝ) ≤ (t : ℝ) * (2 : ℝ)^n →
        (t : ℝ) * (2 : ℝ)^n ≤ (k : ℝ) + 1 → ∀ y ∈ V, H (t,y) ∈ U (p k) := by
  let c (i : J) := {t : I | H (t,x) ∈ U i}
  have o (i : J) : IsOpen (c i) :=
    (op i).preimage (H.continuous.comp (continuous_id.prodMk continuous_const))
  have cover : univ ⊆ ⋃ i, c i := fun t _ => mem_iUnion.mpr (cov (H (t,x)))
  obtain ⟨δ,hδ,ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ o cover
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / δ) (show (1 : ℝ) < 2 by norm_num)
  have size := (div_lt_iff₀ hδ).mp hn
  let K (k : ℕ) : Set I := {t | (k : ℝ) ≤ (t : ℝ) * (2 : ℝ)^n ∧
    (t : ℝ) * (2 : ℝ)^n ≤ (k : ℝ) + 1}
  have compact (k : ℕ) : IsCompact (K k) := by
    have hc : Continuous (fun t : I => (t : ℝ) * (2 : ℝ)^n) := by fun_prop
    exact ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)).isCompact
  have within (k : ℕ) : ∃ i, K k ⊆ c i := by
    by_cases h : (K k).Nonempty
    · obtain ⟨s,hs₀,hs₁⟩ := h
      obtain ⟨i,hi⟩ := ball s (mem_univ _)
      refine ⟨i,Subset.trans ?_ hi⟩
      rintro t ⟨ht₀,ht₁⟩
      rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
      constructor <;> apply (mul_lt_mul_iff_left₀ (show 0 < (2 : ℝ)^n by positivity)).mp <;>
        linarith
    · obtain ⟨i,_⟩ := cov (H (0,x))
      exact ⟨i,fun t ht => (h ⟨t,ht⟩).elim⟩
  have tube (k : ℕ) : ∃ (i : J) (W : Set X), IsOpen W ∧ x ∈ W ∧
      ∀ t ∈ K k, ∀ y ∈ W, H (t,y) ∈ U i := by
    obtain ⟨i,hi⟩ := within k
    have sub : K k ×ˢ ({x} : Set X) ⊆ H ⁻¹' U i := by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      obtain rfl : y = x := hy
      exact hi ht
    obtain ⟨A,W,_,ow,ka,xw,inside⟩ := generalized_tube_lemma (compact k)
      isCompact_singleton ((op i).preimage H.continuous) sub
    exact ⟨i,W,ow,xw rfl,fun t ht y hy => inside (a := (t,y)) ⟨ka ht,hy⟩⟩
  choose p W ow xw inside using tube
  refine ⟨⋂ k ∈ Finset.range (2 ^ n), W k,n,p,isOpen_biInter_finset (fun k _ => ow k),
    mem_iInter₂.mpr (fun k _ => xw k),?_⟩
  exact fun k hk t ht₀ ht₁ y hy =>
    inside k t ⟨ht₀,ht₁⟩ y (mem_iInter₂.mp hy k (Finset.mem_range.mpr hk))

theorem trackCover_refine (U : J → Set Y) (H : C(I × X, Y))
    {V : Set X} {n m : ℕ} {p : ℕ → J}
    (hp : ∀ k : ℕ, k < 2 ^ n → ∀ t : I, (k : ℝ) ≤ (t : ℝ) * (2 : ℝ)^n →
      (t : ℝ) * (2 : ℝ)^n ≤ (k : ℝ) + 1 → ∀ y ∈ V, H (t,y) ∈ U (p k))
    (hnm : n ≤ m) :
    ∀ k : ℕ, k < 2 ^ m → ∀ t : I, (k : ℝ) ≤ (t : ℝ) * (2 : ℝ)^m →
      (t : ℝ) * (2 : ℝ)^m ≤ (k : ℝ) + 1 →
        ∀ y ∈ V, H (t,y) ∈ U (p (k / 2 ^ (m - n))) := by
  intro k hk t ht₀ ht₁
  let d : ℕ := 2 ^ (m - n)
  have hd : 0 < d := by unfold d; positivity
  have hm : 2 ^ m = 2 ^ n * d := by rw [← pow_add,Nat.add_sub_of_le hnm]
  have hr : (2 : ℝ)^m = (2 : ℝ)^n * d := by exact_mod_cast hm
  have pos : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [hr,← mul_assoc] at ht₀ ht₁
  refine hp (k / d) ((Nat.div_lt_iff_lt_mul hd).mpr (hm ▸ hk)) t ?_ ?_
  · apply (mul_le_mul_iff_left₀ pos).mp
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self k d) ht₀
  · apply (mul_le_mul_iff_left₀ pos).mp
    have upper : k + 1 ≤ (k / d + 1) * d := by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ k hd
    exact le_trans ht₁ (by exact_mod_cast upper)

end WhiteheadDirect
