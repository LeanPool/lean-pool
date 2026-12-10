/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.Orbit
public import LeanPool.SharpSingularity.NearDual.NearReduce

/-!
# Long deviations in degree three, case 1: per-support bounds

When many support sites are untouched or doubly hit, Lemma 4.1 (`orbit_estimate`) bounds each
component sum of the per-support quantities `W2`, `W1` of `NearReduce`. The `r`-component of a
kernel word vanishes off `Z`, so the `p`-component support contains `J ∪ H`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix

variable {n : ℕ}

theorem filter_wsupp_eq_iff {p : ℕ} [NeZero p] (Sp : Finset (Fin n)) :
    (univ.filter fun zp : Fin n → ZMod p => wsupp zp = Sp) =
      univ.filter fun zp : Fin n → ZMod p => ∀ i, zp i ≠ 0 ↔ i ∈ Sp := by
  refine filter_congr fun zp _ => ?_
  constructor
  · rintro rfl i; simp [wsupp]
  · intro h; ext i; simp [wsupp, h i]

theorem jSet_union_hSet_subset_of {A : Matrix (Fin n) (Fin n) ℤ} {S Sp U : Finset (Fin n)}
    (hU : U ⊆ zSet A S) (hSp : S \ U ⊆ Sp) : jSet A S ∪ hSet A S ⊆ Sp := by
  intro j hj
  refine hSp (mem_sdiff.mpr ⟨?_, fun hjU => ?_⟩)
  · rcases mem_union.mp hj with h | h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  · have hz := (mem_filter.mp (hU hjU)).2
    rcases mem_union.mp hj with h | h
    · have := (mem_filter.mp h).2; omega
    · have := (mem_filter.mp h).2; omega

/-- **Case 1, two primes.** -/
theorem W2_case1_le {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) {p r : ℕ} [Fact p.Prime]
    [NeZero r] (α : ZMod p) (hα : α ≠ 0) (f : (Fin n → ZMod p) → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) (hperm : ∀ π : Equiv.Perm (Fin n), ∀ x, f (x ∘ π) = f x)
    (S : Finset (Fin n)) (hs : 6 * S.card ≤ n) (hps : p ≤ S.card) :
    W2 A r α f S ≤ 64 ^ S.card * ((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) / 2) *
      ((kerOn A (zSet A S) p * kerOn A (zSet A S) r : ℕ) : ℝ) := by
  set X : ℝ := 16 ^ S.card * ((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) / 2) *
    kerOn A (zSet A S) p with hX
  have hX0 : 0 ≤ X := by positivity
  have hinner : ∀ zr ∈ univ.filter (fun zr : Fin n → ZMod r =>
      wsupp zr ⊆ S ∧ A.map (Int.cast : ℤ → ZMod r) *ᵥ zr = 0),
      ∑ Sp ∈ S.powerset.filter (fun Sp => S \ wsupp zr ⊆ Sp),
        ‖∑ zp ∈ univ.filter (fun zp : Fin n → ZMod p => wsupp zp = Sp),
          fhat p f (α • (A.map (Int.cast : ℤ → ZMod p) *ᵥ zp))‖ ≤ 2 ^ S.card * X := by
    intro zr hzr
    obtain ⟨hzS, hker⟩ := (mem_filter.mp hzr).2
    have hU := wsupp_subset_zSet hA hzS hker
    calc _ ≤ ∑ _Sp ∈ S.powerset.filter (fun Sp => S \ wsupp zr ⊆ Sp), X := by
          refine sum_le_sum fun Sp hSp => ?_
          obtain ⟨hSpS, hSpU⟩ := mem_filter.mp hSp
          rw [filter_wsupp_eq_iff]
          exact orbit_estimate hA S Sp hs hps (mem_powerset.mp hSpS)
            (jSet_union_hSet_subset_of hU hSpU) f hf0 hf1 hperm α hα
      _ = ((S.powerset.filter (fun Sp => S \ wsupp zr ⊆ Sp)).card : ℝ) * X := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ S.card * X := by
          refine mul_le_mul_of_nonneg_right ?_ hX0
          have := card_le_card (filter_subset (fun Sp => S \ wsupp zr ⊆ Sp) S.powerset)
          rw [card_powerset] at this
          exact_mod_cast this
  unfold W2
  calc _ ≤ ∑ _zr ∈ univ.filter (fun zr : Fin n → ZMod r =>
          wsupp zr ⊆ S ∧ A.map (Int.cast : ℤ → ZMod r) *ᵥ zr = 0), 2 ^ S.card * X :=
        sum_le_sum hinner
    _ = (kerOn A (zSet A S) r : ℝ) * (2 ^ S.card * X) := by
        rw [sum_const, nsmul_eq_mul, card_ker_subset_eq hA S r]
    _ ≤ _ := by
        rw [hX]
        push_cast
        have h64 : (2 : ℝ) ^ S.card * 16 ^ S.card ≤ 64 ^ S.card := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have h0 : 0 ≤ ((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) / 2) *
            ((kerOn A (zSet A S) p : ℝ) * kerOn A (zSet A S) r) := by positivity
        calc (kerOn A (zSet A S) r : ℝ) * (2 ^ S.card * (16 ^ S.card *
              ((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) / 2) * kerOn A (zSet A S) p))
            = (2 ^ S.card * 16 ^ S.card) * (((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) / 2) *
                ((kerOn A (zSet A S) p : ℝ) * kerOn A (zSet A S) r)) := by ring
          _ ≤ 64 ^ S.card * (((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) / 2) *
                ((kerOn A (zSet A S) p : ℝ) * kerOn A (zSet A S) r)) :=
              mul_le_mul_of_nonneg_right h64 h0
          _ = _ := by ring

/-- **Case 1, one prime.** -/
theorem W1_case1_le {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsDeg3 A) {p : ℕ} [Fact p.Prime]
    (f : (Fin n → ZMod p) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hperm : ∀ π : Equiv.Perm (Fin n), ∀ x, f (x ∘ π) = f x)
    (S : Finset (Fin n)) (hs : 6 * S.card ≤ n) (hps : p ≤ S.card) :
    W1 A f S ≤ 16 ^ S.card * ((6 * S.card : ℝ) / n) ^ ((mHCnt A S : ℝ) / 2) *
      kerOn A (zSet A S) p := by
  have hJH : jSet A S ∪ hSet A S ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have h := orbit_estimate hA S S hs hps subset_rfl hJH f hf0 hf1 hperm 1 one_ne_zero
  unfold W1
  rw [filter_wsupp_eq_iff]
  simpa only [one_smul] using h

end SharpSingularity
