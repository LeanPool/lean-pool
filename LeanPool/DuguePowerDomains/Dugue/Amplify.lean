/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Block

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

/-!
# Multiplicative amplification

Each positive test has expectation at most one for the corresponding
alternative (under every shift) and reciprocal expectation strictly less
than one at the target. Multiplication gives exponentially small error.
The final event is finite, even for a countably supported law.
-/

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
open Finset Filter Topology MvPowerSeries

namespace Dugue
namespace Amplify

variable {X I Y : Type} {P : X → ℝ}

/-- Internal component of the Dugué power-domain formalization. -/
structure Test (P : X → ℝ) where
  /-- Positive test function used in the amplification argument. -/
  h : X → ℝ
  pos : ∀ x, 0 < h x
  /-- Uniform acceptance bound for a test. -/
  r : ℝ
  nn : 0 ≤ r
  lt : r < 1
  target : ∀ L : Finset X, ∑ x ∈ L, P x / h x ≤ r

/-- Internal component of the Dugué power-domain formalization. -/
def Test.controls (T : Test P) (Q : X → ℝ) : Prop :=
  ∀ L : Finset X, ∑ x ∈ L, Q x * T.h x ≤ 1

variable (J : Finset (Test P)) {n : ℕ}

/-- Internal component of the Dugué power-domain formalization. -/
def Accept (x : Fin n → X) : Prop := ∀ T ∈ J, 4 ≤ ∏ i, T.h (x i)

/-- Internal component of the Dugué power-domain formalization. -/
def cube (L : Finset X) (n : ℕ) : Finset (Fin n → X) :=
  Fintype.piFinset fun _ => L

/-- Internal component of the Dugué power-domain formalization. -/
def event (L : Finset X) (n : ℕ) : Finset (Fin n → X) :=
  (cube L n).filter (Accept J)

theorem cube_sum (L : Finset X) (f : Fin n → X → ℝ) :
    ∑ x ∈ cube L n, ∏ i, f i (x i) = ∏ i, ∑ x ∈ L, f i x :=
  (prod_univ_sum _ f).symm

theorem alternative {Q : Fin n → X → ℝ} (hQ : ∀ i x, 0 ≤ Q i x)
    {T : Test P} (ht : T ∈ J) (hq : ∀ i, T.controls (Q i)) (L : Finset X) :
    ∑ x ∈ event J L n, ∏ i, Q i (x i) ≤ 1/4 := by
  let g (i : Fin n) (x : X) := Q i x * T.h x
  have hg (i : Fin n) (x : X) : 0 ≤ g i x := mul_nonneg (hQ i x) (T.pos x).le
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), sum_mul]
  calc
    _ ≤ ∑ x ∈ event J L n, ∏ i, g i (x i) := by
      refine sum_le_sum fun x hx => ?_
      simp only [g, prod_mul_distrib]
      exact mul_le_mul_of_nonneg_left ((mem_filter.mp hx).2 T ht)
        (prod_nonneg fun i _ => hQ i _)
    _ ≤ ∑ x ∈ cube L n, ∏ i, g i (x i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
        prod_nonneg fun i _ => hg i _
    _ = ∏ i, ∑ x ∈ L, g i x := cube_sum L g
    _ ≤ ∏ _i : Fin n, (1 : ℝ) :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hg _ _) (fun i _ => hq i L)
    _ = _ := by simp

theorem target (hp : ∀ x, 0 ≤ P x) (L : Finset X) (n : ℕ) :
    (∑ x ∈ L, P x)^n ≤ (∑ x ∈ event J L n, ∏ i, P (x i)) +
      ∑ T ∈ J, 4 * T.r ^ n := by
  let f (T : Test P) (x : X) := P x / T.h x
  have hf (T : Test P) (x : X) : 0 ≤ f T x := div_nonneg (hp _) (T.pos _).le
  have hcube : (∑ x ∈ L, P x)^n = ∑ x ∈ cube L n, ∏ i, P (x i) := by
    simpa using (cube_sum L (fun (_ : Fin n) => P)).symm
  rw [hcube, ← sum_filter_add_sum_filter_not (cube L n) (Accept J)]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ x ∈ cube L n, ∑ T ∈ J, 4 * ∏ i, f T (x i) := by
      rw [sum_filter]
      refine sum_le_sum fun x _ => ?_
      have hn (T : Test P) (_ : T ∈ J) : 0 ≤ 4 * ∏ i, f T (x i) :=
        mul_nonneg (by norm_num) (prod_nonneg fun i _ => hf _ _)
      split_ifs with h
      · exact sum_nonneg hn
      · unfold Accept at h
        push Not at h
        obtain ⟨T, ht, hu⟩ := h
        apply le_trans _ (single_le_sum hn ht)
        simp only [f, prod_div_distrib, ← mul_div_assoc]
        rw [le_div_iff₀ (prod_pos fun i _ => T.pos (x i)), mul_comm (4:ℝ)]
        exact mul_le_mul_of_nonneg_left hu.le (prod_nonneg fun _ _ => hp _)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun T _ => ?_
      rw [← mul_sum]
      have he : ∑ x ∈ cube L n, ∏ i, f T (x i) = (∑ x ∈ L, f T x)^n := by
        simpa using cube_sum L (fun (_ : Fin n) => f T)
      rw [he]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => hf _ _) (T.target L) _) (by norm_num)

theorem amplify (hp : ∀ x, 0 ≤ P x) (hP : HasSum P 1)
    {c : ℝ} (hc : c < 1) :
    ∃ n : ℕ, ∃ B : Finset (Fin n → X),
      c < (∑ x ∈ B, ∏ i, P (x i)) ∧
      ∀ Q : Fin n → X → ℝ, (∀ i x, 0 ≤ Q i x) →
        (∃ T ∈ J, ∀ i, T.controls (Q i)) → ∑ x ∈ B, ∏ i, Q i (x i) ≤ 1/4 := by
  have hlim : Tendsto (fun n : ℕ => ∑ T ∈ J, 4 * T.r ^ n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum J (fun T _ =>
      (tendsto_const_nhds (x := (4:ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one T.nn T.lt))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (sub_pos.mpr hc))).exists
  have h : Tendsto (fun L : Finset X => (∑ x ∈ L, P x)^n) atTop (𝓝 1) := by
    simpa using (show Tendsto (fun L : Finset X => ∑ x ∈ L, P x) atTop (𝓝 1) from hP).pow n
  have he : c + ∑ T ∈ J, 4 * T.r ^ n < 1 := by linarith
  obtain ⟨L, hl⟩ := (h.eventually (lt_mem_nhds he)).exists
  refine ⟨n, event J L n, ?_, ?_⟩
  · exact lt_of_add_lt_add_right (hl.trans_le (target J hp L n))
  · rintro Q hQ ⟨T, ht, hq⟩
    exact alternative J hQ ht hq L

end Amplify
end Dugue
