/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Transfer
public import LeanPool.OrdinaryChowla.Extract.Atoms
public import LeanPool.OrdinaryChowla.Extract.Energy
public import LeanPool.OrdinaryChowla.Extract.Swap
public import LeanPool.OrdinaryChowla.Waves.System
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The direct estimate for integer waves and local rows -/

@[expose] public section

/-! ## Closed mixtures of interval detectors

The bound on the pairing supplied by a direct estimate is affine in
the Gowers power. Its sublevel set in the test variable is closed and
convex in the topology of pointwise convergence.
-/

section

open OAI.Erdos3
open Chowla.Extract Chowla.Reverse
open scoped BigOperators

namespace Chowla.Direct

variable {s M : ℕ} {δ τ : ℝ} {F U : ℤ → ℂ} {S : Set (ℤ → ℂ)}

theorem continuous_correlation (Q : Finset ℤ) (F : ℤ → ℂ) :
    Continuous (finiteCorrelation Q F) := by
  unfold finiteCorrelation
  simp only [Finset.expect_eq_sum_div_card]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  exact continuous_const.mul (continuous_apply x).star

theorem correlation_linear_right (Q : Finset ℤ) (F U V : ℤ → ℂ) (a b : ℝ) :
    finiteCorrelation Q F (a • U + b • V) =
      a • finiteCorrelation Q F U + b • finiteCorrelation Q F V := by
  simp only [finiteCorrelation, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.star_def,
    map_add, map_mul, Complex.conj_ofReal, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro _ _
  ring

/-- The same affine inequality passes to an arbitrary closed mixture. -/
theorem detects_hull (hτ : 0 ≤ τ)
    (hS : ∀ V ∈ S, Detects s M δ τ F V) (hU : U ∈ closedConvexHull ℝ S) :
    Detects s M δ τ F U := by
  let α := τ ^ (2 ^ s)
  let R := α * δ + finiteSupportGowersNorm s (window M) F ^ (2 ^ s)
  let C := {W : ℤ → ℂ | α * ‖finiteCorrelation (window M) F W‖ ≤ R}
  have hc : IsClosed C :=
    isClosed_le (continuous_const.mul (continuous_correlation (window M) F).norm) continuous_const
  have hv : Convex ℝ C := by
    intro V hV W hW a b ha hb hab
    change α * ‖finiteCorrelation (window M) F V‖ ≤ R at hV
    change α * ‖finiteCorrelation (window M) F W‖ ≤ R at hW
    change α * ‖finiteCorrelation (window M) F (a • V + b • W)‖ ≤ R
    rw [correlation_linear_right]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hτ _)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hV ha, mul_le_mul_of_nonneg_left hW hb,
      congrArg (fun t : ℝ => t * R) hab]
  exact closedConvexHull_min (show S ⊆ C from fun V hV => hS V hV) hv hc hU

/-- Only equality on the tested window is needed. This accommodates a
short final progression, padded by a zero-extended first input. -/
theorem detects_of_direct_hull (hs : 0 < s) (hM : 0 < M) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hF : ∀ x ∈ window M, ‖F x‖ ≤ 1)
    (hS : ∀ V ∈ S, ∀ x ∈ window M, ‖V x‖ ≤ 1)
    (hd : ∀ V ∈ S, δ ≤ ‖finiteCorrelation (window M) F V‖ →
      τ ≤ finiteSupportGowersNorm s (window M) F)
    (hU : ∃ V ∈ closedConvexHull ℝ S, ∀ x ∈ window M, F x ≠ 0 → V x = U x) :
    Detects s M δ τ F U := by
  obtain ⟨V, hV, he⟩ := hU
  have heq : finiteCorrelation (window M) F V = finiteCorrelation (window M) F U := by
    apply Finset.expect_congr rfl
    intro x hx
    by_cases h : F x = 0
    · simp [h]
    · rw [he x hx h]
  have hh := detects_hull hτ
    (fun W hW => detects_of_direct hs hM hδ hτ hF (hS W hW) (hd W hW)) hV
  unfold Detects at hh ⊢
  rwa [← heq]

end Chowla.Direct

end

/-! ## From a mean of local words to the Gowers powers on rows -/

section

open Finset OAI.Erdos3
open Chowla.Extract Chowla.Reverse
open scoped BigOperators

namespace Chowla.Direct

variable {s N M P j : ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ} {δ τ : ℝ} {T : Finset ℕ}

theorem window_expect (K : ℕ) (F : ℤ → ℂ) :
    (𝔼 x ∈ window K, F x) = 𝔼 y ∈ range K, F (y : ℤ) := by
  have he : window K = (range K).image (fun y : ℕ => (y : ℤ)) := by
    ext x
    rw [mem_Ico, mem_image]
    constructor
    · intro h
      exact ⟨x.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg h.1⟩
    · rintro ⟨y, hy, rfl⟩
      have := mem_range.mp hy
      omega
  rw [he, expect_image (show Set.InjOn (fun y : ℕ => (y : ℤ)) (range K) from
    fun _ _ _ _ h => Int.ofNat_injective h)]

/-- Exact normalization of the padded row expansion. -/
theorem split_correlation (hB : Supported N B) (hj : 0 < j) (hcover : N ≤ j * M)
    (U : ℤ → ℂ) :
    finiteCorrelation (window N) B U =
      ((j : ℂ) * M / N) * (𝔼 b ∈ range j, finiteCorrelation (window M)
        (fun y => B ((b : ℤ) + j * y)) (fun y => U ((b : ℤ) + j * y))) := by
  let F (x : ℕ) := B x * star (U x)
  have hF (x : ℕ) (hx : N ≤ x) : F x = 0 := by
    have hn : (x : ℤ) ∉ window N := fun h => by
      have := (mem_Ico.mp h).2
      omega
    rw [show F x = B x * star (U x) from rfl, hB x hn, zero_mul]
  rw [finiteCorrelation, window_expect, split_starts hj hcover F hF]
  refine congrArg (_ * ·) (expect_congr rfl fun b _ => ?_)
  rw [finiteCorrelation, window_expect]
  simp only [F, Nat.cast_add, Nat.cast_mul]

/-- A detector on each row yields a large mean of the row powers.
The padded length M need only cover every row and overcount the full
interval by a factor of at most two. -/
theorem rows_of_detects (hB : Supported N B) (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N)
    (hτ : 0 ≤ τ)
    (hd : ∀ j ∈ T, ∀ b ∈ range j, Detects s M δ τ
      (fun y => B ((b : ℤ) + j * y)) (fun y => C j ((b : ℤ) + j * y)))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  let α := τ ^ (2 ^ s)
  have hα : 0 ≤ α := pow_nonneg hτ _
  have hu (j) (h : j ∈ T) :
      α * ‖finiteCorrelation (window N) B (C j)‖ ≤
      2 * (α * δ + 𝔼 b ∈ range j, rowNorm s M B j b ^ (2 ^ s)) := by
    obtain ⟨hpos, hlo, hhi⟩ := hj j h
    have hfac : ‖(j : ℂ) * M / N‖ ≤ 2 := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
        div_le_iff₀ (Nat.cast_pos.mpr hN)]
      exact_mod_cast hhi
    rw [split_correlation hB hpos hlo, norm_mul, mul_left_comm]
    apply mul_le_mul hfac _ (by positivity) (by norm_num)
    apply (mul_le_mul_of_nonneg_left (RCLike.norm_expect_le (K := ℂ)) hα).trans
    have hdj := hd j h
    unfold Detects at hdj
    have hr := expect_le_expect hdj
    rw [← mul_expect, expect_add_distrib, expect_const
      (show (range j).Nonempty from ⟨0, mem_range.mpr hpos⟩)] at hr
    exact hr
  rw [mean_corr] at hc
  have hmean := mul_le_mul_of_nonneg_left (hc.trans (RCLike.norm_expect_le (K := ℂ))) hα
  rw [mul_expect] at hmean
  have hh := hmean.trans (expect_le_expect hu)
  rw [← mul_expect, expect_add_distrib, expect_const hT] at hh
  change α * δ ≤ 𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b ^ (2 ^ s)
  linarith only [hh]

/-- Transfer from closed mixtures of local words. A witness may be
chosen separately on each progression and only needs to agree where
the row of B is nonzero. -/
theorem rows_of_direct_hull {S : Set (ℤ → ℂ)}
    (hs : 0 < s) (hP : 0 < P) (hM : 0 < M) (hN : N = P * M)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, P ≤ j ∧ j < 2 * P)
    (hB : Supported N B) (hBu : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hS : ∀ V ∈ S, ∀ x ∈ window M, ‖V x‖ ≤ 1)
    (hd : ∀ V ∈ S, ∀ F : ℤ → ℂ, (∀ x ∈ window M, ‖F x‖ ≤ 1) →
      δ ≤ ‖finiteCorrelation (window M) F V‖ →
      τ ≤ finiteSupportGowersNorm s (window M) F)
    (hC : ∀ j ∈ T, ∀ b ∈ range j, ∃ V ∈ closedConvexHull ℝ S, ∀ x ∈ window M,
      B ((b : ℤ) + j * x) ≠ 0 → V x = C j ((b : ℤ) + j * x))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  have hj' (j) (h : j ∈ T) : 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N := by
    obtain ⟨hlo, hhi⟩ := hj j h
    rw [hN, ← mul_assoc]
    exact ⟨hP.trans_le hlo, Nat.mul_le_mul_right M hlo, Nat.mul_le_mul_right M hhi.le⟩
  refine rows_of_detects hB (hN.symm ▸ Nat.mul_pos hP hM) hT hj' hτ ?_ hc
  intro j h b hb
  exact detects_of_direct_hull hs hM hδ hτ (fun _ _ => hBu _) hS
    (fun V hV => hd V hV _ (fun _ _ => hBu _)) (hC j h b hb)

end Chowla.Direct

end

open Finset OAI.Erdos3
open Chowla.Reverse Chowla.Extract
open scoped BigOperators

namespace Chowla.Direct

/-- Any order-connected cut has a half-open representation on a given
finite window, including the case of empty intersection. -/
theorem cut_on_window (M : ℕ) (I : Set ℤ) (hI : I.OrdConnected) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧ ∀ x ∈ window M,
      x ∈ I ↔ x ∈ Ico (a : ℤ) (b : ℤ) := by
  classical
  let S := (window M).filter fun x => x ∈ I
  by_cases hs : S.Nonempty
  · have hmin := mem_filter.mp (S.min'_mem hs)
    have hmax := mem_filter.mp (S.max'_mem hs)
    have hm := mem_Ico.mp hmin.1
    have hn := mem_Ico.mp hmax.1
    have hlo := S.min'_le _ (S.max'_mem hs)
    refine ⟨(S.min' hs).toNat, (S.max' hs).toNat + 1, by omega, by omega, ?_⟩
    intro x hx
    rw [mem_Ico]
    constructor
    · intro hi
      have h : x ∈ S := mem_filter.mpr ⟨hx, hi⟩
      have := S.min'_le _ h
      have := S.le_max' _ h
      omega
    · intro h
      exact hI.out hmin.2 hmax.2 (Set.mem_Icc.mpr (by omega))
  · refine ⟨0, 0, le_rfl, Nat.zero_le _, ?_⟩
    intro x hx
    have hn : x ∉ I := fun hi => hs ⟨x, mem_filter.mpr ⟨hx, hi⟩⟩
    simp [hn]

/-- Every phased interval piece inherits the direct estimate from the
uncut cyclic tests. -/
theorem exists_source_direct (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ A : Wave.Source, (∀ u ∈ A.tests, CyclicWitness d c p u) →
      ∀ M : ℕ, 0 < M → Extract.Direct A.integer (d + 1) M
        (Real.exp (-p)) (Real.exp (-((p + C) ^ C))) := by
  classical
  obtain ⟨C, hC, hdet⟩ := exists_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp A hA M hM F U hF hU hc
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨u, hu, z, hz, I, hI, he⟩ := hU
  obtain ⟨a, b, hab, hb, hmem⟩ := cut_on_window M I hI
  let V (x : ℤ) := u x * finiteIndicator (Ico (a : ℤ) (b : ℤ)) x
  have heq : finiteCorrelation (window M) F U = star z * finiteCorrelation (window M) F V := by
    rw [finiteCorrelation, finiteCorrelation, mul_expect]
    apply expect_congr rfl
    intro x hx
    rw [he, hmem x hx]
    unfold V finiteIndicator
    by_cases h : x ∈ Ico (a : ℤ) (b : ℤ)
    · rw [ite_eq_left h, ite_eq_left h, mul_one, star_mul]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, star_zero, mul_zero, mul_zero]
  rw [heq, norm_mul, norm_star, hz, one_mul] at hc
  exact hdet p hp u (hA u hu) M a b hab hb F hF hc

/-- The same local input to the short-grid method also yields long
row powers directly in the regime N = P M. -/
theorem rows_of_hasRows {W : Raise.IntegerWaves} {s M P N : ℕ} {T : Finset ℕ}
    {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ} {δ τ : ℝ}
    (hC : HasRows W N T C)
    (hs : 0 < s) (hP : 0 < P) (hM : 0 < M) (hN : N = P * M)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, P ≤ j ∧ j < 2 * P)
    (hB : Supported N B) (hBu : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Extract.Direct W s M δ τ)
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  have hj' (j) (h : j ∈ T) : 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N := by
    obtain ⟨hlo, hhi⟩ := hj j h
    rw [hN, ← mul_assoc]
    exact ⟨hP.trans_le hlo, Nat.mul_le_mul_right M hlo, Nat.mul_le_mul_right M hhi.le⟩
  refine rows_of_detects hB (hN.symm ▸ Nat.mul_pos hP hM) hT hj' hτ.le ?_ hc
  intro j h b _
  have he (U : ℤ → ℂ) : Extract.slice j 1 b U = fun y => U ((b : ℤ) + j * y) := by
    funext y
    simp [Extract.slice]
  simpa only [he] using
    hC.detect hB hBu hs hM hδ hτ hd h (hj' j h).1 (j := 1) Nat.zero_lt_one (b : ℤ)

end Chowla.Direct
