/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Reverse.Local
public import LeanPool.OrdinaryChowla.Waves.Plain
public import LeanPool.OrdinaryChowla.Direct.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The iterated local Gowers limit controls a fixed source

For each fixed approximation threshold choose the window length first.
The dyadic lower bound on the starting point is allowed to depend on that
length. The proof uses only the direct estimate for the source.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 Filter Finset
open scoped Topology ComplexConjugate BigOperators

namespace Chowla
open Reverse Levels Levels.Harmonic Wave Ladder

namespace Paper

lemma translate_corr (v : ℤ → ℂ) (u h : ℕ) :
    finiteCorrelation (window h) (fun x => (L (u + x.toNat) : ℂ)) (fun x => v (u + x)) =
      corr plain (fun n => v n) (Ico u (u + h)) / (h : ℂ) := by
  rw [finiteCorrelation, expect_eq_sum_div_card, show (window h).card = h by
    simp [window, Int.card_Ico]]
  unfold corr
  congr 1
  refine sum_bij (fun x _ => u + x.toNat) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro x hx y hy he
    obtain ⟨hx, _⟩ := mem_Ico.mp hx
    obtain ⟨hy, _⟩ := mem_Ico.mp hy
    have := Nat.add_left_cancel he
    omega
  · intro n hn
    obtain ⟨hn, hn'⟩ := mem_Ico.mp hn
    exact ⟨(n : ℤ) - u, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro x hx
    simp only [Nat.cast_add, Int.toNat_of_nonneg (mem_Ico.mp hx).1, plain]
    rfl

lemma peak_detect {A : Source} {j h : ℕ} {δ t : ℝ} (hj : 0 < j)
    (hh : 0 < h) (hδ : 0 < δ) (ht : 0 < t)
    (hd : Extract.Direct A.integer j h δ t) (u : ℕ) :
    peak A.system u h ≤ h * (δ + blockNorm j h u / t) := by
  have hf (x : ℤ) : ‖(L (u + x.toNat) : ℂ)‖ ≤ 1 := by simpa using Law.abs_L (u + x.toNat)
  unfold peak
  refine csSup_le ⟨0, 0, A.system.zero, fun n hn => (hn rfl).elim, by simp [corr]⟩ ?_
  rintro _ ⟨a, ha, -, rfl⟩
  have hu : ‖corr plain a (Ico u (u + h))‖ ≤ (h : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g:=fun _ => (1 : ℝ)) fun n _ => ?_).trans (by simp)
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (A.system.bound ha n)).trans
      (by simpa [plain] using Law.abs_L n)
  rcases le_or_gt (‖corr plain a (Ico u (u + h))‖) (δ * h) with he|he
  · rw [mul_comm]
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (div_nonneg (blockNorm_nonneg hj h u) ht.le)) (by positivity))
  obtain ⟨v, hv, rfl⟩ := ha
  have hv' : (fun x : ℤ => v (u + x)) ∈ A.integer.atoms := by
    simpa only [Nat.cast_one, one_mul] using A.integer.affine u 1 Nat.one_pos hv
  have hn : t ≤ blockNorm j h u := by
    refine hd _ _ (fun x _ => hf x) hv' ?_
    rw [translate_corr, norm_div, Complex.norm_natCast, le_div_iff₀ (by positivity : 0 < (h : ℝ))]
    exact he.le
  exact hu.trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_of_le hδ.le ((one_le_div ht).mpr hn)))

lemma dyadic_peak {A : Source} {j h X : ℕ} {δ t : ℝ} (hj : 0 < j)
    (hh : 0 < h) (hX : 0 < X) (hδ : 0 < δ) (ht : 0 < t)
    (hd : Extract.Direct A.integer j h δ t)
    (hm : (∑ n ∈ Ico X (2 * X), blockNorm j h n) / (X : ℝ) < δ * t) :
    Ladder.mean A.system X h ≤ 2 * δ := by
  apply (div_le_iff₀ (by positivity : 0 < (X : ℝ) * h)).mpr
  refine (sum_le_sum fun u _ => peak_detect hj hh hδ ht hd u).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico,
    show 2 * X - X = X by omega, ← sum_div]
  have hs := (div_lt_iff₀ (by positivity : 0 < (X : ℝ))).mp hm
  have hr := (div_le_iff₀ ht).mpr (hs.le.trans_eq (by ring : δ * t * X = X * δ * t))
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hr ((X : ℝ) * δ)) (Nat.cast_nonneg h)).trans_eq
    (by ring)

end Paper

/-- Uniformity at order s+1 gives vanishing dyadic averages of the largest
local correlation with each fixed source of degree s. -/
theorem LocalUniformity.peaks (hu : LocalUniformity) {A : Source} {s : ℕ}
    (hs : 1 ≤ s) (ha : Direct.SourceBounds s A) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ᶠ X : ℕ in atTop, Ladder.mean A.system X h ≤ ε := by
  obtain ⟨C, _, hd⟩ := ha.direct
  let p := max (C : ℝ) (-Real.log (ε / 2))
  let δ := Real.exp (-p)
  let t := Real.exp (-((p + C) ^ C))
  have hδ : 0 < δ := Real.exp_pos _
  have ht : 0 < t := Real.exp_pos _
  have hle : δ ≤ ε / 2 := (Real.exp_le_exp.mpr
    (neg_le.mp (le_max_right (C : ℝ) (-Real.log (ε / 2))))).trans_eq (Real.exp_log (by positivity))
  filter_upwards [hu (s + 1) (by omega) _ (mul_pos hδ ht), eventually_gt_atTop 0] with h hlim hh
  filter_upwards [hlim, eventually_gt_atTop 0] with X hm hX
  exact (Paper.dyadic_peak (Nat.succ_pos s) hh hX hδ ht (hd p (le_max_left ..) h hh) hm).trans
    (by linarith only [hle])

end Chowla
