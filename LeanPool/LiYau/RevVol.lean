/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.Monotonicity.Lemmas

/-!
# Lemma `rev-vol` (paper, Section 6.2, `sec:rev-vol`)

Volume comparison from doubling up to a scale `R₀`, in a geodesic metric measure space,
by the covering argument of [SC01, Lemma 5.2.7]:
* `vol_step`: `V(x, ρ + s/2) ≤ C_D² V(x, ρ)` for `0 < s ≤ R₀ ≤ ...`, `ρ ≥ s`;
* `rev_vol1`: `V(x,R) ≤ C_D² e^{aR/s} V(x,s)`, `a = 4 log C_D`;
* `rev_vol2`: `V(y,s) ≤ C_D² e^{a} e^{a d(x,y)/s} V(x,s)`;
* `rev_vol3`: `V(x,s) ≤ C_D ε^{-ν} V(x,εs)`, `ν = log₂ C_D`.
-/

@[expose] public section

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

namespace LiYau



variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] (μ : Measure X)

omit [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- Existence of a maximal `s`-separated subset of a set `E`. -/
lemma exists_maximal_separated (E : Set X) {s : ℝ} (hs : 0 < s) :
    ∃ M ⊆ E, M.Pairwise (fun a b => s ≤ dist a b) ∧
      ∀ z ∈ E, ∃ a ∈ M, dist z a < s := by
  set P : Set (Set X) := {A | A ⊆ E ∧ A.Pairwise (fun a b => s ≤ dist a b)} with hP
  obtain ⟨M, hM⟩ := zorn_subset P (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨sUnion_subset fun A hA => (hc hA).1, ?_⟩, fun A hA => subset_sUnion_of_mem hA⟩
    rintro a ⟨A, hA, haA⟩ b ⟨B, hB, hbB⟩ hab
    rcases hch.total hA hB with h | h
    · exact (hc hB).2 (h haA) hbB hab
    · exact (hc hA).2 haA (h hbB) hab)
  refine ⟨M, hM.1.1, hM.1.2, fun z hz => ?_⟩
  by_contra hcon
  push Not at hcon
  have hzM : z ∉ M := fun h => by have := hcon z h; rw [dist_self] at this; linarith
  have hins : insert z M ∈ P := by
    refine ⟨insert_subset hz hM.1.1, ?_⟩
    rw [pairwise_insert]
    refine ⟨hM.1.2, fun b hb _ => ⟨hcon b hb, ?_⟩⟩
    rw [dist_comm]; exact hcon b hb
  exact hzM (hM.2 hins (subset_insert z M) (mem_insert z M))

/-- The covering step: `V(x, ρ + s/2) ≤ C_D² V(x, ρ)` for `0 < s ≤ R₀` and `ρ ≥ s`. -/
theorem vol_step
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 : ℝ} {CD : ℝ≥0∞}
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ CD * μ (ball x r))
    (x : X) {s ρ : ℝ} (hs : 0 < s) (hsR : s ≤ R0) (hρ : s ≤ ρ) :
    μ (ball x (ρ + s / 2)) ≤ CD ^ 2 * μ (ball x ρ) := by
  obtain ⟨M, hME, hMsep, hMmax⟩ := exists_maximal_separated (ball x (ρ - s / 2)) hs
  have hdisj : M.PairwiseDisjoint (fun a => ball a (s / 2)) := by
    intro a ha b hb hab
    exact ball_disjoint_ball (by linarith [hMsep ha hb hab])
  have hMc : M.Countable := hdisj.countable_of_isOpen (fun a _ => isOpen_ball)
    (fun a _ => nonempty_ball.mpr (by linarith))
  -- covering
  have hcov : ball x (ρ + s / 2) ⊆ ⋃ a ∈ M, ball a (2 * s) := by
    intro y hy
    rw [mem_ball] at hy
    obtain ⟨z, hzE, hyz⟩ : ∃ z ∈ ball x (ρ - s / 2), dist y z < s := by
      by_cases h : dist y x < ρ - s / 2
      · exact ⟨y, h, by simp [hs]⟩
      · push Not at h
        set t := (dist y x - (ρ - s / 2) + s) / 2 with ht
        obtain ⟨z, h1, h2⟩ := hgeo y x t (by rw [ht]; linarith)
        refine ⟨z, mem_ball.mpr (lt_of_le_of_lt h2 (max_lt (by rw [ht]; linarith)
          (by linarith))), lt_of_le_of_lt h1 (by rw [ht]; linarith)⟩
    obtain ⟨a, haM, hza⟩ := hMmax z hzE
    exact mem_iUnion₂.mpr ⟨a, haM, mem_ball.mpr (by linarith [dist_triangle y z a])⟩
  have hsub : (⋃ a ∈ M, ball a (s / 2)) ⊆ ball x ρ := by
    intro y hy
    obtain ⟨a, haM, hya⟩ := mem_iUnion₂.mp hy
    have := hME haM
    rw [mem_ball] at this hya ⊢
    linarith [dist_triangle y a x]
  have h2s : ∀ a, μ (ball a (2 * s)) ≤ CD ^ 2 * μ (ball a (s / 2)) := by
    intro a
    have h1 := hD a s hs hsR
    have h2 := hD a (s / 2) (by linarith) (by linarith)
    rw [show 2 * (s / 2) = s by ring] at h2
    calc μ (ball a (2 * s)) ≤ CD * μ (ball a s) := h1
      _ ≤ CD * (CD * μ (ball a (s / 2))) := mul_le_mul' le_rfl h2
      _ = CD ^ 2 * μ (ball a (s / 2)) := by ring
  calc μ (ball x (ρ + s / 2)) ≤ μ (⋃ a ∈ M, ball a (2 * s)) := measure_mono hcov
    _ ≤ ∑' a : M, μ (ball (a : X) (2 * s)) := measure_biUnion_le μ hMc _
    _ ≤ ∑' a : M, CD ^ 2 * μ (ball (a : X) (s / 2)) := tsum_le_tsum fun a => h2s a
    _ = CD ^ 2 * ∑' a : M, μ (ball (a : X) (s / 2)) := ENNReal.tsum_mul_left
    _ = CD ^ 2 * μ (⋃ a ∈ M, ball a (s / 2)) := by
        rw [measure_biUnion hMc hdisj (fun a _ => measurableSet_ball)]
    _ ≤ CD ^ 2 * μ (ball x ρ) := mul_le_mul' le_rfl (measure_mono hsub)

/-- Iteration: `V(x, s + k s/2) ≤ C_D^{2k} V(x,s)`. -/
theorem vol_iter
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 : ℝ} {CD : ℝ≥0∞}
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ CD * μ (ball x r))
    (x : X) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R0) (k : ℕ) :
    μ (ball x (s + k * (s / 2))) ≤ CD ^ (2 * k) * μ (ball x s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hρ : s ≤ s + k * (s / 2) := by
      have : (0 : ℝ) ≤ k * (s / 2) := by positivity
      linarith
    have := vol_step μ hgeo hD x hs hsR hρ
    have e : s + ((k + 1 : ℕ) : ℝ) * (s / 2) = s + k * (s / 2) + s / 2 := by push_cast; ring
    rw [e]
    calc μ (ball x (s + k * (s / 2) + s / 2)) ≤ CD ^ 2 * μ (ball x (s + k * (s / 2))) := this
      _ ≤ CD ^ 2 * (CD ^ (2 * k) * μ (ball x s)) := mul_le_mul' le_rfl ih
      _ = CD ^ (2 * (k + 1)) * μ (ball x s) := by ring

/-- First estimate of (rev-vol): `V(x,R) ≤ c² e^{aR/s} V(x,s)`, `a = 4 log c`. -/
theorem rev_vol1
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (x : X) {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R0) (hR : 0 ≤ R) :
    μ (ball x R) ≤ ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * (R / s))) * μ (ball x s) := by
  set k := ⌈2 * R / s⌉₊ with hk
  have hk1 : 2 * R / s ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < 2 * R / s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hRk : R ≤ s + k * (s / 2) := by
    have : 2 * R ≤ k * s := by rwa [div_le_iff₀ hs] at hk1
    nlinarith
  have hit := vol_iter μ hgeo hD x hs hsR k
  have hc0 : 0 < c := by linarith
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc
  have hpow : c ^ (2 * k) ≤ c ^ 2 * Real.exp (4 * Real.log c * (R / s)) := by
    have e1 : c ^ (2 * k) = Real.exp (((2 * k : ℕ) : ℝ) * Real.log c) := by
      rw [Real.exp_natCast_mul, Real.exp_log hc0]
    have e2 : c ^ 2 * Real.exp (4 * Real.log c * (R / s)) =
        Real.exp ((2 * R / s + 1) * 2 * Real.log c) := by
      rw [show (2 * R / s + 1) * 2 * Real.log c = ((2 : ℕ) : ℝ) * Real.log c +
          4 * Real.log c * (R / s) by push_cast; ring, Real.exp_add, Real.exp_natCast_mul,
        Real.exp_log hc0]
    rw [e1, e2]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hlog)
    push_cast; linarith
  calc μ (ball x R) ≤ μ (ball x (s + k * (s / 2))) := measure_mono (ball_subset_ball hRk)
    _ ≤ ENNReal.ofReal c ^ (2 * k) * μ (ball x s) := hit
    _ = ENNReal.ofReal (c ^ (2 * k)) * μ (ball x s) := by rw [ENNReal.ofReal_pow hc0.le]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) le_rfl

/-- Second estimate of (rev-vol): `V(y,s) ≤ c² e^{a} e^{a d(x,y)/s} V(x,s)`. -/
theorem rev_vol2
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (x y : X) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R0) :
    μ (ball y s) ≤ ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c) *
      Real.exp (4 * Real.log c * (dist x y / s))) * μ (ball x s) := by
  have hsub : ball y s ⊆ ball x (s + dist x y) := by
    intro z hz; rw [mem_ball] at hz ⊢; linarith [dist_triangle z y x, dist_comm x y]
  have h := rev_vol1 μ hgeo hc hD x hs hsR (by positivity : 0 ≤ s + dist x y)
  have e : c ^ 2 * Real.exp (4 * Real.log c * ((s + dist x y) / s)) =
      c ^ 2 * Real.exp (4 * Real.log c) * Real.exp (4 * Real.log c * (dist x y / s)) := by
    rw [mul_assoc (c ^ 2) (Real.exp _), ← Real.exp_add]; congr 2
    field_simp
  rw [e] at h
  exact (measure_mono hsub).trans h

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- Dyadic iteration of doubling below `s ≤ R₀`. -/
lemma vol_dyadic {R0 : ℝ} {CD : ℝ≥0∞}
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ CD * μ (ball x r))
    (x : X) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R0) (k : ℕ) :
    μ (ball x s) ≤ CD ^ k * μ (ball x (s / 2 ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr : 0 < s / 2 ^ (k + 1) := by positivity
    have hr2 : s / 2 ^ (k + 1) ≤ R0 := by
      have : s / 2 ^ (k + 1) ≤ s := div_le_self hs.le (one_le_pow₀ (by norm_num))
      linarith
    have h := hD x _ hr hr2
    have e : 2 * (s / 2 ^ (k + 1)) = s / 2 ^ k := by rw [pow_succ]; field_simp
    rw [e] at h
    calc μ (ball x s) ≤ CD ^ k * μ (ball x (s / 2 ^ k)) := ih
      _ ≤ CD ^ k * (CD * μ (ball x (s / 2 ^ (k + 1)))) := mul_le_mul' le_rfl h
      _ = CD ^ (k + 1) * μ (ball x (s / 2 ^ (k + 1))) := by ring

omit [OpensMeasurableSpace X] [SecondCountableTopology X] in
/-- Third estimate of (rev-vol): `V(x,s) ≤ c ε^{-ν} V(x,εs)`, `ν = log₂ c`, `0 < ε ≤ 1`. -/
theorem rev_vol3 {R0 c : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (x : X) {s ε : ℝ} (hs : 0 < s) (hsR : s ≤ R0) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    μ (ball x s) ≤ ENNReal.ofReal (c * ε ^ (-Real.logb 2 c)) * μ (ball x (ε * s)) := by
  have hc0 : 0 < c := by linarith
  have hlog : 0 ≤ Real.log c := Real.log_nonneg hc
  set L := Real.logb 2 (1 / ε) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  set k := ⌈L⌉₊ with hk
  have hk1 : L ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < L + 1 := Nat.ceil_lt_add_one hL0
  have hd := vol_dyadic μ hD x hs hsR k
  -- `s / 2^k ≤ ε s`
  have h2k : 1 / ε ≤ 2 ^ k := by
    have : (2 : ℝ) ^ L = 1 / ε := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    rw [← this, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk1
  have hrad : s / 2 ^ k ≤ ε * s := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h2k (mul_nonneg hε.le hs.le)
    calc s = ε * s * (1 / ε) := by field_simp
      _ ≤ ε * s * 2 ^ k := this
  have hpow : c ^ k ≤ c * ε ^ (-Real.logb 2 c) := by
    have e1 : c ^ k = Real.exp ((k : ℝ) * Real.log c) := by
      rw [Real.exp_natCast_mul, Real.exp_log hc0]
    have e2 : c * ε ^ (-Real.logb 2 c) = Real.exp ((L + 1) * Real.log c) := by
      rw [Real.rpow_def_of_pos hε, hL, Real.logb, Real.logb, add_mul, one_mul, Real.exp_add,
        Real.exp_log hc0, mul_comm c]
      congr 1; congr 1
      rw [one_div, Real.log_inv]; ring
    rw [e1, e2]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk2.le hlog)
  calc μ (ball x s) ≤ ENNReal.ofReal c ^ k * μ (ball x (s / 2 ^ k)) := hd
    _ = ENNReal.ofReal (c ^ k) * μ (ball x (s / 2 ^ k)) := by rw [ENNReal.ofReal_pow hc0.le]
    _ ≤ ENNReal.ofReal (c * ε ^ (-Real.logb 2 c)) * μ (ball x (ε * s)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) (measure_mono (ball_subset_ball hrad))

/-- Integration over the annuli `{js ≤ d(x,·) < (j+1)s}` (proof of (iv) ⇒ (iii), following
[CJKS20, Proposition 4.2]): if `φ ≤ b_j` on `[j, j+1)`, then
`∫ φ(d(x,y)/s) dμ(y) ≤ (Σ_j b_j c² e^{4 log c (j+1)}) V(x,s)`. -/
theorem annuli
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (x : X) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R0) (φ : ℝ → ℝ≥0∞) (b : ℕ → ℝ≥0∞)
    (hφ : ∀ j : ℕ, ∀ r ∈ Ico (j : ℝ) (j + 1), φ r ≤ b j) :
    ∫⁻ y, φ (dist x y / s) ∂μ ≤
      (∑' j : ℕ, b j * ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * (j + 1)))) *
        μ (ball x s) := by
  have hpt : ∀ y, φ (dist x y / s) ≤
      ∑' j : ℕ, (ball x ((j + 1) * s)).indicator (fun _ => b j) y := by
    intro y
    have hr0 : 0 ≤ dist x y / s := div_nonneg dist_nonneg hs.le
    set j0 := ⌊dist x y / s⌋₊ with hj0
    have h1 : (j0 : ℝ) ≤ dist x y / s := Nat.floor_le hr0
    have h2 : dist x y / s < j0 + 1 := Nat.lt_floor_add_one _
    have hmem : y ∈ ball x ((j0 + 1) * s) := by
      rw [mem_ball, dist_comm]
      rwa [div_lt_iff₀ hs] at h2
    calc φ (dist x y / s) ≤ b j0 := hφ j0 _ ⟨h1, h2⟩
      _ = (ball x ((j0 + 1) * s)).indicator (fun _ => b j0) y := by
          rw [Set.indicator_of_mem hmem]
      _ ≤ _ := le_tsum (fun j : ℕ => (ball x ((j + 1) * s)).indicator (fun _ => b j) y) j0
  calc ∫⁻ y, φ (dist x y / s) ∂μ
      ≤ ∫⁻ y, ∑' j : ℕ, (ball x ((j + 1) * s)).indicator (fun _ => b j) y ∂μ := lintegral_mono hpt
    _ = ∑' j : ℕ, ∫⁻ y, (ball x ((j + 1) * s)).indicator (fun _ => b j) y ∂μ :=
        lintegral_tsum fun j => (measurable_const.indicator measurableSet_ball).aemeasurable
    _ = ∑' j : ℕ, b j * μ (ball x ((j + 1) * s)) := by
        congr 1; funext j; rw [lintegral_indicator_const measurableSet_ball]
    _ ≤ ∑' j : ℕ, b j * (ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * (j + 1))) *
          μ (ball x s)) := by
        refine tsum_le_tsum fun j => mul_le_mul' le_rfl ?_
        have h := rev_vol1 μ hgeo hc hD x hs hsR (by positivity : (0 : ℝ) ≤ (j + 1) * s)
        rwa [mul_div_assoc, div_self hs.ne', mul_one] at h
    _ = _ := by rw [← ENNReal.tsum_mul_right]; congr 1; funext j; ring

/-- Annulus weights for `gauss_vol`. -/
noncomputable def gb (c C : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c) * Real.exp (4 * Real.log c * (j + 1)) *
    Real.exp (-((j : ℝ) ^ 2 / C)))

/-- The annulus sum involves only the doubling and Gaussian constants. -/
noncomputable def annulusCost (c C : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, gb c C j * ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * (j + 1)))

/-- `gauss_vol` with the constant chosen before the scale: `K` depends only on `c` and `C`. -/
theorem gauss_vol_cost
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {c : ℝ} (hc : 1 ≤ c) {C : ℝ} (hC : 0 < C) :
    annulusCost c C ≠ ⊤ ∧ ∀ R0 : ℝ,
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r)) →
      ∀ (x : X) (s : ℝ), 0 < s → s ≤ R0 →
      ∫⁻ y, ENNReal.ofReal (Real.exp (-((dist x y / s) ^ 2 / C))) *
        (μ (ball x s) / μ (ball y s)) ∂μ ≤ annulusCost c C * μ (ball x s) := by
  have hL : 0 ≤ 4 * Real.log c := by have := Real.log_nonneg hc; linarith
  have hc0 : 0 ≤ c := by linarith
  unfold annulusCost
  refine ⟨?_, fun R0 hD => ?_⟩
  · set D : ℝ := c ^ 4 * Real.exp (3 * (4 * Real.log c) + C * (2 * (4 * Real.log c) + 1) ^ 2 / 4)
      with hDdef
    have hD0 : 0 ≤ D := by positivity
    have hterm : ∀ j : ℕ, gb c C j * ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * (j + 1))) ≤
        ENNReal.ofReal D * ENNReal.ofReal (Real.exp (-1)) ^ j := by
      intro j
      have hq : (2 * (4 * Real.log c) + 1) * (j : ℝ) - (j : ℝ) ^ 2 / C ≤
          C * (2 * (4 * Real.log c) + 1) ^ 2 / 4 := by
        have h1 : (2 * (4 * Real.log c) + 1) * (j : ℝ) - (j : ℝ) ^ 2 / C =
            C * (2 * (4 * Real.log c) + 1) ^ 2 / 4 -
              ((j : ℝ) - C * (2 * (4 * Real.log c) + 1) / 2) ^ 2 / C := by
          field_simp
          ring
        have h2 : 0 ≤ ((j : ℝ) - C * (2 * (4 * Real.log c) + 1) / 2) ^ 2 / C :=
          div_nonneg (sq_nonneg _) hC.le
        linarith
      have hreal : c ^ 2 * Real.exp (4 * Real.log c) * Real.exp (4 * Real.log c * (j + 1)) *
            Real.exp (-((j : ℝ) ^ 2 / C)) * (c ^ 2 * Real.exp (4 * Real.log c * (j + 1))) ≤
          D * Real.exp (-1) ^ j := by
        rw [← Real.exp_natCast_mul]
        have e : c ^ 2 * Real.exp (4 * Real.log c) * Real.exp (4 * Real.log c * (j + 1)) *
            Real.exp (-((j : ℝ) ^ 2 / C)) * (c ^ 2 * Real.exp (4 * Real.log c * (j + 1))) =
            c ^ 4 * Real.exp (4 * Real.log c + 4 * Real.log c * (j + 1) + -((j : ℝ) ^ 2 / C) +
              4 * Real.log c * (j + 1)) := by
          simp only [Real.exp_add]; ring
        have e' : D * Real.exp ((j : ℝ) * -1) =
            c ^ 4 * Real.exp (3 * (4 * Real.log c) + C * (2 * (4 * Real.log c) + 1) ^ 2 / 4 +
              (j : ℝ) * -1) := by
          rw [hDdef]; simp only [Real.exp_add]; ring
        rw [e, e']
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith
      calc gb c C j * ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c * (j + 1)))
          = ENNReal.ofReal (c ^ 2 * Real.exp (4 * Real.log c) *
              Real.exp (4 * Real.log c * (j + 1)) *
              Real.exp (-((j : ℝ) ^ 2 / C)) * (c ^ 2 * Real.exp (4 * Real.log c * (j + 1)))) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (D * Real.exp (-1) ^ j) := ENNReal.ofReal_le_ofReal hreal
        _ = _ := by rw [ENNReal.ofReal_mul hD0, ENNReal.ofReal_pow (Real.exp_pos _).le]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hr : ENNReal.ofReal (Real.exp (-1)) < 1 := by
      rw [ENNReal.ofReal_lt_one, ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne')
  · intro x s hs hsR
    have hpt : ∀ y, ENNReal.ofReal (Real.exp (-((dist x y / s) ^ 2 / C))) *
        (μ (ball x s) / μ (ball y s)) ≤
        ENNReal.ofReal (Real.exp (-((dist x y / s) ^ 2 / C)) * (c ^ 2 * Real.exp (4 * Real.log c) *
          Real.exp (4 * Real.log c * (dist x y / s)))) := by
      intro y
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine mul_le_mul' le_rfl (ENNReal.div_le_of_le_mul ?_)
      have h := rev_vol2 μ hgeo hc hD y x hs hsR
      rwa [dist_comm y x] at h
    refine (lintegral_mono hpt).trans ?_
    refine annuli μ hgeo hc hD x hs hsR
      (fun r => ENNReal.ofReal (Real.exp (-(r ^ 2 / C)) * (c ^ 2 * Real.exp (4 * Real.log c) *
          Real.exp (4 * Real.log c * r)))) (gb c C) ?_
    intro j r hr
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hr0 : 0 ≤ r := hj0.trans hr.1
    change ENNReal.ofReal _ ≤ ENNReal.ofReal _
    apply ENNReal.ofReal_le_ofReal
    have e1 : Real.exp (-(r ^ 2 / C)) ≤ Real.exp (-((j : ℝ) ^ 2 / C)) := by
      apply Real.exp_le_exp.mpr
      have : (j : ℝ) ^ 2 / C ≤ r ^ 2 / C := by gcongr; exact hr.1
      linarith
    have e2 : Real.exp (4 * Real.log c * r) ≤ Real.exp (4 * Real.log c * (j + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2.le hL)
    have hc2 : 0 ≤ c ^ 2 * Real.exp (4 * Real.log c) := by positivity
    calc Real.exp (-(r ^ 2 / C)) * (c ^ 2 * Real.exp (4 * Real.log c) *
          Real.exp (4 * Real.log c * r))
        = c ^ 2 * Real.exp (4 * Real.log c) * Real.exp (4 * Real.log c * r) *
            Real.exp (-(r ^ 2 / C)) := by ring
      _ ≤ c ^ 2 * Real.exp (4 * Real.log c) * Real.exp (4 * Real.log c * (j + 1)) *
            Real.exp (-((j : ℝ) ^ 2 / C)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left e2 hc2) e1 (Real.exp_pos _).le
          positivity



/-- `gauss_vol` with the constant chosen before the scale: `K` depends only on `c` and `C`. -/
theorem gauss_vol_unif
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {c : ℝ} (hc : 1 ≤ c) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ R0 : ℝ,
      (∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r)) →
      ∀ (x : X) (s : ℝ), 0 < s → s ≤ R0 →
      ∫⁻ y, ENNReal.ofReal (Real.exp (-((dist x y / s) ^ 2 / C))) *
        (μ (ball x s) / μ (ball y s)) ∂μ ≤ K * μ (ball x s) :=
  ⟨annulusCost c C, gauss_vol_cost μ hgeo hc hC⟩

/-- Gaussian volume sum, the measure-theoretic core of (iv) ⇒ (iii) in Theorem C
(cf. [CJKS20, Proposition 4.2], [Gri09, Section 15]): under local doubling, uniformly in
`x` and `0 < s ≤ R₀`,
`∫ e^{-d(x,y)²/(C s²)} V(x,s)/V(y,s) dμ(y) ≤ K V(x,s)` with `K < ∞` depending only on `C_D, C`. -/
theorem gauss_vol
    (hgeo : ∀ y x : X, ∀ t : ℝ, 0 ≤ t → ∃ z, dist y z ≤ t ∧ dist z x ≤ max (dist y x - t) 0)
    {R0 c : ℝ} (hc : 1 ≤ c)
    (hD : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R0 → μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (x : X) (s : ℝ), 0 < s → s ≤ R0 →
      ∫⁻ y, ENNReal.ofReal (Real.exp (-((dist x y / s) ^ 2 / C))) *
        (μ (ball x s) / μ (ball y s)) ∂μ ≤ K * μ (ball x s) := by
  obtain ⟨K, hK, h⟩ := gauss_vol_unif μ hgeo hc hC
  exact ⟨K, hK, h R0 hD⟩

end LiYau
