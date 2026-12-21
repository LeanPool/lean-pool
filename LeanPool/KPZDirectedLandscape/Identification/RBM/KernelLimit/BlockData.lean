/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.BarLimit
public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.BlockWalk
public import LeanPool.KPZDirectedLandscape.Identification.RBM.KernelLimit.HitLimDef
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

/-!
# Block data and the rescaled walk functional

`KlBlocks l δ L X N O` says that the data `X`, observed on `N` rows, consist of consecutive
constant blocks whose rescaled starting times and barriers converge to the sites `L`; `O` is the
origin of the rescaled space coordinate at the first block. `klBarHit` is the hitting expectation
of NQR (2.2) with the conjugated payoff `klBar`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace KPZIdentification.RBM.KernelLimit

open KPZIdentification.RBM.TasepLimit

variable {α : Type*}

/-- Data made of constant blocks whose rescaled lengths and heights converge to the sites. -/
@[expose] def KlBlocks (l : Filter α) (δ : α → ℝ) :
    List (ℝ × ℝ) → (α → ℕ → ℝ) → (α → ℕ) → (α → ℝ) → Prop
  | [], _, _, _ => False
  | [p], X, N, O => ∃ c : α → ℝ, Tendsto (fun e => δ e * (c e - O e)) l (𝓝 (-p.2)) ∧
      ∀ᶠ e in l, 1 ≤ N e ∧ ∀ r, 1 ≤ r → r ≤ N e → X e r = c e
  | p :: q :: L, X, N, O => ∃ (c : α → ℝ) (m : α → ℕ),
      Tendsto (fun e => δ e * (c e - O e)) l (𝓝 (-p.2)) ∧
      Tendsto (fun e => δ e ^ 2 * m e) l (𝓝 (2 * (q.1 - p.1))) ∧
      (∀ᶠ e in l, 1 ≤ m e ∧ m e ≤ N e ∧ ∀ r, 1 ≤ r → r ≤ m e → X e r = c e) ∧
      KlBlocks l δ (q :: L) (fun e i => X e (i + m e)) (fun e => N e - m e) (fun e => O e - m e)

/-- The conjugated hitting expectation of NQR (2.2). -/
@[expose] noncomputable def klBarHit (δ t : ℝ) (X : ℕ → ℝ) (N : ℕ) (z η : ℝ) : ℝ :=
  klHit X (fun j b => klBar δ t (N - j - 1) (b - z)) N η

theorem continuous_klBar (δ t : ℝ) (n : ℕ) : Continuous (klBar δ t n) := by
  unfold klBar rbmHermitePsiBar
  fun_prop

/-- `klBar` is bounded on right half-lines. -/
theorem exists_abs_klBar_le (δ t : ℝ) (n : ℕ) (L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w, L ≤ w → |klBar δ t n w| ≤ M := by
  let P : Polynomial ℝ := Polynomial.C (δ⁻¹ * Real.exp (t / δ ^ 3 / 2) *
      (Real.sqrt (t / δ ^ 3) ^ n / (n.factorial : ℝ))) *
    ((Polynomial.hermite n).map (algebraMap ℤ ℝ)).comp
      (Polynomial.C (Real.sqrt (t / δ ^ 3))⁻¹ * Polynomial.X)
  have hP : klBar δ t n = fun w => P.eval w / Real.exp w := by
    funext w
    simp only [P, klBar, rbmHermitePsiBar, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_map_algebraMap, Real.exp_sub]
    rw [div_eq_inv_mul w]
    ring
  have hlim : Tendsto (klBar δ t n) atTop (𝓝 0) := by
    rw [hP]
    exact Polynomial.tendsto_div_exp_atTop P
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.abs.eventually_lt_const
    (show |(0 : ℝ)| < 1 by norm_num))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := L) (b := R)).exists_bound_of_continuousOn
    (continuous_klBar δ t n).continuousOn
  refine ⟨max C 1, le_max_of_le_right zero_le_one, fun w hw => ?_⟩
  rcases le_total w R with h | h
  · exact (hC w ⟨hw, h⟩).trans (le_max_left _ _)
  · exact (hR w h).le.trans (le_max_right _ _)

/-- The payoffs of `klBarHit` are bounded above any level, uniformly over the rows. -/
private theorem exists_payoff_bound (δ t : ℝ) (N : ℕ) (z L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j < N, ∀ y, L ≤ y → |klBar δ t (N - j - 1) (y - z)| ≤ M := by
  choose M hM0 hM using fun n => exists_abs_klBar_le δ t n (L - z)
  refine ⟨∑ n ∈ Finset.range N, M n, Finset.sum_nonneg fun n _ => hM0 n, fun j hj y hy => ?_⟩
  refine (hM (N - j - 1) _ (by linarith)).trans ?_
  exact Finset.single_le_sum (f := M) (fun n _ => hM0 n) (Finset.mem_range.mpr (by omega))

theorem measurable_klBarHit (δ t : ℝ) (X : ℕ → ℝ) (N : ℕ) (z : ℝ) :
    Measurable (klBarHit δ t X N z) :=
  measurable_klHit (fun _ => (continuous_klBar δ t _).measurable.comp (by fun_prop)) N

theorem klBarHit_start {δ t : ℝ} {X : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) {z η : ℝ} (hη : X 1 ≤ η) :
    klBarHit δ t X N z η = klBar δ t (N - 1) (η - z) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [klBarHit, klHit_start hη, Nat.sub_zero]

theorem klBarHit_last {δ t c : ℝ} {X : ℕ → ℝ} {N : ℕ}
    (hX : ∀ r, 1 ≤ r → r ≤ N → X r = c) {z η : ℝ} (hη : η < c) : klBarHit δ t X N z η = 0 := by
  obtain ⟨M, hM, hb⟩ := exists_payoff_bound δ t N z c
  exact klHit_last (fun _ => (continuous_klBar δ t _).measurable.comp (by fun_prop)) hb hM hX hη

/-- The block step in the rescaled coordinates. -/
theorem klBarHit_block {δ t c : ℝ} (hδ : 0 < δ) {X : ℕ → ℝ} {N m : ℕ} (hm : 1 ≤ m)
    (hmN : m ≤ N) (hX : ∀ r, 1 ≤ r → r ≤ m → X r = c) {z O v : ℝ} (hv : O + δ⁻¹ * v < c) :
    klBarHit δ t X N z (O + δ⁻¹ * v) = ∫ y, δ⁻¹ * klGamma m (m + δ⁻¹ * (v - y)) *
      klBarHit δ t (fun i => X (i + m)) (N - m) z (O - m + δ⁻¹ * y) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmN
  obtain ⟨L, hL⟩ : ∃ L, ∀ r, 1 ≤ r → r ≤ m + n → L ≤ X r := by
    obtain ⟨R, hR⟩ := ((Finset.Icc 1 (m + n)).image fun r => -X r).exists_le
    refine ⟨-R, fun r h1 h2 => neg_le.mp (hR _ ?_)⟩
    exact Finset.mem_image_of_mem (fun r => -X r) (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  obtain ⟨M, _, hb⟩ := exists_payoff_bound δ t (m + n) z L
  have h := klHit_block (N := n) (F := fun j b => klBar δ t (m + n - j - 1) (b - z)) hm
    (fun _ => (continuous_klBar δ t _).measurable.comp (by fun_prop))
    hL hb hX hv
  rw [klBarHit, h, Nat.add_sub_cancel_left]
  set g : ℝ → ℝ := fun Y => klGamma m (O + δ⁻¹ * v - Y) *
    klBarHit δ t (fun i => X (i + m)) n z Y with hg
  have e1 : ∫ Y, klGamma m (O + δ⁻¹ * v - Y) * klHit (fun i => X (i + m))
      (fun j b => klBar δ t (m + n - (j + m) - 1) (b - z)) n Y = ∫ Y, g Y := by
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    simp only [hg, klBarHit]
    congr 2
    funext j b
    rw [show m + n - (j + m) - 1 = n - j - 1 by omega]
  have e2 := Measure.integral_comp_mul_left (fun y => g (O - m + y)) δ⁻¹
  rw [integral_add_left_eq_self g, inv_inv, abs_of_pos hδ, smul_eq_mul] at e2
  rw [e1, show ∫ Y, g Y = δ⁻¹ * (δ * ∫ Y, g Y) by field_simp, ← e2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hg]
  rw [show O + δ⁻¹ * v - (O - m + δ⁻¹ * y) = m + δ⁻¹ * (v - y) by ring, mul_assoc]

end KPZIdentification.RBM.KernelLimit

end
