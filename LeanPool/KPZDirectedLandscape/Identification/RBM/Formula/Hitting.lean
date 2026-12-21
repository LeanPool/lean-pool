/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.GIdentity
public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.ExpWalkLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# NQR Proposition 5.7: the hitting representation of `G_{0,n}`

Let `(B_k)` be the walk with `Exp[1]` steps to the left started at `x₁` and
`τ = min{k ≥ 0 : B_k ≥ X₀(k + 1)}`. For ordered initial data,
`G_{0,n}(x₁, x₂) = E_{B_0 = x₁}[e^{x₁ − B_τ} bar(∂)^{(−n+τ)}(B_τ, x₂) 1_{τ < n}]` (NQR (5.10)).

NQR state (5.10) for every `x₁`. At `x₁ = X₀(1)` it fails as stated (the walk hits at time `0`
under NQR's non-strict `B_k ≥ X₀(k+1)`, while `∂^{−1}(x₁, X₀(1)) = 1_{x₁ > X₀(1)}` vanishes):
see `rbmG_ne_integral_hitting_at_barrier`. We prove it for `x₁ ≠ X₀(1)`, which is all that is
used (in NQR Thm. 2.1 the variable `x₁ = η` is integrated against a density).

Proof: first-step analysis of the walk (`integral_rbmHitPayoff_succ`) and the recursion
`rbmG_succ` of `G_{0,n}`, which agree; above all the data the walk stops at once and
`rbmG_of_forall_lt` closes the step.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace KPZIdentification.RBM.Formula

/-- The payoff `e^{x₁−b} bar(∂)^{(−(n−j))}(b, x₂)` with `b` clamped to `[L, x₁]`. -/
private noncomputable def rbmClipPayoff (L x₁ x₂ : ℝ) (n j : ℕ) (b : ℝ) : ℝ :=
  Real.exp (x₁ - max L (min b x₁)) * rbmInvDerivExt (n - j) (max L (min b x₁)) x₂

private theorem continuous_rbmInvDerivExt (m : ℕ) (y : ℝ) :
    Continuous fun x => rbmInvDerivExt m x y := by
  unfold rbmInvDerivExt; fun_prop

private theorem continuous_rbmClipPayoff (L x₁ x₂ : ℝ) (n j : ℕ) :
    Continuous (rbmClipPayoff L x₁ x₂ n j) := by
  have hc : Continuous fun b : ℝ => max L (min b x₁) := by fun_prop
  exact (Real.continuous_exp.comp (continuous_const.sub hc)).mul
    ((continuous_rbmInvDerivExt _ _).comp hc)

private theorem exists_bound_rbmClipPayoff (L x₁ x₂ : ℝ) (n : ℕ) :
    ∀ m, ∃ M, 0 ≤ M ∧ ∀ j < m, ∀ y, |rbmClipPayoff L x₁ x₂ n j y| ≤ M := by
  intro m
  induction m with
  | zero => exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    have hg : Continuous fun c : ℝ => Real.exp (x₁ - c) * rbmInvDerivExt (n - m) c x₂ :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul
        (continuous_rbmInvDerivExt _ _)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := L) (b := max L x₁)).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨max M (max C 0), le_max_of_le_right (le_max_right _ _), fun j hj y => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact (hM j hj y).trans (le_max_left _ _)
    · subst hj
      have hmem : max L (min y x₁) ∈ Icc L (max L x₁) :=
        ⟨le_max_left _ _, max_le_max le_rfl (min_le_right _ _)⟩
      have := hC _ hmem
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left _ _).trans (le_max_right _ _))

private theorem rbmClipPayoff_succ (L x₁ x₂ : ℝ) (m : ℕ) :
    (fun j => rbmClipPayoff L x₁ x₂ (m + 1) (j + 1)) = rbmClipPayoff L x₁ x₂ m := by
  funext j b
  simp only [rbmClipPayoff, Nat.add_sub_add_right]

private theorem integral_rbmHitPayoff_clip (L x₁ x₂ : ℝ) : ∀ (m : ℕ) (X0 : ℕ → ℝ),
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ m → X0 j ≤ X0 i) → (∀ j, 1 ≤ j → j ≤ m → L ≤ X0 j) →
    ∀ x, x ≤ x₁ → x ≠ X0 1 →
    ∫ ω, rbmHitPayoff X0 (rbmClipPayoff L x₁ x₂ m) x ω ∂rbmExpSteps m =
      Real.exp (x₁ - x) * rbmG X0 m x x₂ := by
  intro m
  induction m with
  | zero =>
    intro X0 _ _ x _ _
    simp [rbmHitPayoff_zero, rbmG]
  | succ m ih =>
    intro X0 hX hL x hx hne
    obtain ⟨M, hM0, hM⟩ := exists_bound_rbmClipPayoff L x₁ x₂ (m + 1) (m + 1)
    rw [integral_rbmHitPayoff_succ X0 _ (fun j => (continuous_rbmClipPayoff _ _ _ _ j).measurable)
      hM hM0 x, rbmClipPayoff_succ]
    by_cases h0 : X0 1 ≤ x
    · rw [ite_eq_left h0]
      have hlt : X0 1 < x := lt_of_le_of_ne h0 (Ne.symm hne)
      have hclamp : max L (min x x₁) = x := by
        rw [min_eq_left hx, max_eq_right ((hL 1 le_rfl (by omega)).trans hlt.le)]
      rw [rbmG_of_forall_lt X0 m (fun j hj1 hj2 => (hX 1 j le_rfl hj1 hj2).trans_lt hlt),
        rbmClipPayoff, hclamp, rbmInvDerivExt, Nat.sub_zero, Nat.add_sub_cancel]
    · rw [ite_eq_right h0]
      have hlt : x < X0 1 := not_le.mp h0
      rw [rbmG_succ, rbmInvDeriv, ite_eq_right (not_lt.mpr hlt.le), zero_mul, zero_add,
        integral_Ici_eq_integral_Ioi, ← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      have hne_ae : ∀ᵐ s : ℝ, s ≠ x - X0 2 := by
        simpa using (Set.countable_singleton (x - X0 2)).ae_notMem volume
      filter_upwards [hne_ae] with s hs hs0
      have hs0' : (0 : ℝ) < s := hs0
      rw [ih (fun i => X0 (i + 1)) (fun i j hi hij hj => hX (i + 1) (j + 1) (by omega) (by omega)
        (by omega)) (fun j hj1 hj2 => hL (j + 1) (by omega) (by omega)) (x - s) (by linarith)
        (by intro h; apply hs; linarith), ← mul_assoc, ← Real.exp_add]
      congr 2
      ring

private theorem rbmWalk_le {m : ℕ} (x : ℝ) {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i) (j : ℕ) :
    rbmWalk x ω j ≤ x := by
  unfold rbmWalk
  have : 0 ≤ ∑ i : Fin m, if (i : ℕ) < j then ω i else 0 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hω i]
  linarith

private theorem ae_rbmExpSteps_nonneg (m : ℕ) : ∀ᵐ ω ∂rbmExpSteps m, ∀ i, 0 ≤ ω i := by
  have h : ∀ᵐ y ∂(expMeasure 1), 0 ≤ y := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬0 ≤ y} = Iio 0 := by ext y; simp
    rw [hset]
    change (volume.withDensity (exponentialPDF 1)) (Iio 0) = 0
    rw [withDensity_apply _ measurableSet_Iio,
      setLIntegral_congr_fun measurableSet_Iio (fun y hy => exponentialPDF_of_neg hy)]
    simp
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => expMeasure 1) (i := i)).eventually h

/-- NQR Prop. 5.7 (5.10): for initial data `X₀(1) ≥ X₀(2) ≥ ⋯ ≥ X₀(n)` and `x₁ ≠ X₀(1)`,
`G_{0,n}(x₁, x₂) = E_{B_0 = x₁}[e^{x₁ − B_τ} bar(∂)^{(−n+τ)}(B_τ, x₂) 1_{τ < n}]`, where `B` takes
`Exp[1]` steps to the left and `τ = min{k ≥ 0 : B_k ≥ X₀(k + 1)}`. -/
theorem rbmG_eq_integral_hitting (X0 : ℕ → ℝ) (n : ℕ)
    (hX : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → X0 j ≤ X0 i) (x₁ x₂ : ℝ) (hx₁ : x₁ ≠ X0 1) :
    rbmG X0 n x₁ x₂ = ∫ ω, (if rbmHitTime X0 x₁ ω < n then
        Real.exp (x₁ - rbmWalk x₁ ω (rbmHitTime X0 x₁ ω)) *
          rbmInvDerivExt (n - rbmHitTime X0 x₁ ω) (rbmWalk x₁ ω (rbmHitTime X0 x₁ ω)) x₂
      else 0) ∂rbmExpSteps n := by
  have hmain := integral_rbmHitPayoff_clip (X0 n) x₁ x₂ n X0 hX
    (fun j hj1 hj2 => hX j n hj1 hj2 le_rfl) x₁ le_rfl hx₁
  rw [sub_self, Real.exp_zero, one_mul] at hmain
  rw [← hmain]
  refine integral_congr_ae ?_
  filter_upwards [ae_rbmExpSteps_nonneg n] with ω hω
  unfold rbmHitPayoff
  split_ifs with hτ
  · have hspec := rbmHitTime_spec X0 x₁ ω hτ
    have hle := rbmWalk_le x₁ hω (rbmHitTime X0 x₁ ω)
    have hL : X0 n ≤ rbmWalk x₁ ω (rbmHitTime X0 x₁ ω) :=
      (hX _ n (by omega) (by omega) le_rfl).trans hspec
    rw [rbmClipPayoff, min_eq_left hle, max_eq_right hL]
  · rfl

/-- (5.10) fails as printed at `x₁ = X₀(1)`: for `n = 1` the left side is `0` and the
right side is `1`. -/
theorem rbmG_ne_integral_hitting_at_barrier (X0 : ℕ → ℝ) (x₂ : ℝ) :
    rbmG X0 1 (X0 1) x₂ = 0 ∧ ∫ ω, (if rbmHitTime X0 (X0 1) ω < 1 then
        Real.exp (X0 1 - rbmWalk (X0 1) ω (rbmHitTime X0 (X0 1) ω)) *
          rbmInvDerivExt (1 - rbmHitTime X0 (X0 1) ω) (rbmWalk (X0 1) ω (rbmHitTime X0 (X0 1) ω))
            x₂
      else 0) ∂rbmExpSteps 1 = 1 := by
  refine ⟨by simp [rbmG, rbmInvDeriv], ?_⟩
  have hτ : ∀ ω : Fin 1 → ℝ, rbmHitTime X0 (X0 1) ω = 0 := fun ω =>
    rbmHitTime_eq_of (Nat.succ_pos 0) (by rw [rbmWalk_zero]) (fun i hi => absurd hi (by omega))
  simp only [hτ, Nat.lt_one_iff, ite_true, rbmWalk_zero, sub_self, Real.exp_zero, one_mul,
    rbmInvDerivExt, Nat.sub_zero]
  simp

end KPZIdentification.RBM.Formula

end
