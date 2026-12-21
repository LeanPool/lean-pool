/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Defs
public import Mathlib.LinearAlgebra.Lagrange
import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Hermite
import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.Hitting
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# `e^{−t∂²/2}` commutes with the walk expectation

Step (ii) of the assembly of NQR Thm 2.1 from Thm 5.1 (PK4 memo §3.3): for ordered data and
`η ≠ X₀(1)`,
`E_{B₀ = η}[e^{η − B_τ} bar(ψ)_{n−τ−1}(t, B_τ − z) 1_{τ < n}] =
∑_{k < n} ∂^{−(n−k)}(η, X₀(n−k)) Φ^n_k(z)`,
the right side being `e^{−t∂²/2}` applied to `G_{0,n}(η, ·)`.

For each sample the payoff of Prop. 5.7 is a polynomial in `z` of degree `< n`. On such
polynomials `Q ↦ (e^{−t∂²/2} Q)(z)` is a fixed finite combination of the values
`Q(0), …, Q(n − 1)` (Lagrange interpolation), so it commutes with the expectation as soon as the
payoffs at the nodes are integrable. They are bounded: `X₀(n) ≤ B_τ ≤ η` on `τ < n`.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Set
open scoped BigOperators

namespace KPZIdentification.RBM.KernelIdentity

open KPZIdentification.RBM.Formula KPZIdentification.RBM.TasepLimit

theorem rbmHeatPoly_sum (s : ℝ) {ι : Type*} (S : Finset ι) (f : ι → ℝ[X]) :
    rbmHeatPoly s (∑ i ∈ S, f i) = ∑ i ∈ S, rbmHeatPoly s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using rbmHeatPoly_C s 0
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rbmHeatPoly_add, ih]

/-- On polynomials of degree `< n`, `Q ↦ (e^{(s/2)∂²} Q)(z)` is a combination of the values of `Q`
at `0, …, n − 1`. -/
theorem eval_rbmHeatPoly_eq_sum_nodes (s z : ℝ) {n : ℕ} {Q : ℝ[X]} (hQ : Q.degree < n) :
    (rbmHeatPoly s Q).eval z = ∑ i ∈ Finset.range n, Q.eval (i : ℝ) *
      (rbmHeatPoly s (Lagrange.basis (Finset.range n) (fun i : ℕ => (i : ℝ)) i)).eval z := by
  have h := Lagrange.eq_interpolate (s := Finset.range n) (v := fun i : ℕ => (i : ℝ))
    (Nat.cast_injective.injOn) (by rwa [Finset.card_range])
  conv_lhs => rw [h, Lagrange.interpolate_apply, rbmHeatPoly_sum, eval_finsetSum]
  simp only [rbmHeatPoly_C_mul, eval_mul, eval_C]

private theorem walk_le {m : ℕ} (x : ℝ) {ω : Fin m → ℝ} (hω : ∀ i, 0 ≤ ω i) (j : ℕ) :
    rbmWalk x ω j ≤ x := by
  unfold rbmWalk
  have : 0 ≤ ∑ i : Fin m, if (i : ℕ) < j then ω i else 0 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hω i]
  linarith

private theorem ae_steps_nonneg (m : ℕ) : ∀ᵐ ω ∂rbmExpSteps m, ∀ i, 0 ≤ ω i := by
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

private theorem exists_bound_on_Icc (f : ℕ → ℝ → ℝ) (hf : ∀ j, Continuous (f j)) (a b : ℝ)
    (n : ℕ) : ∃ M, 0 ≤ M ∧ ∀ j < n, ∀ y ∈ Icc a b, |f j y| ≤ M := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (hf n).continuousOn
    refine ⟨max M C, le_max_of_le_left hM0, fun j hj y hy => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact (hM j hj y hy).trans (le_max_left _ _)
    · exact (hC y hy).trans (le_max_right _ _)

/-- For ordered data, stopped payoffs that are continuous in the position are integrable: on
`τ < n` the walk stops in `[X₀(n), η]`. -/
theorem integrable_rbmHitPayoff_of_continuous {X0 : ℕ → ℝ} {n : ℕ}
    (hX : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → X0 j ≤ X0 i) (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, Continuous (f j)) (η : ℝ) :
    Integrable (fun ω => rbmHitPayoff X0 f η ω) (rbmExpSteps n) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_Icc f hf (X0 n) η n
  refine Integrable.of_bound ((measurable_rbmHitPayoff n X0 f fun j => (hf j).measurable).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable M ?_
  filter_upwards [ae_steps_nonneg n] with ω hω
  rw [Real.norm_eq_abs]
  simp only [rbmHitPayoff]
  split_ifs with hτ
  · exact hM _ hτ _ ⟨(hX _ n (by omega) (by omega) le_rfl).trans (rbmHitTime_spec X0 η ω hτ),
      walk_le η hω _⟩
  · simpa using hM0

/-- The payoff of NQR Prop. 5.7 at the point `x₂`. -/
private noncomputable def gPayoff (n : ℕ) (η x₂ : ℝ) (j : ℕ) (b : ℝ) : ℝ :=
  Real.exp (η - b) * rbmInvDerivExt (n - j) b x₂

private theorem continuous_gPayoff (n : ℕ) (η x₂ : ℝ) (j : ℕ) :
    Continuous (gPayoff n η x₂ j) := by
  unfold gPayoff rbmInvDerivExt
  fun_prop

/-- For one sample, `bar(ψ)_{n−τ−1}` is the node combination of the payoffs of Prop. 5.7. -/
private theorem hermitePsiBar_eq_sum_nodes {t : ℝ} (ht : 0 < t) {n j : ℕ} (hj : j < n)
    (b z : ℝ) :
    rbmHermitePsiBar t (n - j - 1) (b - z) =
      ∑ i ∈ Finset.range n, rbmInvDerivExt (n - j) b (i : ℝ) *
        (rbmHeatPoly (-t) (Lagrange.basis (Finset.range n) (fun i : ℕ => (i : ℝ)) i)).eval z := by
  have hdeg : (C (((n - j - 1).factorial : ℝ)⁻¹) * (C b - X) ^ (n - j - 1)).degree <
      ((n : ℕ) : WithBot ℕ) := by
    refine (degree_le_natDegree).trans_lt (Nat.cast_lt.mpr ?_)
    have h1 : (C b - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have h2 := (natDegree_C_mul_le (((n - j - 1).factorial : ℝ)⁻¹)
      ((C b - X) ^ (n - j - 1))).trans (natDegree_pow_le_of_le (n - j - 1) h1)
    omega
  rw [← eval_rbmHeatPoly_invDerivExt ht, eval_rbmHeatPoly_eq_sum_nodes (-t) z hdeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_invDerivExt_poly, Nat.sub_add_cancel (by omega)]

/-- Step (ii): for ordered data and `η ≠ X₀(1)`, the hitting expectation of NQR (2.2) is
`e^{−t∂²/2} G_{0,n}(η, ·)`, expanded in the `Φ^n_k`. -/
theorem rbmHitExpect_eq_sum {X0 : ℕ → ℝ} {n : ℕ}
    (hX : ∀ i j, 1 ≤ i → i ≤ j → j ≤ n → X0 j ≤ X0 i) {t : ℝ} (ht : 0 < t) {η : ℝ}
    (hη : η ≠ X0 1) (z : ℝ) :
    rbmHitExpect X0 t n η z = ∑ k ∈ Finset.range n,
      rbmInvDeriv (n - k) η (X0 (n - k)) * (rbmPhi X0 t n k).eval z := by
  set Q : ℝ[X] := ∑ k ∈ Finset.range n, C (rbmInvDeriv (n - k) η (X0 (n - k))) * rbmH X0 n k 0
  have hQdeg : Q.degree < ((n : ℕ) : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_)
    intro k hk
    refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
    have h1 := (natDegree_C_mul_le (rbmInvDeriv (n - k) η (X0 (n - k))) (rbmH X0 n k 0)).trans
      (natDegree_rbmH X0 n k 0)
    have h2 := Finset.mem_range.mp hk
    omega
  have hQeval (y : ℝ) : Q.eval y = rbmG X0 n η y := by
    simp only [Q, rbmG, eval_finsetSum, eval_mul, eval_C]
  have hR : ∑ k ∈ Finset.range n, rbmInvDeriv (n - k) η (X0 (n - k)) * (rbmPhi X0 t n k).eval z =
      (rbmHeatPoly (-t) Q).eval z := by
    simp only [Q, rbmHeatPoly_sum, rbmHeatPoly_C_mul, eval_finsetSum, eval_mul, eval_C, rbmPhi]
  rw [hR, eval_rbmHeatPoly_eq_sum_nodes (-t) z hQdeg]
  have hG (i : ℕ) : Q.eval (i : ℝ) =
      ∫ ω, rbmHitPayoff X0 (gPayoff n η i) η ω ∂rbmExpSteps n := by
    rw [hQeval, rbmG_eq_integral_hitting X0 n hX η i hη]
    rfl
  simp only [hG, ← integral_mul_const]
  rw [← integral_finsetSum _ fun (i : ℕ) _ =>
    (integrable_rbmHitPayoff_of_continuous hX _ (continuous_gPayoff n η i) η).mul_const _]
  unfold rbmHitExpect
  congr 1
  funext ω
  unfold rbmHitPayoff
  split_ifs with hτ
  · rw [hermitePsiBar_eq_sum_nodes ht hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gPayoff, mul_assoc]
  · simp

end KPZIdentification.RBM.KernelIdentity

end
