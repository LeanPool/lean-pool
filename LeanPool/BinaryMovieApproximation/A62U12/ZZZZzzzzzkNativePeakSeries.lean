/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzjOriginalWindow
public import LeanPool.BinaryMovieApproximation.A62U12.PThreeBins

/-! The coefficient sequence of the exponential shift is computed from
the original killed generator, not an observed-time Erlang replacement. -/

@[expose] public section
noncomputable section



namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal
variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] (P : Passage B E)
/-- Shift the killed generator by a scalar multiple of the identity. -/
def positiveShift (Λ : ℝ) : Mat B := killedQ P+Λ • 1
theorem positiveShift_nn (Λ : ℝ) (peak : ∀ i, loss P i ≤ Λ) : positiveM (positiveShift P Λ) := by
  intro i j;by_cases e : i=j
  · subst j;simp [positiveShift,killedQ];linarith [peak i,P.q0 i i]
  · simp [positiveShift,killedQ,e,P.q0]
/-- Linear functional giving the gate-selected exit payoff after applying a matrix to the
initial row. -/
def testGate (g : B → E → ℝ) : Mat B →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => ∑ i, ∑ e, (∑ j, P.a j * M j i) * P.out i e * g i e
      map_add' := by intro M N; simp [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro v M
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
          RingHom.id_apply]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro e _
        apply Finset.sum_congr rfl; intro j _; ring }
omit [DecidableEq B] in
theorem testGate_pos (g : B → E → ℝ) (hg : ∀ i e, 0 ≤ g i e) {M : Mat B} (hM : positiveM M) :
    0 ≤ testGate P g M := by
  exact
    Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun e _ =>
        mul_nonneg
          (mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (P.a0 j) (hM j i))
            (P.out0 i e))
          (hg i e)
/-- Coefficient obtained by evaluating the gate on the nth shifted-generator power and dividing
by `n!`. -/
def nativeCoeff (Λ : ℝ) (g : B → E → ℝ) (n : ℕ) :=
  (n.factorial : ℝ)⁻¹ * testGate P g (positiveShift P Λ ^ n)
theorem nativeCoeff_nn (Λ : ℝ) (peak : ∀ i, loss P i ≤ Λ) (g : B → E → ℝ)
    (hg : ∀ i e, 0 ≤ g i e) (n : ℕ) : 0 ≤ nativeCoeff P Λ g n := by
  unfold nativeCoeff; apply mul_nonneg (by positivity); apply testGate_pos P g hg
  induction n with
  | zero => simp only [pow_zero, positiveM, Matrix.one_apply]; intros; split <;> norm_num
  | succ n ih => rw [pow_succ]; exact nonneg_compose ih (positiveShift_nn P Λ peak)
theorem nativeCoeff_sum (Λ : ℝ) (g : B → E → ℝ) (t : ℝ) :
    HasSum (fun n => nativeCoeff P Λ g n * t ^ n) (Real.exp (Λ * t) * successDensity P g t) := by
  have hh := (propM_hasSum (positiveShift P Λ) t).mapL (testGate P g)
  have sh : t • positiveShift P Λ = t • killedQ P + (Λ * t) • (1 : Mat B) := by
    simp [positiveShift, smul_add, smul_smul, mul_comm]
  have val :
    testGate P g (propM (positiveShift P Λ) t) = Real.exp (Λ * t) * successDensity P g t := by
    unfold propM
    rw [sh, exp_shift, map_smul, smul_eq_mul]
    rfl
  rw [val] at hh
  apply hh.congr_fun; intro n
  simp only [nativeCoeff, map_smul, smul_pow, smul_eq_mul]; ring
theorem native_erl (Λ : ℝ) (g : B → E → ℝ) (t : ℝ) :
    A62U12.ErlangMark (nativeCoeff P Λ g) Λ t = successDensity P g t := by
  rw [A62U12.ErlangMark, (nativeCoeff_sum P Λ g t).tsum_eq, ← mul_assoc, ← Real.exp_add]
  simp
theorem actual_geometric_bins (Λ : ℝ) (peak : ∀ i, loss P i ≤ Λ) (hΛ : 0 ≤ Λ) (g : B → E → ℝ)
    (hg : ∀ i e, g i e ∈ Icc 0 1) {b q : ℝ} (hb : 0 < b) (hq : 1 < q) :
    (∫ t in b..b * q, successDensity P g t) ^ 2 ≤
      Real.exp (Λ * b * (q - 1) ^ 2) * (∫ t in b / q..b, successDensity P g t) *
        (∫ t in b * q..b * q ^ 2, successDensity P g t) := by
  apply A62U12.geometric_three_bins _ hb hq hΛ
  · exact continuous_iff_continuousAt.mpr fun t => (success_slope P g t).continuousAt
  · intro t ht; exact (success_le_exit P g hg t ht.le).1
  · intro t ht; have hq0 : 0 < q := by linarith
    simpa only [native_erl] using
      A62U12.erlang_density_midpoint (nativeCoeff P Λ g)
        (nativeCoeff_nn P Λ peak g (fun i e => (hg i e).1)) Λ ht hq0
        (fun s _ => (nativeCoeff_sum P Λ g s).summable)
end A62U12.Ideal
