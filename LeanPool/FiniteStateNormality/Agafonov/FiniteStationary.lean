/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stationary probabilities of finite irreducible stochastic matrices

The argument uses the compact probability simplex and Cesàro averages.
It applies to periodic chains. No stationary vector or convergence theorem
is assumed as an input.
-/

@[expose] public section


namespace Agafonov
open scoped BigOperators Matrix
open Filter Topology

namespace MatrixNormality.ClassifierMachine

/-- Finite real probability vectors, with membership expressed directly in terms
of their coordinates. -/
def probabilitySimplex (Q : Type*) [Fintype Q] : Set (Q → ℝ) :=
  {f | (∀ q, 0 ≤ f q) ∧ ∑ q, f q = 1}

private theorem probabilitySimplex_range (Q : Type*) [Fintype Q] :
    probabilitySimplex Q =
      Set.range (fun t : Convexity.StdSimplex ℝ Q => (t.weights : Q → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext f
  simp only [probabilitySimplex, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- The probability vectors form a closed subset of the coordinate space. -/
theorem isClosed_probabilitySimplex (Q : Type*) [Fintype Q] :
    IsClosed (probabilitySimplex Q) := by
  rw [probabilitySimplex_range]
  exact (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ Q).isClosed_range

/-- The probability vectors form a compact subset of the coordinate space. -/
theorem isCompact_probabilitySimplex (Q : Type*) [Fintype Q] :
    IsCompact (probabilitySimplex Q) := by
  rw [probabilitySimplex_range]
  exact isCompact_range
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Q).continuous

end MatrixNormality.ClassifierMachine

namespace FiniteMarkov
variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable {P : Matrix Q Q ℝ}

/-- A stationary probability vector, in Mathlib's standard simplex. -/
def IsStationary (P : Matrix Q Q ℝ) (π : Q → ℝ) : Prop :=
  π ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex Q ∧ π ᵥ* P = π

theorem stationary_pow {v : Q → ℝ} (hv : v ᵥ* P = v) (n : ℕ) :
    v ᵥ* P ^ n = v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hv]

omit [DecidableEq Q] in
/-- A nonnegative stationary vector with a zero coordinate vanishes everywhere. -/
theorem eq_zero_of_stationary_zero (hP : P.IsIrreducible)
    {v : Q → ℝ} (hv : ∀ q, 0 ≤ v q) (hstat : v ᵥ* P = v)
    {r : Q} (hr : v r = 0) : v = 0 := by
  classical
  funext q
  obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg).mp hP q r
  have heq : ∑ s, v s * (P ^ n) s r = 0 := by
    simpa [Matrix.vecMul, dotProduct, hr] using congrFun (stationary_pow hstat n) r
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun s _ => mul_nonneg (hv s) (Matrix.pow_apply_nonneg hP.nonneg n s r))).mp heq
  exact (mul_eq_zero.mp (hz q (Finset.mem_univ q))).resolve_right (ne_of_gt hn)

omit [DecidableEq Q] in
theorem IsStationary.pos (hP : P.IsIrreducible) {π : Q → ℝ}
    (hπ : IsStationary P π) (q : Q) : 0 < π q := by
  classical
  by_contra h
  have hzero : π = 0 := eq_zero_of_stationary_zero hP hπ.1.1 hπ.2
    (le_antisymm (le_of_not_gt h) (hπ.1.1 q))
  have := hπ.1.2
  simp [hzero] at this

omit [DecidableEq Q] in
/-- Ratio minimization proves uniqueness without an aperiodicity assumption. -/
theorem IsStationary.unique (hP : P.IsIrreducible) {π ρ : Q → ℝ}
    (hπ : IsStationary P π) (hρ : IsStationary P ρ) : π = ρ := by
  classical
  have hne : (Finset.univ : Finset Q).Nonempty := by
    by_contra h
    have hz : (Finset.univ : Finset Q) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have := hπ.1.2
    simp [hz] at this
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ (fun q => ρ q / π q) hne
  let c := ρ r / π r
  let v : Q → ℝ := ρ - c • π
  have hv : ∀ q, 0 ≤ v q := by
    intro q
    have h := (le_div_iff₀ (hπ.pos hP q)).mp (hr q (Finset.mem_univ q))
    dsimp [v, c]
    linarith
  have hstat : v ᵥ* P = v := by
    simp only [v, Matrix.sub_vecMul, Matrix.smul_vecMul, hπ.2, hρ.2]
  have hvr : v r = 0 := by
    dsimp [v, c]
    simp [ne_of_gt (hπ.pos hP r)]
  have hzero := eq_zero_of_stationary_zero hP hv hstat hvr
  have heq : ρ = c • π := by
    exact sub_eq_zero.mp hzero
  have hc : c = 1 := by
    have h := hρ.1.2
    rw [heq] at h
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hπ.1.2, mul_one] using h
  simpa [hc] using heq.symm

/-- Cesàro averages use `n+1` terms, avoiding an artificial exceptional zero row. -/
noncomputable def cesaroRow (P : Matrix Q Q ℝ) (q : Q) (n : ℕ) : Q → ℝ :=
  fun r => (∑ k ∈ Finset.range (n + 1), (P ^ k) q r) / (n + 1)

theorem cesaroRow_mem (hP : P ∈ Matrix.rowStochastic ℝ Q) (q : Q) (n : ℕ) :
    cesaroRow P q n ∈ Agafonov.MatrixNormality.ClassifierMachine.probabilitySimplex Q := by
  constructor
  · intro r
    exact div_nonneg (Finset.sum_nonneg fun k _ =>
      Matrix.nonneg_of_mem_rowStochastic ((Matrix.rowStochastic ℝ Q).pow_mem hP k))
      (by positivity)
  · dsimp [cesaroRow]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [Matrix.sum_row_of_mem_rowStochastic ((Matrix.rowStochastic ℝ Q).pow_mem hP _)]
    simp [ne_of_gt (by positivity : (0 : ℝ) < n + 1)]

/-- The failure of a finite Cesàro average to be stationary is a boundary term. -/
theorem cesaroRow_defect (P : Matrix Q Q ℝ) (q : Q) (n : ℕ) (r : Q) :
    (cesaroRow P q n ᵥ* P) r - cesaroRow P q n r =
      ((P ^ (n + 1)) q r - (1 : Matrix Q Q ℝ) q r) / (n + 1) := by
  dsimp [cesaroRow, Matrix.vecMul, dotProduct]
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Matrix.mul_apply, ← pow_succ]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  have htel := Finset.sum_range_sub (fun k => (P ^ k) q r) (n + 1)
  rw [htel]
  simp

/-- Every coordinate of the stationarity defect tends to zero. -/
theorem cesaroRow_defect_tendsto (hP : P ∈ Matrix.rowStochastic ℝ Q) (q r : Q) :
    Tendsto (fun n => (cesaroRow P q n ᵥ* P) r - cesaroRow P q n r)
      atTop (𝓝 0) := by
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero_norm' (Filter.Eventually.of_forall fun n => ?_) hzero
  rw [cesaroRow_defect, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hpow := (Matrix.rowStochastic ℝ Q).pow_mem hP (n + 1)
  have hId := (Matrix.rowStochastic ℝ Q).one_mem
  exact abs_sub_le_iff.mpr ⟨by linarith [Matrix.le_one_of_mem_rowStochastic hpow (i := q) (j := r),
    Matrix.nonneg_of_mem_rowStochastic hId (i := q) (j := r)],
    by linarith [Matrix.le_one_of_mem_rowStochastic hId (i := q) (j := r),
      Matrix.nonneg_of_mem_rowStochastic hpow (i := q) (j := r)]⟩

/-- A convergent subsequence of Cesàro rows has a stationary limit. -/
theorem stationary_of_cesaroRow_tendsto (hP : P ∈ Matrix.rowStochastic ℝ Q)
    (q : Q) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) {π : Q → ℝ}
    (hπ : Tendsto (fun n => cesaroRow P q (f n)) atTop (𝓝 π)) :
    IsStationary P π := by
  refine ⟨(Agafonov.MatrixNormality.ClassifierMachine.isClosed_probabilitySimplex
    Q).mem_of_tendsto hπ
    (Filter.Eventually.of_forall fun n => cesaroRow_mem hP q (f n)), ?_⟩
  funext r
  have hv : Tendsto (fun n => (cesaroRow P q (f n) ᵥ* P) r)
      atTop (𝓝 ((π ᵥ* P) r)) := by
    exact tendsto_finsetSum _ (fun s _ => (hπ.apply_nhds s).mul_const (P s r))
  have hd := hv.sub (hπ.apply_nhds r)
  have hz := (cesaroRow_defect_tendsto hP q r).comp hf
  exact sub_eq_zero.mp (tendsto_nhds_unique hd hz)

/-- Every finite stochastic matrix has a stationary probability, reducible or not. -/
theorem exists_stationary [Nonempty Q] (hP : P ∈ Matrix.rowStochastic ℝ Q) :
    ∃ π, IsStationary P π := by
  let q : Q := Classical.arbitrary Q
  obtain ⟨π, _, f, hf, hπ⟩ :=
    (Agafonov.MatrixNormality.ClassifierMachine.isCompact_probabilitySimplex Q).tendsto_subseq
    (fun n => cesaroRow_mem hP q n)
  exact ⟨π, stationary_of_cesaroRow_tendsto hP q hf.tendsto_atTop hπ⟩

/-- The finite irreducible stationary law exists, is positive, and is unique. -/
theorem exists_unique_stationary [Nonempty Q]
    (hP : P ∈ Matrix.rowStochastic ℝ Q) (hirr : P.IsIrreducible) :
    ∃! π, IsStationary P π := by
  obtain ⟨π, hπ⟩ := exists_stationary hP
  exact ⟨π, hπ, fun ρ hρ => hρ.unique hirr hπ⟩

/-- Cesàro rows converge from every initial state, including for periodic chains. -/
theorem cesaroRow_tendsto (hP : P ∈ Matrix.rowStochastic ℝ Q)
    (hirr : P.IsIrreducible) {π : Q → ℝ} (hπ : IsStationary P π) (q : Q) :
    Tendsto (cesaroRow P q) atTop (𝓝 π) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ, _, ms, hms, hρ⟩ :=
    (Agafonov.MatrixNormality.ClassifierMachine.isCompact_probabilitySimplex Q).tendsto_subseq
    (fun n => cesaroRow_mem hP q (ns n))
  have hstat := stationary_of_cesaroRow_tendsto hP q (hns.comp hms.tendsto_atTop) hρ
  have heq := hstat.unique hirr hπ
  exact ⟨ms, heq ▸ hρ⟩

/-- Pre-read indexing: the average of powers `0, ..., n-1` has the same limit. -/
theorem cesaro_zero_tendsto (hP : P ∈ Matrix.rowStochastic ℝ Q)
    (hirr : P.IsIrreducible) {π : Q → ℝ} (hπ : IsStationary P π) (q r : Q) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (P ^ k) q r) / n)
      atTop (𝓝 (π r)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [cesaroRow, Nat.cast_add, Nat.cast_one] using
    (cesaroRow_tendsto hP hirr hπ q).apply_nhds r

/-- Exact Schnorr--Stimm page 352 indexing: powers `1, ..., n`, divided by `n`. -/
theorem cesaro_one_tendsto (hP : P ∈ Matrix.rowStochastic ℝ Q)
    (hirr : P.IsIrreducible) {π : Q → ℝ} (hπ : IsStationary P π) (q r : Q) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (P ^ (k + 1)) q r) / n)
      atTop (𝓝 (π r)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hv : Tendsto (fun n => (cesaroRow P q n ᵥ* P) r)
      atTop (𝓝 ((π ᵥ* P) r)) := by
    exact tendsto_finsetSum _ (fun s _ =>
      ((cesaroRow_tendsto hP hirr hπ q).apply_nhds s).mul_const (P s r))
  rw [hπ.2] at hv
  convert hv using 1
  funext n
  dsimp [cesaroRow, Matrix.vecMul, dotProduct]
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Matrix.mul_apply, ← pow_succ]
  simp only [Nat.cast_add, Nat.cast_one]

end FiniteMarkov
end Agafonov
