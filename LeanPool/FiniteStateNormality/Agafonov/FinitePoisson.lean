/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FiniteStationary
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The finite Poisson equation supplies bounded martingale differences for occupation counts. -/

@[expose] public section


namespace Agafonov.FiniteMarkov
open scoped BigOperators Matrix
open Filter Topology
variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable {P : Matrix Q Q ℝ} {π : Q → ℝ}

theorem harmonic_pow {v : Q → ℝ} (hv : P *ᵥ v = v) (n : ℕ) :
    P ^ n *ᵥ v = v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, ih]

/-- Irreducible stochastic matrices have only constant harmonic functions. -/
theorem harmonic_eq_stationary_mean
    (hP : P ∈ Matrix.rowStochastic ℝ Q) (hirr : P.IsIrreducible)
    (hπ : IsStationary P π) {v : Q → ℝ} (hv : P *ᵥ v = v) (q : Q) :
    v q = ∑ r, π r * v r := by
  have hlim : Tendsto (fun n => ∑ r, cesaroRow P q n r * v r)
      atTop (𝓝 (∑ r, π r * v r)) :=
    tendsto_finsetSum _ (fun r _ =>
      ((cesaroRow_tendsto hP hirr hπ q).apply_nhds r).mul_const (v r))
  have heq (n : ℕ) : (∑ r, cesaroRow P q n r * v r) = v q := by
    simp only [cesaroRow, div_mul_eq_mul_div, Finset.sum_mul]
    rw [← Finset.sum_div, Finset.sum_comm]
    change (∑ k ∈ Finset.range (n + 1), (P ^ k *ᵥ v) q) / (n + 1) = v q
    simp_rw [harmonic_pow hv]
    simp [ne_of_gt (by positivity : (0 : ℝ) < n + 1)]
  simp_rw [heq] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds).symm

omit [DecidableEq Q] in
/-- Mean with respect to a stationary law is preserved by the transition operator. -/
theorem stationary_mean_mulVec (hπ : IsStationary P π) (v : Q → ℝ) :
    ∑ q, π q * (P *ᵥ v) q = ∑ q, π q * v q := by
  simpa only [dotProduct] using (Matrix.dotProduct_mulVec π P v).trans
    (congrArg (fun u => dotProduct u v) hπ.2)

/-- A centered observable on a finite irreducible chain has a Poisson solution. -/
theorem exists_poisson_solution
    (hP : P ∈ Matrix.rowStochastic ℝ Q) (hirr : P.IsIrreducible)
    (hπ : IsStationary P π) (f : Q → ℝ) (hf : ∑ q, π q * f q = 0) :
    ∃ g : Q → ℝ, g - P *ᵥ g = f := by
  let J : Matrix Q Q ℝ := fun _ r => π r
  let A : Matrix Q Q ℝ := 1 - P + J
  have hA (g : Q → ℝ) (q : Q) :
      (A *ᵥ g) q = g q - (P *ᵥ g) q + ∑ r, π r * g r := by
    dsimp only [A]
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    rfl
  have hmean (g : Q → ℝ) :
      (∑ q, π q * (A *ᵥ g) q) = ∑ q, π q * g q := by
    simp_rw [hA, mul_add, mul_sub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, stationary_mean_mulVec hπ]
    rw [sub_self, zero_add, ← Finset.sum_mul, hπ.1.2, one_mul]
  have hker : ∀ g : Q → ℝ, A *ᵥ g = 0 → g = 0 := by
    intro g hg
    have hm : ∑ q, π q * g q = 0 := by
      rw [← hmean g, hg]
      simp
    have hh : P *ᵥ g = g := by
      funext q
      have he := congrFun hg q
      rw [hA, hm] at he
      simp only [Pi.zero_apply, add_zero] at he
      linarith
    funext q
    exact (harmonic_eq_stationary_mean hP hirr hπ hh q).trans hm
  have hinj : Function.Injective A.mulVecLin :=
    LinearMap.ker_eq_bot.mp ((Matrix.ker_mulVecLin_eq_bot_iff).mpr hker)
  obtain ⟨g, hg⟩ := (LinearMap.surjective_of_injective hinj) f
  change A *ᵥ g = f at hg
  have hm : ∑ q, π q * g q = 0 := by
    rw [← hmean g, hg, hf]
  refine ⟨g, ?_⟩
  funext q
  have he := congrFun hg q
  simpa only [hA, hm, add_zero, Pi.sub_apply] using he

end Agafonov.FiniteMarkov
