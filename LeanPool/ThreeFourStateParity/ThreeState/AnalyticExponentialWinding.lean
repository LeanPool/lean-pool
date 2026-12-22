/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.AnnularPhaseTopology

public import LeanPool.FixedTargetFourierLimits.ExpSpectralMapping

public import LeanPool.FixedTargetFourierLimits.WindingPolyObstruction

public import Mathlib.Analysis.Analytic.IsolatedZeros

public import Mathlib.Topology.Compactness.Lindelof

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # C.4: analytic exponential eigenvalues on the annulus -/

@[expose] public section

noncomputable section
open Filter Set Polynomial Matrix
open scoped Topology Norms.Operator BigOperators

namespace C153.C4
open C153.AnnularLogLift C153.AnnularPhaseTopology
open C153.ExpSpectralMapping C153.WindingPolyObstruction

/-- The annular phase loop uses a base-point normalization only for its winding.
The generator and the scalar in the determinant relation below are not rescaled. -/
def normalized (p : ℂ → ℂ) (z : ℂ) : ℂ := p z / p 1

theorem normalized_analytic {ρ : ℝ} {p : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (annulus ρ)) :
    AnalyticOnNhd ℂ (normalized p) (annulus ρ) :=
  fun z hz => (hp z hz).mul (analyticAt_const (v := (p 1)⁻¹))

theorem normalized_ne_zero {ρ : ℝ} {p : ℂ → ℂ} (hρ : 0 < ρ)
    (hp0 : ∀ z ∈ annulus ρ, p z ≠ 0) :
    ∀ z ∈ annulus ρ, normalized p z ≠ 0 :=
  fun z hz => div_ne_zero (hp0 z hz) (hp0 1 (one_mem_annulus hρ))

theorem normalized_one {ρ : ℝ} {p : ℂ → ℂ} (hρ : 0 < ρ)
    (hp0 : ∀ z ∈ annulus ρ, p z ≠ 0) : normalized p 1 = 1 :=
  div_self (hp0 1 (one_mem_annulus hρ))

/-- Winding of the annular scalar with its actual phase changes around the center
circle; normalization anchors the loop, not the eigenvalue equation. -/
def annularWinding {ρ : ℝ} (hρ : 0 < ρ) (p : ℂ → ℂ)
    (hp : AnalyticOnNhd ℂ p (annulus ρ))
    (hp0 : ∀ z ∈ annulus ρ, p z ≠ 0) : ℤ :=
  winding hρ (normalized p) (normalized_analytic hp).continuousOn
    (normalized_ne_zero hρ hp0) (normalized_one hρ hp0)

/-- The normalized analytic lift is recovered as an analytic logarithm for
the original p, by adding back the constant logarithm of the base value.
The integer deck increment is the actual topological winding. -/
theorem actual_log_with_winding {ρ : ℝ} (hρ : 0 < ρ) (p : ℂ → ℂ)
    (hp : AnalyticOnNhd ℂ p (annulus ρ))
    (hp0 : ∀ z ∈ annulus ρ, p z ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (strip ρ) ∧ L 0 = Complex.log (p 1) ∧
      (∀ t ∈ strip ρ, Complex.exp (L t) = p (Complex.exp t)) ∧
      (∀ t ∈ strip ρ, ∀ b : ℤ,
        L (t + b • period) = L t + b • (annularWinding hρ p hp hp0 • period)) := by
  have h1 := hp0 1 (one_mem_annulus hρ)
  obtain ⟨N, hN, hN0, hNexp⟩ := exists_normalized_analytic_lift hρ (normalized p)
    (normalized_analytic hp) (normalized_ne_zero hρ hp0) (normalized_one hρ hp0)
  obtain ⟨w, hw⟩ := exists_integer_deck_increment hρ (normalized p) N hN.continuousOn hNexp
  have hw₁ : N period = w • period := by
    simpa [hN0] using hw 0 (zero_mem_strip hρ) (1 : ℤ)
  have hread : annularWinding hρ p hp hp0 = w :=
    winding_eq_deck_integer hρ (normalized p) (normalized_analytic hp).continuousOn
      (normalized_ne_zero hρ hp0) (normalized_one hρ hp0)
      N hN.continuousOn hN0 hNexp w hw₁
  refine ⟨fun t => N t + Complex.log (p 1), ?_, by simp [hN0], ?_, ?_⟩
  · intro t ht
    exact (hN t ht).add analyticAt_const
  · intro t ht
    rw [Complex.exp_add, hNexp t ht, Complex.exp_log h1]
    exact div_mul_cancel₀ _ h1
  · intro t ht b
    dsimp only
    rw [hw t ht b, hread]
    abel

private theorem strip_not_countable {ρ : ℝ} (hρ : 0 < ρ) : ¬ (strip ρ).Countable := by
  intro h
  let f : ℝ → ℂ := fun y => ⟨0, y⟩
  have hf : Function.Injective f := fun _ _ e => congrArg Complex.im e
  have hpre := h.preimage hf
  apply Set.not_countable_univ (α := ℝ)
  apply hpre.mono
  intro x _
  change -ρ < (0 : ℝ) ∧ (0 : ℝ) < ρ
  exact ⟨neg_lt_zero.mpr hρ, hρ⟩

/-- A countable analytic covering by zero sets on the connected strip supplies
one determinant branch vanishing everywhere. The integer need not be chosen
continuously or pointwise from the approximate roots. -/
theorem one_global_analytic_zero {ρ : ℝ} (hρ : 0 < ρ)
    (f : ℤ → ℂ → ℂ) (hf : ∀ k, AnalyticOnNhd ℂ (f k) (strip ρ))
    (hcover : ∀ t ∈ strip ρ, ∃ k, f k t = 0) :
    ∃ k, Set.EqOn (f k) 0 (strip ρ) := by
  classical
  by_contra hnone
  let S : ℤ → Set ℂ := fun k => {t | t ∈ strip ρ ∧ f k t = 0}
  have hdis (k : ℤ) : IsDiscrete (S k) := by
    rw [isDiscrete_iff_nhdsNE]
    intro t ht
    by_contra hnb
    have hfreq : ∃ᶠ y in 𝓝[≠] t, y ∈ S k :=
      frequently_mem_iff_neBot.mpr ⟨hnb⟩
    have hzero : ∃ᶠ y in 𝓝[≠] t, f k y = 0 := hfreq.mono fun _ hy => hy.2
    exact hnone ⟨k, (hf k).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (strip_convex ρ).isPreconnected ht.1 hzero⟩
  have hcts (k : ℤ) : (S k).Countable :=
    (IsLindelof.of_coe : IsLindelof (S k)).countable_of_isDiscrete (hdis k)
  apply strip_not_countable hρ
  apply (Set.countable_iUnion hcts).mono
  intro t ht
  obtain ⟨k, hk⟩ := hcover t ht
  exact Set.mem_iUnion.mpr ⟨k, ht, hk⟩

/-- Analyticity of the actual determinant branch, with arbitrary analytic
matrix entries, not only fixed finite Laurent-polynomial entries. -/
def branchDet {q : ℕ} (G : ℂ → Matrix (Fin q) (Fin q) ℂ)
    (L : ℂ → ℂ) (k : ℤ) (t : ℂ) : ℂ :=
  (Matrix.scalar (Fin q) (L t + k • period) - G (Complex.exp t)).det

theorem branchDet_analytic {q : ℕ} {ρ : ℝ}
    (G : ℂ → Matrix (Fin q) (Fin q) ℂ) (L : ℂ → ℂ)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (annulus ρ))
    (hL : AnalyticOnNhd ℂ L (strip ρ)) (k : ℤ) :
    AnalyticOnNhd ℂ (branchDet G L k) (strip ρ) := by
  intro t ht
  have hg (i j : Fin q) :
      AnalyticAt ℂ (fun t => G (Complex.exp t) i j) t :=
    (hG i j _ (exp_mem_annulus ht)).comp (analyticAt_id.cexp)
  have hE (i j : Fin q) :
      AnalyticAt ℂ (fun u =>
        (Matrix.scalar (Fin q) (L u + k • period) - G (Complex.exp u)) i j) t := by
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      exact ((hL t ht).add analyticAt_const).sub (hg i i)
    · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, zero_sub]
      exact (hg i j).neg
  change AnalyticAt ℂ (fun u =>
    (Matrix.scalar (Fin q) (L u + k • period) - G (Complex.exp u)).det) t
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  exact hE (σ i) i

theorem branchDet_zero_iff {q : ℕ}
    (G : ℂ → Matrix (Fin q) (Fin q) ℂ) (L : ℂ → ℂ) (k : ℤ) (t : ℂ) :
    branchDet G L k t = 0 ↔ (G (Complex.exp t)).charpoly.IsRoot (L t + k • period) := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, branchDet]

/-- C.4, analytic exponential eigenvalue: for the actual, not normalized,
scalar p in det(pI-exp G)=0, the topological winding is zero. -/
theorem analytic_exp_eigenvalue_winding_zero {q : ℕ} [NeZero q] {ρ : ℝ}
    (hρ : 0 < ρ) (G : ℂ → Matrix (Fin q) (Fin q) ℂ) (p : ℂ → ℂ)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (annulus ρ))
    (hp : AnalyticOnNhd ℂ p (annulus ρ)) (hp0 : ∀ z ∈ annulus ρ, p z ≠ 0)
    (he : ∀ z ∈ annulus ρ,
      (Matrix.scalar (Fin q) (p z) - NormedSpace.exp (G z)).det = 0) :
    annularWinding hρ p hp hp0 = 0 := by
  obtain ⟨L, hL, _, hLexp, hdeck⟩ := actual_log_with_winding hρ p hp hp0
  have hpoint (t : ℂ) (ht : t ∈ strip ρ) : ∃ k, branchDet G L k t = 0 := by
    let A := G (Complex.exp t)
    have hroot : (NormedSpace.exp A).charpoly.IsRoot (p (Complex.exp t)) := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly]
      exact he _ (exp_mem_annulus ht)
    obtain ⟨lam, hlam, hlamexp⟩ := matrix_exp_root_lifts A _
      ((Polynomial.mem_roots (Matrix.charpoly_monic (NormedSpace.exp A)).ne_zero).mpr hroot)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hlamexp.trans (hLexp t ht).symm)
    refine ⟨k, (branchDet_zero_iff G L k t).mpr ?_⟩
    have hlamk : lam = L t + k • period := by simpa [period, zsmul_eq_mul] using hk
    rw [← hlamk]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp hlam
  obtain ⟨k, hk⟩ := one_global_analytic_zero hρ (branchDet G L)
    (branchDet_analytic G L hG hL) hpoint
  by_contra hw
  let w := annularWinding hρ p hp hp0
  apply impossible_all_winding_translates (G 1).charpoly (Matrix.charpoly_monic (G 1)).ne_zero
      (L 0 + k • period) w hw
  intro b
  have hb := (branchDet_zero_iff G L k ((0 : ℂ) + b • period)).mp
    (hk (strip_add_int_period (zero_mem_strip hρ) b))
  rw [exp_add_int_period, Complex.exp_zero, hdeck 0 (zero_mem_strip hρ) b] at hb
  have hlast :
      L 0 + b • (annularWinding hρ p hp hp0 • period) + k • period =
        L 0 + k • period + b • (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)) := by
    simp only [period, zsmul_eq_mul, w]
    ring
  rw [hlast] at hb
  exact hb

/-- If the exponential eigenvalue identity holds, the scalar cannot vanish:
the matrix exponential is invertible at every point. -/
theorem exponential_eigenvalue_ne_zero {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℂ) (p : ℂ)
    (h : (Matrix.scalar (Fin q) p - NormedSpace.exp A).det = 0) : p ≠ 0 := by
  rintro rfl
  have hu : IsUnit (-(NormedSpace.exp A)) := (Matrix.isUnit_exp A).neg
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero (by simpa using h)


end C153.C4
