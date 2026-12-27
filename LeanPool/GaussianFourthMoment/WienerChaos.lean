/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Malliavin/IsonormalChaos/WienerChaos.lean
-/

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval

/-!
# Wiener chaos subspaces of a finite product of standard Gaussian measures

This file defines the Wiener chaos subspaces of `L²(γ^ι)`, where `ι` is finite and `γ^ι` is the
product of standard Gaussian measures, from the Hermite basis `TauCeti.gaussianHermitePiBasis`. It
describes the orthogonal projections onto them and proves the Parseval identity.

## Main declarations

* `ProbabilityTheory.multiIndexDeg`, `ProbabilityTheory.multiIndexFiber`: the total degree of a
  multi-index, and the finite set of multi-indices of a given degree.
* `ProbabilityTheory.wienerChaosSubmodule`, `ProbabilityTheory.wienerChaosProj`: the `n`-th chaos
  and the orthogonal projection onto it.
* `ProbabilityTheory.wienerChaosProj_apply_eq_sum`,
  `ProbabilityTheory.gaussianHermitePiBasis_repr_wienerChaosProj`,
  `ProbabilityTheory.norm_wienerChaosProj_sq`: the projection in Hermite coordinates.
* `ProbabilityTheory.norm_wienerChaosProj_zero_sq`: the squared norm of the projection onto the
  chaos of order `0` is the squared mean.
* `ProbabilityTheory.hasSum_norm_wienerChaosProj_sq`,
  `ProbabilityTheory.tsum_norm_wienerChaosProj_sq`,
  `ProbabilityTheory.variance_eq_tsum_norm_wienerChaosProj_succ_sq`: the Parseval identity and the
  variance formula.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory

namespace ProbabilityTheory

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-! ### Multivariate Wiener–Itô Chaos Subspaces and Orthogonal Projections -/

section WienerChaos

variable {ι : Type*} [Fintype ι]

/-- Total degree `∑ i, a i` of a multivariate Hermite multi-index `a : ι → ℕ`. -/
def multiIndexDeg (a : ι → ℕ) : ℕ := ∑ i, a i

/-- Definitional evaluation of `multiIndexDeg`. -/
@[simp, grind =]
lemma multiIndexDeg_apply (a : ι → ℕ) : multiIndexDeg a = ∑ i, a i := rfl

/-- The zero multi-index has total degree `0`. -/
lemma multiIndexDeg_zero : multiIndexDeg (0 : ι → ℕ) = 0 := by simp [multiIndexDeg]

/-- A multi-index `a : ι → ℕ` has total degree `0` if and only if `a = 0`. -/
lemma multiIndexDeg_eq_zero_iff {a : ι → ℕ} : multiIndexDeg a = 0 ↔ a = 0 := by
  simp [multiIndexDeg, funext_iff]

/-- Incrementing one coordinate of a multi-index increases its total degree by `1`. -/
lemma multiIndexDeg_update_succ [DecidableEq ι] (b : ι → ℕ) (i : ι) :
    multiIndexDeg (Function.update b i (b i + 1)) = multiIndexDeg b + 1 := by
  rw [multiIndexDeg_apply, multiIndexDeg_apply, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ b (Finset.mem_univ i)]
  omega

variable (ι) in
/-- Finite shell `{a : ι → ℕ | ∑ i, a i = n}` of multi-indices of total degree `n`. -/
def multiIndexFiber (n : ℕ) : Finset (ι → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : ι ↦ Finset.range (n + 1)).filter (fun a ↦ ∑ i, a i = n)

/-- Membership criterion for the finite degree shell `multiIndexFiber ι n`. -/
@[simp, grind =]
theorem mem_multiIndexFiber_iff {n : ℕ} {a : ι → ℕ} :
    a ∈ multiIndexFiber ι n ↔ ∑ i, a i = n := by
  classical
  simp only [multiIndexFiber, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : a i ≤ ∑ j, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The degree-`0` multi-index shell consists solely of the zero multi-index. -/
@[simp]
theorem multiIndexFiber_zero : multiIndexFiber ι 0 = {0} := by ext a; simp [funext_iff]

variable (ι) in
/-- The `n`-th **Wiener–Itô chaos subspace** `wienerChaosSubmodule ι n` of `L²(γ^ι)`. -/
def wienerChaosSubmodule (n : ℕ) : Submodule ℝ (Lp ℝ 2 γ[ι]) :=
  Submodule.span ℝ ((TauCeti.gaussianHermitePiBasis ℝ ι) '' (multiIndexFiber ι n : Set (ι → ℕ)))

/-- Every Wiener–Itô chaos subspace is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalWienerChaosSubmodule (n : ℕ) :
    FiniteDimensional ℝ (wienerChaosSubmodule ι n) :=
  FiniteDimensional.span_of_finite ℝ ((multiIndexFiber ι n).finite_toSet.image _)

/-- Every Wiener–Itô chaos subspace is complete and admits an orthogonal projection. -/
instance instHasOrthogonalProjectionWienerChaosSubmodule (n : ℕ) :
    (wienerChaosSubmodule ι n).HasOrthogonalProjection := by
  have : CompleteSpace (wienerChaosSubmodule ι n) := FiniteDimensional.completeSpace ℝ _
  infer_instance

variable (ι) in
/-- The `n`-th **Wiener chaos projection** `wienerChaosProj ι n` on `L²(γ^ι)`. -/
def wienerChaosProj (n : ℕ) : Lp ℝ 2 γ[ι] →L[ℝ] Lp ℝ 2 γ[ι] :=
  (wienerChaosSubmodule ι n).starProjection

/-- Definitional expansion of `wienerChaosProj ι n` as the orthogonal `starProjection` onto
`wienerChaosSubmodule ι n`. -/
lemma wienerChaosProj_def (n : ℕ) :
    wienerChaosProj ι n = (wienerChaosSubmodule ι n).starProjection := rfl

/-- A function in `L²(γ^ι)` is fixed by `wienerChaosProj ι n` iff it lies in
`wienerChaosSubmodule ι n`. -/
@[simp]
theorem wienerChaosProj_eq_self_iff {n : ℕ} {F : Lp ℝ 2 γ[ι]} :
    wienerChaosProj ι n F = F ↔ F ∈ wienerChaosSubmodule ι n := by
  rw [wienerChaosProj_def]
  exact Submodule.starProjection_eq_self_iff

/-- The `n`-th Wiener chaos projection fixes every element of `wienerChaosSubmodule ι n`. -/
theorem wienerChaosProj_eq_self_of_mem {n : ℕ} {F : Lp ℝ 2 γ[ι]}
    (hF : F ∈ wienerChaosSubmodule ι n) : wienerChaosProj ι n F = F :=
  wienerChaosProj_eq_self_iff.mpr hF

/-- Explicit Hermite expansion formula for the `n`-th Wiener chaos projection:
`wienerChaosProj ι n F = ∑ a ∈ multiIndexFiber ι n, inner ℝ Ψ_a F • Ψ_a`. -/
theorem wienerChaosProj_apply_eq_sum (n : ℕ) (F : Lp ℝ 2 γ[ι]) :
    wienerChaosProj ι n F =
      ∑ a ∈ multiIndexFiber ι n,
        inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) F •
          TauCeti.gaussianHermitePiBasis ℝ ι a := by
  classical
  let s := multiIndexFiber ι n; let b := TauCeti.gaussianHermitePiBasis ℝ ι
  let onb := OrthonormalBasis.span b.orthonormal s
  have hcongr :
      wienerChaosProj ι n F = (Submodule.span ℝ (s.image b : Set _)).starProjection F := by
    rw [wienerChaosProj]
    have heq : wienerChaosSubmodule ι n = Submodule.span ℝ (s.image b : Set _) := by
      rw [wienerChaosSubmodule, Finset.coe_image]
    congr!
  have hproj : (Submodule.span ℝ (s.image b : Set _)).starProjection F =
      ∑ a : s, inner ℝ (onb a : Lp ℝ 2 _) F • (onb a : Lp ℝ 2 _) := by
    rw [onb.starProjection_eq_sum_rankOne, sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [InnerProductSpace.rankOne_apply]
  rw [hcongr, hproj, ← Finset.sum_attach s]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [OrthonormalBasis.span_apply]

/-- Multivariate Hermite coordinates of `wienerChaosProj ι n F`. -/
@[simp]
theorem gaussianHermitePiBasis_repr_wienerChaosProj (n : ℕ) (F : Lp ℝ 2 γ[ι]) (a : ι → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr (wienerChaosProj ι n F) a =
      if a ∈ multiIndexFiber ι n then (TauCeti.gaussianHermitePiBasis ℝ ι).repr F a else 0 := by
  classical
  rw [(TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply, wienerChaosProj_apply_eq_sum,
    inner_sum]
  have hterm : ∀ c : ι → ℕ,
      inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a)
        (inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι c) F •
          TauCeti.gaussianHermitePiBasis ℝ ι c) =
        inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι c) F * (if a = c then 1 else 0) := fun c ↦ by
    rw [inner_smul_right,
      orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ ι).orthonormal a c]
  simp_rw [hterm]
  split_ifs with ha
  · rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl, mul_one, ← (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply]
    · intro c _ hca; rw [ite_eq_right (Ne.symm hca), mul_zero]
    · intro hnot; exact False.elim (hnot ha)
  · refine Finset.sum_eq_zero fun c hc ↦ ?_
    rw [ite_eq_right (fun h : a = c ↦ ha (h ▸ hc)), mul_zero]

/-- Squared `L²(γ^ι)` norm of `wienerChaosProj ι n F` as the finite fiber sum of squared Hermite
coordinates. -/
theorem norm_wienerChaosProj_sq (n : ℕ) (F : Lp ℝ 2 γ[ι]) :
    ‖wienerChaosProj ι n F‖ ^ 2 =
      ∑ a ∈ multiIndexFiber ι n, ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2 := by
  classical
  rw [← (TauCeti.gaussianHermitePiBasis ℝ ι).tsum_norm_sq_inner (wienerChaosProj ι n F)]
  have hcongr :
      (fun a : ι → ℕ ↦
        ‖inner ℝ (TauCeti.gaussianHermitePiBasis ℝ ι a) (wienerChaosProj ι n F)‖ ^ 2) =
      fun a ↦
        if a ∈ multiIndexFiber ι n then ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2
        else 0 := by
    ext a
    rw [← (TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply,
      gaussianHermitePiBasis_repr_wienerChaosProj]
    split_ifs with ha
    · rfl
    · rw [norm_zero, zero_pow two_ne_zero]
  rw [hcongr, tsum_eq_sum (s := multiIndexFiber ι n)]
  · exact Finset.sum_congr rfl fun a ha ↦ ite_eq_left ha
  · intro a ha; exact ite_eq_right ha

/-- The `0`-th multivariate Hermite coordinate of `F` equals `∫ x, F x ∂γ^ι`. -/
@[simp]
theorem gaussianHermitePiBasis_repr_zero (F : Lp ℝ 2 γ[ι]) :
    (TauCeti.gaussianHermitePiBasis ℝ ι).repr F 0 = ∫ x, F x ∂γ[ι] := by
  rw [TauCeti.gaussianHermitePiBasis_repr_apply]; simp

/-- Squared `L²` norm of the zeroth Wiener chaos projection equals the squared expectation. -/
@[simp]
theorem norm_wienerChaosProj_zero_sq (F : Lp ℝ 2 γ[ι]) :
    ‖wienerChaosProj ι 0 F‖ ^ 2 = (∫ x, F x ∂γ[ι]) ^ 2 := by
  rw [norm_wienerChaosProj_sq, multiIndexFiber_zero, Finset.sum_singleton,
    gaussianHermitePiBasis_repr_zero, Real.norm_eq_abs, sq_abs]

private lemma hasSum_fiber_multiIndex {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
    {g : (ι → ℕ) → E} {s : E} (hg : HasSum g s) :
    HasSum (fun n : ℕ ↦ ∑ a ∈ multiIndexFiber ι n, g a) s := by
  refine (hg.tsum_fiberwise multiIndexDeg).congr_fun fun n ↦ ?_
  have hsub : multiIndexDeg ⁻¹' ({n} : Set ℕ) = (multiIndexFiber ι n : Set (ι → ℕ)) := by
    ext a; simp [multiIndexDeg]
  rw [tsum_congr_set_coe g hsub]; exact (Finset.tsum_subtype (multiIndexFiber ι n) g).symm

/-- **Wiener–Itô chaos Parseval identity (`HasSum` form)**. -/
theorem hasSum_norm_wienerChaosProj_sq (F : Lp ℝ 2 γ[ι]) :
    HasSum (fun n : ℕ ↦ ‖wienerChaosProj ι n F‖ ^ 2) (‖F‖ ^ 2) := by
  have hparseval : HasSum
      (fun a : ι → ℕ ↦ ‖(TauCeti.gaussianHermitePiBasis ℝ ι).repr F a‖ ^ 2) (‖F‖ ^ 2) := by
    simpa only [(TauCeti.gaussianHermitePiBasis ℝ ι).repr_apply_apply] using
      (TauCeti.gaussianHermitePiBasis ℝ ι).hasSum_norm_sq_inner F
  exact (hasSum_fiber_multiIndex hparseval).congr_fun fun n ↦ norm_wienerChaosProj_sq n F

/-- Summability of the squared Wiener chaos projection norms. -/
theorem summable_norm_wienerChaosProj_sq (F : Lp ℝ 2 γ[ι]) :
    Summable (fun n : ℕ ↦ ‖wienerChaosProj ι n F‖ ^ 2) :=
  (hasSum_norm_wienerChaosProj_sq F).summable

/-- **Wiener–Itô chaos Parseval identity (`tsum` form)**:
`∑' n : ℕ, ‖wienerChaosProj ι n F‖ ^ 2 = ‖F‖ ^ 2`. -/
theorem tsum_norm_wienerChaosProj_sq (F : Lp ℝ 2 γ[ι]) :
    ∑' n : ℕ, ‖wienerChaosProj ι n F‖ ^ 2 = ‖F‖ ^ 2 :=
  (hasSum_norm_wienerChaosProj_sq F).tsum_eq

/-- **Wiener–Itô chaos variance formula**:
`Var[F; γ^ι] = ∑' n : ℕ, ‖wienerChaosProj ι (n + 1) F‖ ^ 2`. -/
theorem variance_eq_tsum_norm_wienerChaosProj_succ_sq (F : Lp ℝ 2 γ[ι]) :
    Var[F; γ[ι]] = ∑' n : ℕ, ‖wienerChaosProj ι (n + 1) F‖ ^ 2 := by
  have hvar : Var[F; γ[ι]] = ‖F‖ ^ 2 - ‖wienerChaosProj ι 0 F‖ ^ 2 := by
    rw [variance_eq_sub (Lp.memLp F), norm_wienerChaosProj_zero_sq,
      ← Lp.integral_norm_sq_eq_norm_sq]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.pow_apply]; rw [Real.norm_eq_abs, sq_abs]
  have hsplit := (summable_norm_wienerChaosProj_sq F).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplit
  rw [hvar, ← tsum_norm_wienerChaosProj_sq F, ← hsplit]; ring

end WienerChaos

end ProbabilityTheory
