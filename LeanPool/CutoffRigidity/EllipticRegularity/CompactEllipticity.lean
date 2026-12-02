/-
Copyright (c) 2026 Djalil Chafaï. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Djalil Chafaï
-/

-- Modified for Lean Pool from the compact ellipticity argument in the cutoff-rigidity development.

module

public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Uniform ellipticity from a continuous pointwise positive matrix field -/

public section

open Metric Set TauCeti.PDE

namespace CutoffRigidity.Riemann.Diff

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

/-- Uniform ellipticity on compact subsets, from pointwise ellipticity and continuity. -/
theorem exists_uniform_ellipticity {Ω : Set E} {A : ι → ι → E → ℝ}
    (hcont : ∀ i j, ContinuousOn (A i j) Ω)
    (hell : ∀ x ∈ Ω, ∃ c > 0, ∀ ξ : ι → ℝ,
      c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ j * ξ i)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ c > 0, ∀ x ∈ K, ∀ ξ : ι → ℝ, c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, A i j x * ξ j * ξ i := by
  set S : Set (ι → ℝ) := {ξ | ∑ i, ξ i ^ 2 = 1} with hS
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset (fun ξ hξ => ?_)
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      have h1 : ξ i ^ 2 ≤ 1 := by
        have := Finset.single_le_sum (f := fun i => ξ i ^ 2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ i)
        simp only [hS, Set.mem_ofPred_eq] at hξ
        linarith
      exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  set q : E × (ι → ℝ) → ℝ := fun p => ∑ i, ∑ j, A i j p.1 * p.2 j * p.2 i with hq
  rcases (K ×ˢ S).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun x hx ξ => ?_⟩
    by_cases hξ : ∑ i, ξ i ^ 2 = 0
    · have : ∀ i, ξ i = 0 := fun i => by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (ξ i))).1 hξ i
          (Finset.mem_univ i)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      simp [this]
    · exfalso
      have hpos : 0 < ∑ i, ξ i ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _)
        (Ne.symm hξ)
      set η : ι → ℝ := (1 / Real.sqrt (∑ i, ξ i ^ 2)) • ξ with hη
      have : η ∈ S := by
        simp only [hS, Set.mem_ofPred_eq, hη, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        rw [div_pow, Real.sq_sqrt hpos.le]
        field_simp
      have : (x, η) ∈ K ×ˢ S := ⟨hx, this⟩
      rw [hemp] at this; exact this
  · have hcq : ContinuousOn q (K ×ˢ S) := by
      refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => ?_))
      refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) (by fun_prop)
      exact ((hcont i j).mono hKΩ).comp continuousOn_fst (fun p hp => hp.1)
    obtain ⟨p0, hp0, hmin⟩ := (hK.prod hSc).exists_isMinOn hne hcq
    obtain ⟨c0, hc0, hc0'⟩ := hell p0.1 (hKΩ hp0.1)
    have hqpos : 0 < q p0 := by
      have h := hc0' p0.2
      have h1 : ∑ i, p0.2 i ^ 2 = 1 := hp0.2
      rw [h1, mul_one] at h
      exact lt_of_lt_of_le hc0 h
    refine ⟨q p0, hqpos, fun x hx ξ => ?_⟩
    by_cases hξ : ∑ i, ξ i ^ 2 = 0
    · have : ∀ i, ξ i = 0 := fun i => by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (ξ i))).1 hξ i
          (Finset.mem_univ i)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      simp [this]
    · have hpos : 0 < ∑ i, ξ i ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _)
        (Ne.symm hξ)
      set t := Real.sqrt (∑ i, ξ i ^ 2) with ht
      have ht0 : 0 < t := Real.sqrt_pos.2 hpos
      have ht2 : t ^ 2 = ∑ i, ξ i ^ 2 := Real.sq_sqrt hpos.le
      set η : ι → ℝ := (1 / t) • ξ with hη
      have hηS : η ∈ S := by
        simp only [hS, Set.mem_ofPred_eq, hη, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        rw [div_pow, ht2]
        field_simp
      have h1 : q p0 ≤ q (x, η) := hmin ⟨hx, hηS⟩
      have h2 : q (x, ξ) = t ^ 2 * q (x, η) := by
        simp only [hq, hη, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        field_simp
      have : q p0 * ∑ i, ξ i ^ 2 ≤ q (x, ξ) := by
        rw [h2, ← ht2]; nlinarith [sq_nonneg t]
      exact this

/-- On a compact subset of the coefficient domain, pointwise ellipticity and continuity give
both coefficients for the uniform ellipticity condition in Tau Ceti. -/
theorem uniformlyEllipticOn_of_isCompact [DecidableEq ι] {Ω K : Set (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) Ω)
    (hell : ∀ x ∈ Ω, ∃ c > 0, ∀ ξ : ι → ℝ,
      c * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ j * ξ i)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ lower upper, UniformlyEllipticOn K a lower upper := by
  classical
  obtain ⟨lower, hlower, hquad⟩ := exists_uniform_ellipticity ha hell hK hKΩ
  have hmatrix : ContinuousOn a K :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (ha i j).mono hKΩ
  let form : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    fun x => matrixBilinearForm (a x)
  have hform : ContinuousOn form K := hmatrix.matrixBilinearForm
  obtain ⟨upper, hupper⟩ := hK.exists_bound_of_continuousOn (f := form) hform
  refine ⟨lower, max lower upper, uniformlyEllipticOn_iff.mpr
    ⟨hlower, le_max_left _ _, fun x hx => ⟨?_, ?_⟩⟩⟩
  · intro ξ
    rw [EuclideanSpace.real_norm_sq_eq, Matrix.toQuadraticForm'_apply]
    refine (hquad x hx fun i => ξ i).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro η ξ
    rw [← matrixBilinearForm_apply, ← Real.norm_eq_abs]
    exact ((matrixBilinearForm (a x)).le_opNorm₂ η ξ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hupper x hx).trans (le_max_right _ _)) (norm_nonneg η)) (norm_nonneg ξ))

end CutoffRigidity.Riemann.Diff
