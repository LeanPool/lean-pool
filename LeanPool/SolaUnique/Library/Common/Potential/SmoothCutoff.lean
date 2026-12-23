/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Smooth cutoffs, supports and squared distance
-/

public section

open MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace PLaplace

/-- Squared Euclidean distance to a point is smooth on the coordinate space. -/
theorem contDiff_sqdist {n : ℕ} (x : Fin n → ℝ) :
    ContDiff ℝ ∞ fun y : Fin n → ℝ => dot (y - x) (y - x) := by
  simp only [dot, Pi.sub_apply]
  have hi : ∀ i : Fin n, ContDiff ℝ ∞ fun y : Fin n → ℝ => y i - x i := fun i =>
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) i).sub contDiff_const
  exact ContDiff.sum fun i _ => (hi i).mul (hi i)

/-- The derivative of the smooth transition vanishes outside its transition interval. -/
theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht with ht | ht
  · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [e.deriv_eq]
    simp
  · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
    rw [e.deriv_eq]
    simp

/-- The Fréchet derivative of squared distance is twice the dot product with the displacement
vector. -/
theorem hasFDerivAt_sqdist {n : ℕ} (x y : Fin n → ℝ) :
    HasFDerivAt (fun y => dot (y - x) (y - x))
      (∑ i, ((y i - x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i +
        (y i - x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)) y := by
  have hi : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ => y i - x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) y := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.sub_const (x i)
  have h := HasFDerivAt.sum (u := Finset.univ)
    (A := fun i (y : Fin n → ℝ) => (y i - x i) * (y i - x i)) (x := y) fun i _ =>
      (hi i).mul (hi i)
  convert h using 1
  funext z
  simp [dot]

/-- The derivative of squared distance along a coordinate is twice the displacement in that
coordinate. -/
theorem sqdist_apply_single {n : ℕ} (x y : Fin n → ℝ) (j : Fin n) :
    (∑ i, ((y i - x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i +
        (y i - x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i))
      (Pi.single j 1) = 2 * (y j - x j) := by
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-- There are smooth mollifying bumps with positive radii tending to zero inside a prescribed
radius. -/
theorem exists_bumps {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℕ → ContDiffBump (0 : Fin n → ℝ),
      Tendsto (fun j => (ρ j).rOut) atTop (𝓝 0) ∧ (∀ j, (ρ j).rOut < δ) ∧
        ∀ j, (ρ j).rOut ≤ 2 * (ρ j).rIn := by
  have hε : ∀ j : ℕ, 0 < δ / ((j : ℝ) + 2) := fun j => by positivity
  refine ⟨fun j => ⟨δ / ((j : ℝ) + 2) / 2, δ / ((j : ℝ) + 2), half_pos (hε j),
    half_lt_self (hε j)⟩, ?_, fun j => ?_, fun j => ?_⟩
  · exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · change δ / ((j : ℝ) + 2) < δ
    rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  · change δ / ((j : ℝ) + 2) ≤ 2 * (δ / ((j : ℝ) + 2) / 2)
    linarith

/-- A compact subset of an open set has an open neighbourhood whose closure stays in the open set.
-/
theorem exists_open_between_compact_and_open {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {L : Set (Fin n → ℝ)} (hL : IsCompact L) (hLQ : L ⊆ (Q : Set (Fin n → ℝ))) :
    ∃ V : TopologicalSpace.Opens (Fin n → ℝ), L ⊆ (V : Set (Fin n → ℝ)) ∧
      IsCompact (closure (V : Set (Fin n → ℝ))) ∧
      closure (V : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := by
  obtain ⟨δ, hδ, hδQ⟩ := hL.exists_thickening_subset_open Q.isOpen hLQ
  refine ⟨⟨thickening (δ / 2) L, isOpen_thickening⟩, self_subset_thickening (half_pos hδ) L,
    ?_, ?_⟩
  · exact hL.cthickening.of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _)
  · exact (closure_thickening_subset_cthickening _ _).trans
      ((cthickening_subset_thickening' hδ (half_lt_self hδ) L).trans hδQ)

/-- The derivative is zero outside a set containing the topological support. -/
theorem fderiv_eq_zero_of_notMem {n : ℕ} {ζ : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hs : tsupport ζ ⊆ s) {x : Fin n → ℝ} (hx : x ∉ s) : fderiv ℝ ζ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hs (tsupport_fderiv_subset ℝ h))

/-- The derivative of the smooth transition has a global bound. -/
theorem exists_deriv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => by
      apply deriv_smoothTransition_eq_zero
      simpa only [Set.mem_Icc, not_and_or, not_le] using ht
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hs
  refine ⟨max M 1, by positivity, fun t => ?_⟩
  have := hM t
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- Squared Euclidean distance has a Fréchet derivative at every point. -/
theorem exists_hasFDerivAt_sqdist {n : ℕ} (x y : Fin n → ℝ) :
    ∃ L : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => dot (y - x) (y - x)) L y ∧
      ∀ j, L (Pi.single j 1) = 2 * (y j - x j) :=
  ⟨_, hasFDerivAt_sqdist x y, sqdist_apply_single x y⟩

/-- Two concentric Euclidean balls admit a smooth cutoff with controlled derivative between their
radii. -/
theorem exists_cutoff (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x : Fin n → ℝ) (r R : ℝ), 0 ≤ r → r < R →
      ∃ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        tsupport η ⊆ {y | len (y - x) ≤ R} ∧ (∀ y, 0 ≤ η y) ∧ (∀ y, η y ≤ 1) ∧
        (∀ y, len (y - x) ≤ r → η y = 1) ∧
        ∀ y, len (fun i => fderiv ℝ η y (Pi.single i 1)) ≤ M / (R - r) := by
  obtain ⟨M₀, hM₀, hM⟩ := exists_deriv_bound
  refine ⟨2 * M₀, by positivity, fun x r R hr hrR => ?_⟩
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  set D : ℝ := R ^ 2 - r ^ 2 with hD
  have hD0 : 0 < D := by nlinarith
  set q : (Fin n → ℝ) → ℝ := fun y => D⁻¹ * (R ^ 2 - dot (y - x) (y - x)) with hq
  set η : (Fin n → ℝ) → ℝ := fun y => Real.smoothTransition (q y) with hη
  have hqc : ContDiff ℝ ∞ q := contDiff_const.mul (contDiff_const.sub (contDiff_sqdist x))
  have hηc : ContDiff ℝ ∞ η :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp hqc
  have hout : ∀ y, R < len (y - x) → q y < 0 := by
    intro y hy
    rw [PLaplace.len_eq_sqrt, Real.lt_sqrt hR.le] at hy
    simp only [hq]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hD0) (by linarith)
  have hcl : IsClosed {y : Fin n → ℝ | len (y - x) ≤ R} :=
    isClosed_le (PLaplace.continuous_len_sub x) continuous_const
  have hts : tsupport η ⊆ {y | len (y - x) ≤ R} := by
    refine closure_minimal (fun y hy => ?_) hcl
    by_contra h
    exact hy (Real.smoothTransition.zero_of_nonpos (hout y (not_le.1 h)).le)
  refine ⟨η, hηc, (PLaplace.isCompact_euclidClosedBall x R).of_isClosed_subset (isClosed_tsupport _)
    hts, hts, fun y => Real.smoothTransition.nonneg _,
    fun y => Real.smoothTransition.le_one _, fun y hy => ?_, fun y => ?_⟩
  · apply Real.smoothTransition.one_of_one_le
    have h1 : dot (y - x) (y - x) ≤ r ^ 2 := by
      rw [PLaplace.len_eq_sqrt] at hy
      have h2 := Real.sq_sqrt (PLaplace.dot_self_nonneg (y - x))
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
      linarith
    simp only [hq]
    rw [inv_mul_eq_div, le_div_iff₀ hD0]
    linarith
  · have hS : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q y)) (q y) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (q y)).hasDerivAt
    obtain ⟨L, hLd, hLj⟩ := exists_hasFDerivAt_sqdist x y
    have hqd := (hLd.const_sub (R ^ 2)).const_mul D⁻¹
    have hηd := hS.comp_hasFDerivAt y hqd
    have hgrad : (fun i => fderiv ℝ η y (Pi.single i 1)) =
        (-(2 * deriv Real.smoothTransition (q y)) / D) • (y - x) := by
      funext i
      have : fderiv ℝ η y = _ := hηd.fderiv
      rw [this]
      simp [hLj]
      field_simp
    rw [hgrad, PLaplace.len_smul]
    by_cases hy : len (y - x) ≤ R
    · have hRr : 0 < R - r := by linarith
      calc |-(2 * deriv Real.smoothTransition (q y)) / D| * len (y - x)
          ≤ (2 * M₀ / D) * R := by
            refine mul_le_mul ?_ hy (PLaplace.len_nonneg _) (by positivity)
            rw [abs_div, abs_neg, abs_mul, abs_of_pos hD0, abs_two]
            gcongr
            exact hM _
        _ ≤ 2 * M₀ / (R - r) := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ hD0 hRr]
            have : R * (R - r) ≤ D := by nlinarith
            nlinarith
    · rw [deriv_smoothTransition_eq_zero (Or.inl (hout y (not_le.1 hy)))]
      simp only [mul_zero, neg_zero, zero_div, abs_zero, zero_mul]
      have : 0 < R - r := by linarith
      positivity

end PLaplace
