/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

/-
Copied from PaperLib, https://github.com/google-deepmind/formal-papers, tag v4.36.0,
commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86:
  PaperLib/Analysis/Spectral/WeylCriterion.lean
Only the declarations used here are kept, with their proofs and docstrings unchanged.
Imports, section headers and this note are new.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Weyl's criterion and the spectrum of a sum of two projections

For two orthogonal projections `P`, `Q` the spectrum of `P + Q` is real, lies in `[0, 2]` and is
symmetric about `1` inside `(0, 2)`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

section GeneralHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint operator `T` on a complete complex Hilbert space that is bounded below
(`γ * ‖x‖ ≤ ‖T x‖` for some `γ > 0`) is invertible (`IsUnit T`). -/
theorem isUnit_of_isSelfAdjoint_of_boundedBelow {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {γ : ℝ} (hγ : 0 < γ) (hlow : ∀ x : H, γ * ‖x‖ ≤ ‖T x‖) : IsUnit T := by
  let c : ℝ≥0 := ⟨γ⁻¹, inv_nonneg.mpr hγ.le⟩
  have hanti : AntilipschitzWith c T := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (le_inv_mul_iff₀ hγ).mpr (hlow (x - y))
  have hcomp : CompleteSpace T.range := hanti.completeSpace_range_clm
  have hproj : T.range.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (K := T.range)
  have hsurj : T.range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    set z : H := y - T.range.starProjection y
    have hTz0 : T z = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      calc ⟪T z, T z⟫_ℂ
          = ⟪z, T.adjoint (T z)⟫_ℂ := (T.adjoint_inner_right z (T z)).symm
        _ = ⟪z, T (T z)⟫_ℂ := by rw [hT.adjoint_eq]
        _ = ⟪y - T.range.starProjection y, T (T z)⟫_ℂ := rfl
        _ = 0 := T.range.starProjection_inner_eq_zero y (T (T z)) ⟨T z, rfl⟩
    have hz0 : z = 0 := hanti.injective (hTz0.trans (map_zero T).symm)
    have hy : y = T.range.starProjection y := sub_eq_zero.mp hz0
    rw [hy]
    exact T.range.starProjection_apply_mem y
  exact ⟨(ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hanti.injective)
    hsurj).toUnit, rfl⟩

/-- **Weyl's approximate eigenvector criterion (`ε`-form).** For a self-adjoint operator `A` on a
complete complex Hilbert space and `μ : ℝ`, `(μ : ℂ) ∈ spectrum ℂ A` if and only if for every
`ε > 0` there is a unit vector `v` with `‖(A - (μ : ℂ) • 1) v‖ < ε`. -/
theorem mem_spectrum_iff_exists_unit_approxEigenvector {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (μ : ℝ) :
    (μ : ℂ) ∈ spectrum ℂ A ↔
      ∀ ε > 0, ∃ v : H, ‖v‖ = 1 ∧ ‖(A - (μ : ℂ) • (1 : H →L[ℂ] H)) v‖ < ε := by
  set T : H →L[ℂ] H := A - (μ : ℂ) • (1 : H →L[ℂ] H)
  have hT : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, star_sub, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
      hA.star_eq]
  have hspec : (μ : ℂ) ∈ spectrum ℂ A ↔ ¬ IsUnit T := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    have hneg : (μ : ℂ) • (1 : H →L[ℂ] H) - A = -T := by rw [neg_sub]
    rw [hneg]
    exact not_congr ⟨fun h ↦ neg_neg T ▸ h.neg, IsUnit.neg⟩
  rw [hspec, ← not_iff_not, not_not]
  push Not
  constructor
  · intro hunit
    set S : H →L[ℂ] H := ↑hunit.unit⁻¹
    refine ⟨(‖S‖ + 1)⁻¹, by positivity, fun v hv ↦ ?_⟩
    have hleft : S (T v) = v := DFunLike.congr_fun hunit.val_inv_mul v
    have h1 : (1 : ℝ) ≤ (‖S‖ + 1) * ‖T v‖ := by
      calc (1 : ℝ) = ‖v‖ := hv.symm
        _ = ‖S (T v)‖ := by rw [hleft]
        _ ≤ ‖S‖ * ‖T v‖ := S.le_opNorm _
        _ ≤ (‖S‖ + 1) * ‖T v‖ := by nlinarith [norm_nonneg (T v)]
    rwa [← one_div, div_le_iff₀' (by positivity : (0 : ℝ) < ‖S‖ + 1)]
  · rintro ⟨ε, hε, hlow⟩
    refine isUnit_of_isSelfAdjoint_of_boundedBelow hT hε fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hv : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
          inv_mul_cancel₀ hx_pos.ne']
      have hTv := hlow _ hv
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        le_inv_mul_iff₀ hx_pos] at hTv
      exact mul_comm ε ‖x‖ ▸ hTv

/-- **Weyl's approximate eigenvector criterion (sequential form).** For a self-adjoint operator `A`
on a complete complex Hilbert space and `μ : ℝ`, `(μ : ℂ) ∈ spectrum ℂ A` if and only if there
exists a sequence of unit vectors `v : ℕ → H` with `‖(A - (μ : ℂ) • 1) (v n)‖ → 0`. -/
theorem mem_spectrum_iff_exists_seq_unit_approxEigenvector {A : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (μ : ℝ) :
    (μ : ℂ) ∈ spectrum ℂ A ↔
      ∃ v : ℕ → H, (∀ n, ‖v n‖ = 1) ∧
        Filter.Tendsto (fun n ↦ ‖(A - (μ : ℂ) • (1 : H →L[ℂ] H)) (v n)‖)
          Filter.atTop (nhds 0) := by
  rw [mem_spectrum_iff_exists_unit_approxEigenvector hA μ]
  constructor
  · intro h
    choose v hv using fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨v, fun n ↦ (hv n).1, ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ norm_nonneg _) fun n ↦ (hv n).2.le
  · rintro ⟨v, hv_norm, hv_lim⟩ ε hε
    obtain ⟨n, hn⟩ := (hv_lim.eventually (Iio_mem_nhds hε)).exists
    exact ⟨v n, hv_norm n, hn⟩

private lemma norm_le_one_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← CStarRing.norm_star_mul_self, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
  by_contra! h
  nlinarith

/-- For two orthogonal projections `P, Q` on a complete complex Hilbert space, every element
`z ∈ spectrum ℂ (P + Q)` is real (`(z.re : ℂ) = z`) and satisfies `z.re ∈ Set.Icc 0 2`. -/
theorem mem_spectrum_add_of_isStarProjection {P Q : H →L[ℂ] H} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) {z : ℂ} (hz : z ∈ spectrum ℂ (P + Q)) :
    (z.re : ℂ) = z ∧ z.re ∈ Set.Icc (0 : ℝ) 2 := by
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ ↦ by
    have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) z - (P + Q)) := by
      rw [Subsingleton.elim (algebraMap ℂ (H →L[ℂ] H) z - (P + Q)) 1]
      exact isUnit_one
    exact hz hu
  have hPQ : IsSelfAdjoint (P + Q) := hP.isSelfAdjoint.add hQ.isSelfAdjoint
  have hz_re : (z.re : ℂ) = z := (hPQ.mem_spectrum_eq_re hz).symm
  have hnorm1 : ‖P + Q‖ ≤ 2 :=
    (norm_add_le P Q).trans (by
      linarith [norm_le_one_of_isStarProjection hP, norm_le_one_of_isStarProjection hQ])
  have hle2 : z.re ≤ 2 := by
    have hnz : ‖z‖ ≤ ‖P + Q‖ := spectrum.norm_le_norm_of_mem hz
    rw [← hz_re, Complex.norm_real, Real.norm_eq_abs] at hnz
    exact (le_abs_self z.re).trans (hnz.trans hnorm1)
  have hnorm2 : ‖(1 - P) + (1 - Q)‖ ≤ 2 :=
    (norm_add_le (1 - P) (1 - Q)).trans (by
      linarith [norm_le_one_of_isStarProjection hP.one_sub,
        norm_le_one_of_isStarProjection hQ.one_sub])
  have hz2 : (2 : ℂ) - z ∈ spectrum ℂ ((1 - P) + (1 - Q)) := by
    rw [spectrum.mem_iff] at hz ⊢
    have heq : algebraMap ℂ (H →L[ℂ] H) ((2 : ℂ) - z) - ((1 - P) + (1 - Q)) =
        -(algebraMap ℂ (H →L[ℂ] H) z - (P + Q)) := by
      simp only [Algebra.algebraMap_eq_smul_one, sub_smul, two_smul]
      abel
    rw [heq]
    exact fun h ↦ hz (neg_neg (algebraMap ℂ (H →L[ℂ] H) z - (P + Q)) ▸ h.neg)
  have hge0 : 0 ≤ z.re := by
    have hnz : ‖(2 : ℂ) - z‖ ≤ ‖(1 - P) + (1 - Q)‖ := spectrum.norm_le_norm_of_mem hz2
    have h2z : (2 : ℂ) - z = ((2 - z.re : ℝ) : ℂ) := by
      rw [← hz_re]; push_cast; rfl
    rw [h2z, Complex.norm_real, Real.norm_eq_abs] at hnz
    linarith [(le_abs_self (2 - z.re)).trans (hnz.trans hnorm2)]
  exact ⟨hz_re, hge0, hle2⟩

/-- **Midpoint reflection symmetry on `(0, 2)` for the sum of two orthogonal projections.** If
`P, Q` are orthogonal projections on a complete complex Hilbert space and `μ ∈ Set.Ioo 0 2`
satisfies `(μ : ℂ) ∈ spectrum ℂ (P + Q)`, then `((2 - μ : ℝ) : ℂ) ∈ spectrum ℂ (P + Q)`. -/
theorem two_sub_mem_spectrum_add_of_isStarProjection {P Q : H →L[ℂ] H} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 2)
    (hmem : (μ : ℂ) ∈ spectrum ℂ (P + Q)) :
    ((2 - μ : ℝ) : ℂ) ∈ spectrum ℂ (P + Q) := by
  set A : H →L[ℂ] H := P + Q
  set D : H →L[ℂ] H := P - Q
  have hA : IsSelfAdjoint A := hP.isSelfAdjoint.add hQ.isSelfAdjoint
  have hD : IsSelfAdjoint D := hP.isSelfAdjoint.sub hQ.isSelfAdjoint
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  have h2_eq : (2 : ℂ) • (1 : H →L[ℂ] H) = 2 := by ext x; simp [two_smul]
  have hDD : D * D = A * ((2 : ℂ) • (1 : H →L[ℂ] H) - A) := by
    rw [h2_eq]; dsimp only [A, D]; noncomm_ring; simp only [hPP, hQQ]; abel
  have hAD : A * D = D * ((2 : ℂ) • (1 : H →L[ℂ] H) - A) := by
    rw [h2_eq]; dsimp only [A, D]; noncomm_ring; simp only [hPP, hQQ]; abel
  obtain ⟨v, hv_norm, hv_lim⟩ :=
    (mem_spectrum_iff_exists_seq_unit_approxEigenvector hA μ).mp hmem
  have hd_lim : Tendsto (fun n ↦ ‖D (v n)‖ ^ 2) atTop (𝓝 (μ * (2 - μ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let g : ℕ → ℝ := fun n ↦
      ‖2 - μ‖ * ‖(A - (μ : ℂ) • (1 : H →L[ℂ] H)) (v n)‖ +
        ‖(A - (μ : ℂ) • (1 : H →L[ℂ] H)) (v n)‖ *
          (‖μ‖ + ‖(A - (μ : ℂ) • (1 : H →L[ℂ] H)) (v n)‖)
    have hg_lim : Tendsto g atTop (𝓝 0) := by
      have hzero : (0 : ℝ) = ‖2 - μ‖ * 0 + 0 * (‖μ‖ + 0) := by ring
      rw [hzero]
      exact (hv_lim.const_mul _).add (hv_lim.mul (hv_lim.const_add _))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_lim
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    set r : H := (A - (μ : ℂ) • (1 : H →L[ℂ] H)) (v n)
    have hAv : A (v n) = (μ : ℂ) • v n + r := (add_sub_cancel ((μ : ℂ) • v n) (A (v n))).symm
    have h2Av : ((2 : ℂ) • (1 : H →L[ℂ] H) - A) (v n) = ((2 - μ : ℝ) : ℂ) • v n - r := by
      change (2 : ℂ) • v n - A (v n) = _
      rw [hAv]; push_cast; rw [sub_smul]; abel
    have hinner : ⟪D (v n), D (v n)⟫_ℂ =
        ⟪((2 - μ : ℝ) : ℂ) • v n - r, (μ : ℂ) • v n + r⟫_ℂ := by
      calc ⟪D (v n), D (v n)⟫_ℂ
          = ⟪D.adjoint (D (v n)), v n⟫_ℂ := (D.adjoint_inner_left (v n) (D (v n))).symm
        _ = ⟪(D * D) (v n), v n⟫_ℂ := by rw [hD.adjoint_eq]; rfl
        _ = ⟪A (((2 : ℂ) • (1 : H →L[ℂ] H) - A) (v n)), v n⟫_ℂ := by rw [hDD]; rfl
        _ = ⟪((2 : ℂ) • (1 : H →L[ℂ] H) - A) (v n), A.adjoint (v n)⟫_ℂ :=
            (A.adjoint_inner_right (((2 : ℂ) • (1 : H →L[ℂ] H) - A) (v n)) (v n)).symm
        _ = ⟪((2 - μ : ℝ) : ℂ) • v n - r, (μ : ℂ) • v n + r⟫_ℂ := by
            rw [hA.adjoint_eq, h2Av, hAv]
    have hvv : ⟪((2 - μ : ℝ) : ℂ) • v n, (μ : ℂ) • v n⟫_ℂ = ((μ * (2 - μ) : ℝ) : ℂ) := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K, hv_norm]
      push_cast; ring
    have hdiff_c : ((‖D (v n)‖ ^ 2 - μ * (2 - μ) : ℝ) : ℂ) =
        ⟪((2 - μ : ℝ) : ℂ) • v n, r⟫_ℂ - ⟪r, (μ : ℂ) • v n + r⟫_ℂ := by
      have hdd_c : ((‖D (v n)‖ ^ 2 : ℝ) : ℂ) = ⟪D (v n), D (v n)⟫_ℂ := by simp
      rw [Complex.ofReal_sub, hdd_c, hinner, inner_sub_left, inner_add_right, inner_add_right, hvv]
      ring
    rw [← Complex.norm_real, hdiff_c]
    calc ‖⟪((2 - μ : ℝ) : ℂ) • v n, r⟫_ℂ - ⟪r, (μ : ℂ) • v n + r⟫_ℂ‖
        ≤ ‖⟪((2 - μ : ℝ) : ℂ) • v n, r⟫_ℂ‖ + ‖⟪r, (μ : ℂ) • v n + r⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖((2 - μ : ℝ) : ℂ) • v n‖ * ‖r‖ + ‖r‖ * ‖(μ : ℂ) • v n + r‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ g n := by
          have h1 : ‖((2 - μ : ℝ) : ℂ) • v n‖ = ‖2 - μ‖ := by
            rw [norm_smul, Complex.norm_real, hv_norm, mul_one]
          have h2 : ‖(μ : ℂ) • v n + r‖ ≤ ‖μ‖ + ‖r‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, Complex.norm_real, hv_norm, mul_one]
          dsimp only [g, r]; rw [h1]; gcongr
  have hc_pos : 0 < μ * (2 - μ) := mul_pos hμ.1 (sub_pos.mpr hμ.2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hd_lim.eventually (Ioi_mem_nhds hc_pos))
  set u : ℕ → H := fun n ↦ v (n + N)
  have hu_pos : ∀ n : ℕ, 0 < ‖D (u n)‖ := fun n ↦ by
    have hsq : 0 < ‖D (u n)‖ ^ 2 := hN (n + N) (Nat.le_add_left N n)
    exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg (D (u n))]
  set w : ℕ → H := fun n ↦ ((‖D (u n)‖⁻¹ : ℝ) : ℂ) • D (u n)
  have hw_norm : ∀ n : ℕ, ‖w n‖ = 1 := fun n ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hu_pos n).le),
      inv_mul_cancel₀ (hu_pos n).ne']
  have hinter : ∀ x : H,
      (A - ((2 - μ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (D x) =
        -D ((A - (μ : ℂ) • (1 : H →L[ℂ] H)) x) := fun x ↦ by
    have hADx : A (D x) = D ((2 : ℂ) • x - A x) := DFunLike.congr_fun hAD x
    change A (D x) - ((2 - μ : ℝ) : ℂ) • D x = -D (A x - (μ : ℂ) • x)
    rw [hADx, ← map_smul, ← map_neg, ← map_sub]
    congr 1; push_cast; rw [sub_smul]; abel
  have hw_lim : Tendsto (fun n ↦ ‖(A - ((2 - μ : ℝ) : ℂ) • (1 : H →L[ℂ] H)) (w n)‖)
      atTop (𝓝 0) := by
    let h_upper : ℕ → ℝ := fun n ↦
      ‖D (u n)‖⁻¹ * (‖D‖ * ‖(A - (μ : ℂ) • (1 : H →L[ℂ] H)) (u n)‖)
    have hh_lim : Tendsto h_upper atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun n ↦ ‖D (u n)‖) atTop (𝓝 (Real.sqrt (μ * (2 - μ)))) := by
        have h1 : (fun n ↦ ‖D (u n)‖) = fun n ↦ Real.sqrt (‖D (u n)‖ ^ 2) :=
          funext fun n ↦ (Real.sqrt_sq (norm_nonneg (D (u n)))).symm
        rw [h1]
        exact (Real.continuous_sqrt.tendsto _).comp (hd_lim.comp (tendsto_add_atTop_nat N))
      have hinv : Tendsto (fun n ↦ ‖D (u n)‖⁻¹) atTop (𝓝 (Real.sqrt (μ * (2 - μ)))⁻¹) :=
        hsqrt.inv₀ (Real.sqrt_ne_zero'.mpr hc_pos)
      have hur : Tendsto (fun n ↦ ‖(A - (μ : ℂ) • (1 : H →L[ℂ] H)) (u n)‖) atTop (𝓝 0) :=
        hv_lim.comp (tendsto_add_atTop_nat N)
      simpa [h_upper] using hinv.mul (hur.const_mul ‖D‖)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh_lim
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (hu_pos n).le), hinter, norm_neg]
    exact mul_le_mul_of_nonneg_left (D.le_opNorm _) (inv_nonneg.mpr (hu_pos n).le)
  exact (mem_spectrum_iff_exists_seq_unit_approxEigenvector hA (2 - μ)).mpr ⟨w, hw_norm, hw_lim⟩

end GeneralHilbert

end ContinuousLinearMap
