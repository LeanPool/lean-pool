/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C003B.MatureChoi

/-! Bounds on complex overlaps from centered operator norm and helper-order estimates. -/

@[expose] public section

open Complex
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace C149.ApproxAngle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Phase-free overlap bound from a centered operator estimate. The centered estimate
is the norm consequence of the Loewner interval for a selfadjoint helper. -/
theorem overlap_of_centered_bound
    (T : H →L[ℂ] H) (u v : H) (h δ ε : ℝ)
    (hh : 0 < h) (hu : ‖u‖ = 1)
    (hc : ‖T v - (h : ℂ) • v‖ ≤ δ)
    (hsmall : ‖inner ℂ u (T v)‖ ≤ 2 * ε) :
    ‖inner ℂ u v‖ ≤ (δ + 2 * ε) / h := by
  have hinner : ‖inner ℂ u (T v - (h : ℂ) • v)‖ ≤ δ := by
    calc
      ‖inner ℂ u (T v - (h : ℂ) • v)‖ ≤ ‖u‖ * ‖T v - (h : ℂ) • v‖ := norm_inner_le_norm u _
      _ ≤ δ := by simpa [hu] using hc
  have htri : ‖inner ℂ u ((h : ℂ) • v)‖ ≤ 2 * ε + δ := by
    have heq : inner ℂ u ((h : ℂ) • v) = inner ℂ u (T v) - inner ℂ u (T v - (h : ℂ) • v) := by
      simp [inner_sub_right]
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add hsmall hinner)
  have hscale : ‖inner ℂ u ((h : ℂ) • v)‖ = h * ‖inner ℂ u v‖ := by
    rw [inner_smul_right, norm_mul]
    simp [Complex.norm_real, abs_of_pos hh]
  rw [hscale] at htri
  apply (le_div_iff₀ hh).2
  linarith

/-- The source constant, conditional on the centered norm consequence of
`m I ≤ τ ≤ M I`. -/
theorem approximate_angle
    (T : H →L[ℂ] H) (u v : H) (m M ε : ℝ)
    (hm : 0 < m) (hmM : m ≤ M) (_hε : 0 ≤ ε)
    (hu : ‖u‖ = 1) (_hv : ‖v‖ = 1)
    (hc : ‖T v - (((M + m) / 2 : ℝ) : ℂ) • v‖ ≤ (M - m) / 2)
    (hsmall : ‖inner ℂ u (T v)‖ ≤ 2 * ε) :
    ‖inner ℂ u v‖ ≤ (M - m) / (M + m) + 4 * ε / (M + m) := by
  have hsum : 0 < M + m := by linarith
  have hcore := overlap_of_centered_bound T u v ((M + m) / 2) ((M - m) / 2) ε
    (by linarith) hu hc hsmall
  convert hcore using 1
  field_simp
  ring

theorem approximate_angle_lt_one (m M ε : ℝ)
    (hm : 0 < m) (hmM : m ≤ M) (_hε : 0 ≤ ε) (heps : ε < m / 2) :
    (M - m) / (M + m) + 4 * ε / (M + m) < 1 := by
  have hsum : 0 < M + m := by linarith
  rw [← add_div]
  apply (div_lt_iff₀ hsum).2
  have : 4 * ε < 2 * m := by linarith
  linarith

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The two-sided Loewner interval gives the sharp centered L2 operator norm.
The norm is the Euclidean operator norm, not an entrywise matrix norm. -/
theorem centered_norm_of_order
    (τ : Matrix n n ℂ) (m M : ℝ) (_hm : 0 < m) (hmM : m ≤ M)
    (hτ : τ.IsHermitian)
    (hlo : (m : ℂ) • (1 : Matrix n n ℂ) ≤ τ)
    (hhi : τ ≤ (M : ℂ) • (1 : Matrix n n ℂ)) :
    ‖τ - (((M + m) / 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ)‖ ≤ (M - m) / 2 := by
  let h : ℝ := (M + m) / 2
  let d : ℝ := (M - m) / 2
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hleft : (m : ℂ) - (h : ℂ) = -(d : ℂ) := by
    dsimp [h, d]
    push_cast
    ring
  have hright : (M : ℂ) - (h : ℂ) = (d : ℂ) := by
    dsimp [h, d]
    push_cast
    ring
  let Δ : Matrix n n ℂ := τ - (h : ℂ) • 1
  have hLo : -((d : ℂ) • (1 : Matrix n n ℂ)) ≤ Δ := by
    have hh := sub_le_sub_right hlo ((h : ℂ) • (1 : Matrix n n ℂ))
    simpa only [← sub_smul, hleft, neg_smul] using hh
  have hHi : Δ ≤ (d : ℂ) • (1 : Matrix n n ℂ) := by
    have hh := sub_le_sub_right hhi ((h : ℂ) • (1 : Matrix n n ℂ))
    simpa only [← sub_smul, hright] using hh
  have hΔ : Δ.IsHermitian := by
    dsimp [Δ]
    apply hτ.sub
    exact isHermitian_one.smul (IsSelfAdjoint.all h)
  have hnorm := IsSelfAdjoint.norm_le_max_of_le_of_le hLo hHi hΔ.isSelfAdjoint
  have hscalar : ‖(d : ℂ) • (1 : Matrix n n ℂ)‖ = d := by
    simp [norm_smul, abs_of_nonneg hd]
  have hneg : ‖-((d : ℂ) • (1 : Matrix n n ℂ))‖ = d := by
    simpa only [norm_neg] using hscalar
  simpa only [Δ, h, d, hneg, hscalar, max_self] using hnorm

/-- Source (3.1) at unit vectors, with the helper order and approximate
orthogonality explicit. Spectral-cutoff instantiation is a later theorem. -/
theorem approximate_angle_of_helper_order
    (τ : Matrix n n ℂ) (u v : EuclideanSpace ℂ n) (m M ε : ℝ)
    (hm : 0 < m) (hmM : m ≤ M) (hε : 0 ≤ ε)
    (hτ : τ.IsHermitian)
    (hlo : (m : ℂ) • (1 : Matrix n n ℂ) ≤ τ)
    (hhi : τ ≤ (M : ℂ) • (1 : Matrix n n ℂ))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hsmall : ‖inner ℂ u ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) τ v)‖ ≤ 2 * ε) :
    ‖inner ℂ u v‖ ≤ (M - m) / (M + m) + 4 * ε / (M + m) := by
  let T := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) τ
  have hnorm := centered_norm_of_order τ m M hm hmM hτ hlo hhi
  have hcenter :
      ‖T v - ((((M + m) / 2 : ℝ) : ℂ) • v)‖ ≤ (M - m) / 2 := by
    let h : ℝ := (M + m) / 2
    have heq : T v - (h : ℂ) • v =
        ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (τ - (h : ℂ) • (1 : Matrix n n ℂ))) v := by
      simp only [map_sub, _root_.sub_apply, T]
      congr 1
      calc
        (h : ℂ) • v = (((h : ℂ) • (1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) v) := by simp
        _ = ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) ((h : ℂ) • (1 : Matrix n n ℂ))) v := by
          rw [map_smul, map_one]
    rw [heq]
    calc
      ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (τ - (h : ℂ) • (1 : Matrix n n ℂ))) v‖ ≤
          ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (τ - (h : ℂ) • (1 : Matrix n n ℂ))‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M - m) / 2 := by simpa [h, hv, Matrix.cstar_norm_def] using hnorm
  exact approximate_angle T u v m M ε hm hmM hε hu hv hcenter hsmall


end C149.ApproxAngle
