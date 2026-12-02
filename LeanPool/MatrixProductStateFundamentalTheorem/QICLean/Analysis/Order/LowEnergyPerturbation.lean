/-
Copyright (c) 2026 QICLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QICLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import Mathlib.Algebra.Order.Chebyshev
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Analysis.Subspace.ViableSubspace
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Algebra.Matrix.KroneckerEmbed

/-!
# Closeness of low-energy subspaces under a perturbation on the low spectrum

Let `H` and `H'` be diagonal in orthonormal bases `b` and `b'` with eigenvalues `a` and `a'`,
and let `T(c)` and `T'(c)` be the spans of the basis vectors with eigenvalue at most `c`.
Suppose `H` and `H'` differ by at most `ξ` on `T(c)`: `‖(H - H') φ‖ ≤ ξ ‖φ‖` for `φ ∈ T(c)`,
and the eigenvalues of `H` in `T(c)` lie in `[m, c]` with `m < c`. Cover `[m, c]` from the top
by `N = ⌈(c - m) / (2 h)⌉` closed windows of width `2 h`, with centres `c - h - 2 h w`. On a
window centred at `μ` a vector `ψ` satisfies `‖(H' - μ) ψ‖ ≤ (ξ + h) ‖ψ‖`, so by Markov's
inequality its mass on the eigenvalues of `H'` above `c' ≥ c` is at most
`(ξ + h) / (c' - c + h)` times its norm. Summing over the windows with the Cauchy–Schwarz
inequality, `T'(c')` is `δ`-close to `T(c)` as soon as `N (ξ + h) ^ 2 ≤ δ (c' - c + h) ^ 2`.

This is the quantitative closeness step in the proof of the second item of Lemma
`lem:hard-trunc` of Arad, Landau, Vazirani and Vidick (arXiv:1602.08828v2,
`local_alg_arxiv_v2.tex`, lines 955–968), with the perturbation bound of Proposition
`prop:truncation` (lines 894–921) as a hypothesis.

**Local fix (window count):** the source bounds the number of windows by `⌈(η - ε₀) / (2 h)⌉`
(line 963), where `⌈η / (2 h)⌉` is meant, and then by `√(η / (2 h))` (line 967). The formal
statement uses `⌈(c - m) / (2 h)⌉`. Documented in
`docs/paper-gaps/alvv16_hard_truncation_windows.tex`.

## Main statements

* `Submodule.spectralSpanLE`: the span `T(c)`, which increases with the cutoff
  (`Submodule.spectralSpanLE_mono_cutoff`).
* `Submodule.mul_norm_starProjection_orthogonal_spectralSpanLE_le`: Markov's inequality.
* `Submodule.isCloseTo_spectralSpanLE_of_perturbation`: the closeness.
* `Submodule.finrank_le_finrank_of_quadratic_window`: a subspace on which a quadratic form stays
  below `μ + c` has dimension at most that of a subspace `G` whose orthogonal complement has
  form at least `μ + γ`, for `c < γ`.
* `Matrix.exists_slice_product_energy_le`: for `M ⊗ 1 + N` with `0 ≤ N ≤ c`, a vector of energy
  at most `μ` has a slice `φ` all of whose products `φ ⊗ χ` have energy at most `μ + c`.
-/

@[expose] public section

open scoped InnerProductSpace
open Module

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : Type*} [Fintype n]

namespace OrthonormalBasis

omit [FiniteDimensional 𝕜 E] in
/-- Parseval's identity for a vector given by its coefficients. -/
theorem norm_sq_repr_symm (b : OrthonormalBasis n 𝕜 E) (f : n → 𝕜) :
    ‖b.repr.symm (WithLp.toLp 2 f)‖ ^ 2 = ∑ j, ‖f j‖ ^ 2 := by
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]

omit [FiniteDimensional 𝕜 E] in
/-- The coefficients of `H x` for `H` diagonal in `b`. -/
theorem repr_apply_of_eigen (b : OrthonormalBasis n 𝕜 E) (a : n → ℝ) {H : E →ₗ[𝕜] E}
    (hH : ∀ j, H (b j) = (a j : 𝕜) • b j) (x : E) (j : n) :
    b.repr (H x) j = (a j : 𝕜) * b.repr x j := by
  classical
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, hH, smul_smul, OrthonormalBasis.repr_self,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply]
  rw [Finset.sum_ite_eq]
  simp [mul_comm]

omit [FiniteDimensional 𝕜 E] in
/-- The coefficients of `H x - μ x` for `H` diagonal in `b`. -/
theorem sub_smul_eq_repr_symm_of_eigen (b : OrthonormalBasis n 𝕜 E) (a : n → ℝ)
    {H : E →ₗ[𝕜] E} (hH : ∀ j, H (b j) = (a j : 𝕜) • b j) (μ : ℝ) (x : E) :
    H x - (μ : 𝕜) • x =
      b.repr.symm (WithLp.toLp 2 fun j => ((a j - μ : ℝ) : 𝕜) * b.repr x j) := by
  apply b.repr.injective
  ext j
  simp [b.repr_apply_of_eigen a hH, sub_mul, Algebra.smul_def, RCLike.algebraMap_eq_ofReal]

end OrthonormalBasis

namespace Submodule

/-- The span of the basis vectors whose eigenvalue is at most `c`. -/
noncomputable def spectralSpanLE (b : OrthonormalBasis n 𝕜 E) (a : n → ℝ) (c : ℝ) : Submodule 𝕜 E :=
  span 𝕜 (b '' {j | a j ≤ c})

omit [FiniteDimensional 𝕜 E] in
theorem mem_spectralSpanLE_iff (b : OrthonormalBasis n 𝕜 E) (a : n → ℝ) (c : ℝ) (x : E) :
    x ∈ spectralSpanLE b a c ↔ ∀ j, c < a j → b.repr x j = 0 := by
  have hT : spectralSpanLE b a c = span 𝕜 (b.toBasis '' {j | a j ≤ c}) := by
    rw [OrthonormalBasis.coe_toBasis]; rfl
  rw [hT, Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff,
    OrthonormalBasis.coe_toBasis_repr_apply, Set.mem_ofPred_eq]
  exact ⟨fun h' j hj => by_contra fun hne => (h' j hne).not_gt hj,
    fun h' j hne => by_contra fun hj => hne (h' j (not_le.mp hj))⟩

/-- The projection onto the complement of `T(c)` keeps the coordinates above `c`. -/
theorem starProjection_orthogonal_spectralSpanLE (b : OrthonormalBasis n 𝕜 E) (a : n → ℝ)
    (c : ℝ) (x : E) [DecidablePred fun j => c < a j] :
    (spectralSpanLE b a c)ᗮ.starProjection x =
      b.repr.symm (WithLp.toLp 2 fun j => if c < a j then b.repr x j else 0) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  set y := b.repr.symm (WithLp.toLp 2 fun j => if a j ≤ c then b.repr x j else 0)
  have hy : y ∈ spectralSpanLE b a c := by
    rw [mem_spectralSpanLE_iff]
    intro j hj
    simp [y, not_le.mpr hj]
  have hxy : x - y ∈ (spectralSpanLE b a c)ᗮ := by
    refine (mem_orthogonal' _ _).mpr fun w hw => ?_
    rw [mem_spectralSpanLE_iff] at hw
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : a j ≤ c
    · have : ⟪b j, x - y⟫_𝕜 = 0 := by
        rw [← b.repr_apply_apply, map_sub]
        simp [y, hj]
      rw [← inner_conj_symm, this, map_zero, zero_mul]
    · rw [← b.repr_apply_apply, hw j (not_le.mp hj), mul_zero]
  have hP : (spectralSpanLE b a c)ᗮ.starProjection x = x - y := by
    rw [starProjection_orthogonal_val,
      ← eq_starProjection_of_mem_of_inner_eq_zero hy fun w hw => (mem_orthogonal' _ _).mp hxy w hw]
  rw [hP]
  apply b.repr.injective
  ext j
  simp only [map_sub, LinearIsometryEquiv.apply_symm_apply, y, PiLp.sub_apply]
  by_cases hj : c < a j
  · simp [hj, not_le.mpr hj]
  · simp [hj, not_lt.mp hj]

/-- The squared mass of `x` above `c` is the sum of the squared coordinates above `c`. -/
theorem norm_sq_starProjection_orthogonal_spectralSpanLE (b : OrthonormalBasis n 𝕜 E)
    (a : n → ℝ) (c : ℝ) (x : E) :
    ‖(spectralSpanLE b a c)ᗮ.starProjection x‖ ^ 2 =
      ∑ j, if c < a j then ‖b.repr x j‖ ^ 2 else 0 := by
  classical
  rw [starProjection_orthogonal_spectralSpanLE, b.norm_sq_repr_symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **Markov's inequality.** If every eigenvalue of `H` above `c` is at distance at least `D`
from `μ`, the mass of `x` above `c` is at most `‖(H - μ) x‖ / D`. -/
theorem mul_norm_starProjection_orthogonal_spectralSpanLE_le (b : OrthonormalBasis n 𝕜 E)
    (a : n → ℝ) {H : E →ₗ[𝕜] E} (hH : ∀ j, H (b j) = (a j : 𝕜) • b j) {c μ D : ℝ}
    (hD : 0 ≤ D) (hgap : ∀ j, c < a j → D ≤ |a j - μ|) (x : E) :
    D * ‖(spectralSpanLE b a c)ᗮ.starProjection x‖ ≤ ‖H x - (μ : 𝕜) • x‖ := by
  classical
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [mul_pow, norm_sq_starProjection_orthogonal_spectralSpanLE,
    b.sub_smul_eq_repr_symm_of_eigen a hH, b.norm_sq_repr_symm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, mul_pow, RCLike.norm_ofReal]
  split_ifs with hj
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD (hgap j hj) 2) (by positivity)
  · rw [mul_zero]; positivity

/-- **One window.** A vector of `T(c)` whose coefficients sit at eigenvalues of `H` within `h`
of `μ` has mass at most `(ξ + h) / D` above `c' ≥ μ + D` for `H'`. Arad, Landau, Vazirani and
Vidick, arXiv:1602.08828v2, proof of Lemma `lem:hard-trunc`, lines 955–962. -/
theorem mul_norm_starProjection_orthogonal_spectralSpanLE_le_of_window
    (b b' : OrthonormalBasis n 𝕜 E) (a a' : n → ℝ) {H H' : E →ₗ[𝕜] E}
    (hH : ∀ j, H (b j) = (a j : 𝕜) • b j) (hH' : ∀ j, H' (b' j) = (a' j : 𝕜) • b' j)
    {c c' ξ h μ D : ℝ} (hpert : ∀ φ ∈ spectralSpanLE b a c, ‖H φ - H' φ‖ ≤ ξ * ‖φ‖)
    (hh : 0 ≤ h) (hD : 0 ≤ D) (hμ : μ + D ≤ c') {ψ : E} (hψ : ψ ∈ spectralSpanLE b a c)
    (hsupp : ∀ j, b.repr ψ j ≠ 0 → |a j - μ| ≤ h) :
    D * ‖(spectralSpanLE b' a' c')ᗮ.starProjection ψ‖ ≤ (ξ + h) * ‖ψ‖ := by
  classical
  have hcheb := mul_norm_starProjection_orthogonal_spectralSpanLE_le b' a' hH' (c := c')
    (μ := μ) hD (fun k hk => by rw [abs_of_pos (by linarith)]; linarith) ψ
  have hwin : ‖H ψ - (μ : 𝕜) • ψ‖ ≤ h * ‖ψ‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have hψn : ‖ψ‖ ^ 2 = ∑ j, ‖b.repr ψ j‖ ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    rw [b.sub_smul_eq_repr_symm_of_eigen a hH, b.norm_sq_repr_symm, mul_pow, hψn,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, mul_pow, RCLike.norm_ofReal]
    by_cases hk : b.repr ψ k = 0
    · simp [hk]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hsupp k hk) 2)
        (by positivity)
  calc D * ‖(spectralSpanLE b' a' c')ᗮ.starProjection ψ‖
      ≤ ‖H' ψ - (μ : 𝕜) • ψ‖ := hcheb
    _ ≤ ‖H' ψ - H ψ‖ + ‖H ψ - (μ : 𝕜) • ψ‖ := by
        rw [show H' ψ - (μ : 𝕜) • ψ = (H' ψ - H ψ) + (H ψ - (μ : 𝕜) • ψ) by abel]
        exact norm_add_le _ _
    _ ≤ ξ * ‖ψ‖ + h * ‖ψ‖ := by
        rw [norm_sub_rev]
        exact add_le_add (hpert ψ hψ) hwin
    _ = (ξ + h) * ‖ψ‖ := by ring

/-- **The closeness of the low-energy subspaces.** Suppose `H` and `H'` differ by at most `ξ` on
`T(c)`, the eigenvalues of `H` in `T(c)` are at least `m`, `m < c ≤ c'` and `h > 0`. If the
number `N = ⌈(c - m) / (2 h)⌉` of windows of width `2 h` covering `[m, c]` satisfies
`N (ξ + h) ^ 2 ≤ δ (c' - c + h) ^ 2`, then `T'(c')` is `δ`-close to `T(c)`. Arad, Landau,
Vazirani and Vidick, arXiv:1602.08828v2, proof of Lemma `lem:hard-trunc`, second item
(lines 955–968). -/
theorem isCloseTo_spectralSpanLE_of_perturbation (b b' : OrthonormalBasis n 𝕜 E)
    (a a' : n → ℝ) {H H' : E →ₗ[𝕜] E} (hH : ∀ j, H (b j) = (a j : 𝕜) • b j)
    (hH' : ∀ j, H' (b' j) = (a' j : 𝕜) • b' j) {c c' ξ h m δ : ℝ}
    (hpert : ∀ φ ∈ spectralSpanLE b a c, ‖H φ - H' φ‖ ≤ ξ * ‖φ‖) (hh : 0 < h)
    (hm : ∀ j, a j ≤ c → m ≤ a j) (hmc : m < c) (hc' : c ≤ c')
    (hδ : (⌈(c - m) / (2 * h)⌉₊ : ℝ) * (ξ + h) ^ 2 ≤ δ * (c' - c + h) ^ 2) :
    IsCloseTo δ (spectralSpanLE b' a' c') (spectralSpanLE b a c) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have h2h : 0 < 2 * h := by linarith
  set N := ⌈(c - m) / (2 * h)⌉₊
  set w : n → ℕ := fun j => ⌈(c - a j) / (2 * h)⌉₊ - 1
  set D := c' - c + h
  have hD : 0 < D := by simp only [D]; linarith
  rw [isCloseTo_iff]
  intro φ hφ
  have hlow (j : n) (hj : b.repr φ j ≠ 0) : a j ≤ c :=
    not_lt.mp fun hlt => hj ((mem_spectralSpanLE_iff _ _ _ _).mp hφ j hlt)
  -- the pieces of `φ` on the windows
  set ψ : ℕ → E := fun v => b.repr.symm (WithLp.toLp 2 fun j => if w j = v then b.repr φ j else 0)
  have hψrepr (v : ℕ) (j : n) : b.repr (ψ v) j = if w j = v then b.repr φ j else 0 := by
    simp [ψ]
  have hψmem (v : ℕ) : ψ v ∈ spectralSpanLE b a c := by
    rw [mem_spectralSpanLE_iff]
    intro j hj
    rw [hψrepr]
    split_ifs
    · exact (mem_spectralSpanLE_iff _ _ _ _).mp hφ j hj
    · rfl
  have hsupp (v : ℕ) (j : n) (hj : b.repr (ψ v) j ≠ 0) :
      |a j - (c - h - 2 * v * h)| ≤ h := by
    rw [hψrepr] at hj
    split_ifs at hj with hv
    · have hnn : 0 ≤ (c - a j) / (2 * h) := div_nonneg (by linarith [hlow j hj]) h2h.le
      have hlo : (v : ℝ) ≤ (c - a j) / (2 * h) := by
        rcases Nat.eq_zero_or_pos ⌈(c - a j) / (2 * h)⌉₊ with h0 | hpos
        · have : v = 0 := by simp only [w] at hv; omega
          rw [this, Nat.cast_zero]; exact hnn
        · have : v < ⌈(c - a j) / (2 * h)⌉₊ := by simp only [w] at hv; omega
          exact (Nat.lt_ceil.mp this).le
      have hhi : (c - a j) / (2 * h) ≤ v + 1 := by
        have : ⌈(c - a j) / (2 * h)⌉₊ ≤ v + 1 := by simp only [w] at hv; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      rw [le_div_iff₀ h2h] at hlo
      rw [div_le_iff₀ h2h] at hhi
      rw [abs_le]
      constructor <;> nlinarith
    · exact absurd rfl hj
  have hsum : φ = ∑ v ∈ Finset.range N, ψ v := by
    apply b.repr.injective
    ext j
    simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply, hψrepr]
    rw [Finset.sum_ite_eq]
    split_ifs with hjN
    · rfl
    · by_contra hne
      have hjc := hlow j hne
      apply hjN
      rw [Finset.mem_range]
      have hceil : ⌈(c - a j) / (2 * h)⌉₊ ≤ N :=
        Nat.ceil_mono (by gcongr; linarith [hm j hjc])
      have hpos : 0 < N := Nat.ceil_pos.mpr (div_pos (by linarith) h2h)
      simp only [w]
      omega
  have hwin (v : ℕ) : D * ‖(spectralSpanLE b' a' c')ᗮ.starProjection (ψ v)‖ ≤
      (ξ + h) * ‖ψ v‖ :=
    mul_norm_starProjection_orthogonal_spectralSpanLE_le_of_window b b' a a' hH hH' hpert
      hh.le hD.le (by simp only [D]; nlinarith [(Nat.cast_nonneg v : (0 : ℝ) ≤ v)]) (hψmem v)
      (hsupp v)
  have hnorm : ∑ v ∈ Finset.range N, ‖ψ v‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    have hψn (v : ℕ) : ‖ψ v‖ ^ 2 = ∑ j, if w j = v then ‖b.repr φ j‖ ^ 2 else 0 := by
      simp only [ψ]
      rw [b.norm_sq_repr_symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    simp_rw [hψn]
    rw [Finset.sum_comm, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_ite_eq]
    split_ifs
    · rfl
    · positivity
  -- Chebyshev on each window, then the Cauchy–Schwarz inequality over the windows
  have hmass : D * ‖(spectralSpanLE b' a' c')ᗮ.starProjection φ‖ ≤
      (ξ + h) * ∑ v ∈ Finset.range N, ‖ψ v‖ := by
    conv_lhs => rw [hsum, map_sum]
    calc D * ‖∑ v ∈ Finset.range N, (spectralSpanLE b' a' c')ᗮ.starProjection (ψ v)‖
        ≤ D * ∑ v ∈ Finset.range N, ‖(spectralSpanLE b' a' c')ᗮ.starProjection (ψ v)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hD.le
      _ = ∑ v ∈ Finset.range N, D * ‖(spectralSpanLE b' a' c')ᗮ.starProjection (ψ v)‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ v ∈ Finset.range N, (ξ + h) * ‖ψ v‖ := Finset.sum_le_sum fun v _ => hwin v
      _ = (ξ + h) * ∑ v ∈ Finset.range N, ‖ψ v‖ := (Finset.mul_sum _ _ _).symm
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := fun v => ‖ψ v‖)
  rw [Finset.card_range] at hcs
  have hsq : D ^ 2 * ‖(spectralSpanLE b' a' c')ᗮ.starProjection φ‖ ^ 2 ≤
      D ^ 2 * (δ * ‖φ‖ ^ 2) := by
    calc D ^ 2 * ‖(spectralSpanLE b' a' c')ᗮ.starProjection φ‖ ^ 2
        = (D * ‖(spectralSpanLE b' a' c')ᗮ.starProjection φ‖) ^ 2 := by ring
      _ ≤ ((ξ + h) * ∑ v ∈ Finset.range N, ‖ψ v‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmass 2
      _ = (ξ + h) ^ 2 * (∑ v ∈ Finset.range N, ‖ψ v‖) ^ 2 := by ring
      _ ≤ (ξ + h) ^ 2 * (N * ‖φ‖ ^ 2) := by
          gcongr
          exact hcs.trans (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))
      _ = (N * (ξ + h) ^ 2) * ‖φ‖ ^ 2 := by ring
      _ ≤ (δ * D ^ 2) * ‖φ‖ ^ 2 := by gcongr
      _ = D ^ 2 * (δ * ‖φ‖ ^ 2) := by ring
  have hperp := le_of_mul_le_mul_left hsq (by positivity)
  have hpy := norm_sq_eq_add_norm_sq_starProjection φ (spectralSpanLE b' a' c')
  linarith

end Submodule

section

open scoped InnerProductSpace

open Module

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : Type*} [Fintype n]

namespace OrthonormalBasis

/-- The energy quadratic form is the sum of the real eigenvalues weighted
by the squared expansion coefficients. Auxiliary to the low-energy bounds
in ALVV, arXiv:1602.08828v2, `lem:hard-trunc`, lines 955–968,
and Theorem `t:ais`, lines 1010–1024. -/
theorem re_inner_apply_eq_sum_of_eigen
    {E n : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype n]
    (b : OrthonormalBasis n ℂ E) (a : n → ℝ) (H : E →ₗ[ℂ] E)
    (hH : ∀ j, H (b j) = (a j : ℂ) • b j) (x : E) :
    (inner ℂ x (H x)).re = ∑ j, a j * ‖b.repr x j‖ ^ 2 := by
  classical
  rw [← b.repr.inner_map_map x (H x), PiLp.inner_apply]
  change Complex.reCLM (∑ j, inner ℂ (b.repr x j) (b.repr (H x) j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (inner ℂ (b.repr x j) (b.repr (H x) j)).re = a j * ‖b.repr x j‖ ^ 2
  rw [RCLike.inner_apply, b.repr_apply_of_eigen a hH x j, mul_assoc]
  let z : ℂ := b.repr x j
  change ((a j : ℂ) * (z * (starRingEnd ℂ) z)).re = a j * ‖z‖ ^ 2
  have hscalar : ((a j : ℂ) * (z * (starRingEnd ℂ) z)).re =
      a j * (z * (starRingEnd ℂ) z).re :=
    Complex.re_ofReal_mul (a j) (z * (starRingEnd ℂ) z)
  have hz : (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2 := by
    change RCLike.re (inner ℂ z z) = ‖z‖ ^ 2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) z
  exact hscalar.trans (congrArg (fun r : ℝ ↦ a j * r) hz)
end OrthonormalBasis

namespace Submodule

/-- The quadratic form of the actual Hamiltonian is bounded above by the
cutoff on its closed low-energy spectral span. Auxiliary to ALVV,
arXiv:1602.08828v2, `lem:hard-trunc`, lines 955–968, and Theorem `t:ais`,
lines 1010–1024. No gap or nondegeneracy condition is required. -/
theorem re_inner_apply_le_of_mem_spectralSpanLE
    {E n : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype n]
    (b : OrthonormalBasis n ℂ E) (a : n → ℝ) (H : E →ₗ[ℂ] E)
    (hH : ∀ j, H (b j) = (a j : ℂ) • b j) (e : ℝ)
    {x : E} (hx : x ∈ spectralSpanLE b a e) :
    (inner ℂ x (H x)).re ≤ e * ‖x‖ ^ 2 := by
  classical
  have hcoeff := (mem_spectralSpanLE_iff b a e x).mp hx
  have hnorm : ‖x‖ ^ 2 = ∑ j, ‖b.repr x j‖ ^ 2 := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  rw [b.re_inner_apply_eq_sum_of_eigen a H hH x, hnorm]
  calc
    ∑ j, a j * ‖b.repr x j‖ ^ 2 ≤ ∑ j, e * ‖b.repr x j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : a j ≤ e
      · exact mul_le_mul_of_nonneg_right hj (sq_nonneg _)
      · have hz := hcoeff j (not_le.mp hj)
        simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
        exact le_rfl
    _ = e * ∑ j, ‖b.repr x j‖ ^ 2 := by rw [Finset.mul_sum]
end Submodule

section

variable {E n : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [Fintype n]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℂ E

namespace Submodule

/-- The actual closed low-energy projection commutes with the operator
specified by its complete eigenbasis. Auxiliary to ALVV,
arXiv:1602.08828v2, `lem:hard-trunc`, source lines 955–968, and
Theorem `t:ais`, lines 1010–1024. No invariance or gap is assumed. -/
theorem commute_starProjection_spectralSpanLE
    (b : OrthonormalBasis n ℂ E) (a : n → ℝ) (H : E →L[ℂ] E)
    (hH : ∀ j, H (b j) = (a j : ℂ) • b j) (e : ℝ) :
    Commute (spectralSpanLE b a e).starProjection H := by
  classical
  let G := spectralSpanLE b a e
  let P := Gᗮ.starProjection
  have hcoord (x : E) (j : n) :
      b.repr (P x) j = if e < a j then b.repr x j else 0 := by
    dsimp only [P, G]
    rw [starProjection_orthogonal_spectralSpanLE b a e x]
    simp only [LinearIsometryEquiv.apply_symm_apply]
  have hP : Commute P H := by
    change P * H = H * P
    apply ContinuousLinearMap.ext
    intro x
    apply b.repr.injective
    ext j
    change b.repr (P (H x)) j = b.repr (H (P x)) j
    rw [hcoord]
    change (if e < a j then b.repr ((H : E →ₗ[ℂ] E) x) j else 0) =
      b.repr ((H : E →ₗ[ℂ] E) (P x)) j
    rw [b.repr_apply_of_eigen a hH x j,
      b.repr_apply_of_eigen a hH (P x) j, hcoord]
    by_cases hj : e < a j
    · simp only [ite_eq_left hj]
    · simp only [ite_eq_right hj, mul_zero]
  have hR : G.starProjection = 1 - P := by
    apply ContinuousLinearMap.ext
    intro x
    change G.starProjection x = x - Gᗮ.starProjection x
    rw [starProjection_orthogonal_val, sub_sub_cancel]
  change Commute G.starProjection H
  rw [hR]
  exact (Commute.one_left H).sub_left hP
end Submodule
end
end

section QuadraticWindow

open scoped InnerProductSpace ComplexOrder Kronecker
open Matrix

/-- A subspace on which the quadratic form of `T` stays below `μ + c` has dimension at most that
of `G`, when the form is at least `μ + γ` on the orthogonal complement of `G` and `c < γ`. -/
theorem Submodule.finrank_le_finrank_of_quadratic_window
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →ₗ[ℂ] E) (G V : Submodule ℂ E) {μ γ c : ℝ} (hc : c < γ)
    (hG : ∀ w ∈ Gᗮ, (μ + γ) * ‖w‖ ^ 2 ≤ (inner ℂ w (T w)).re)
    (hV : ∀ v ∈ V, (inner ℂ v (T v)).re ≤ (μ + c) * ‖v‖ ^ 2) :
    Module.finrank ℂ V ≤ Module.finrank ℂ G := by
  have hdisj : V ⊓ Gᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    by_contra hw0
    have hpos : 0 < (γ - c) * ‖w‖ ^ 2 :=
      mul_pos (sub_pos.2 hc) (by positivity)
    have h1 := hG w hw.2
    have h2 := hV w hw.1
    nlinarith
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V Gᗮ
  rw [hdisj, finrank_bot, add_zero] at hsum
  have hle := Submodule.finrank_le (V ⊔ Gᗮ)
  have hG' := Submodule.finrank_add_finrank_orthogonal G
  omega

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- **Product slices of bounded energy.** Let `M ⊗ 1 + N` act on a product,
with `0 ≤ N ≤ c`. If a nonzero `Ψ` has energy at most `μ`, then some nonzero
slice `φ` of `Ψ` makes every product `φ ⊗ χ` have energy at most `μ + c`. -/
theorem Matrix.exists_slice_product_energy_le (M : Matrix α α ℂ)
    (N : Matrix (α × β) (α × β) ℂ) (hN0 : N.PosSemidef) {c mu : ℝ}
    (hN1 : ((c : ℂ) • (1 : Matrix (α × β) (α × β) ℂ) - N).PosSemidef)
    (Ψ : α × β → ℂ) (hΨ : Ψ ≠ 0)
    (hE : (star Ψ ⬝ᵥ ((M ⊗ₖ (1 : Matrix β β ℂ) + N) *ᵥ Ψ)).re ≤
      mu * (star Ψ ⬝ᵥ Ψ).re) :
    ∃ φ : α → ℂ, φ ≠ 0 ∧ ∀ χ : β → ℂ,
      (star (fun p : α × β ↦ φ p.1 * χ p.2) ⬝ᵥ
          ((M ⊗ₖ (1 : Matrix β β ℂ) + N) *ᵥ fun p : α × β ↦ φ p.1 * χ p.2)).re ≤
        (mu + c) * (star (fun p : α × β ↦ φ p.1 * χ p.2) ⬝ᵥ
          fun p : α × β ↦ φ p.1 * χ p.2).re := by
  classical
  set s : β → ℝ := fun b ↦
    (star (fun a ↦ Ψ (a, b)) ⬝ᵥ (M *ᵥ fun a ↦ Ψ (a, b))).re
  set n : β → ℝ := fun b ↦ (star (fun a ↦ Ψ (a, b)) ⬝ᵥ fun a ↦ Ψ (a, b)).re
  have hNre : ∀ w : α × β → ℂ, 0 ≤ (star w ⬝ᵥ (N *ᵥ w)).re := fun w ↦
    (Complex.nonneg_iff.mp (hN0.dotProduct_mulVec_nonneg w)).1
  have hsplit : ∀ w : α × β → ℂ, star w ⬝ᵥ ((M ⊗ₖ (1 : Matrix β β ℂ) + N) *ᵥ w) =
      star w ⬝ᵥ ((M ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w) + star w ⬝ᵥ (N *ᵥ w) := by
    intro w
    rw [add_mulVec, dotProduct_add]
  have hsum : ∑ b, s b ≤ ∑ b, mu * n b := by
    have h := hE
    rw [hsplit, Complex.add_re, star_dotProduct_kronecker_one_mulVec_eq_sum_slices,
      star_dotProduct_self_eq_sum_slices, Complex.re_sum, Complex.re_sum] at h
    rw [← Finset.mul_sum]
    linarith [hNre Ψ]
  obtain ⟨b, hb0, hb⟩ : ∃ b, (fun a ↦ Ψ (a, b)) ≠ 0 ∧ s b ≤ mu * n b := by
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hΨ
    have hlt : ∑ b, mu * n b < ∑ b, s b := by
      refine Finset.sum_lt_sum (fun b _ ↦ ?_) ⟨p.2, Finset.mem_univ _, ?_⟩
      · by_cases hzero : (fun a ↦ Ψ (a, b)) = 0
        · have hs : s b = 0 := by simp only [s, hzero, star_zero, zero_dotProduct,
            Complex.zero_re]
          have hn : n b = 0 := by simp only [n, hzero, star_zero, zero_dotProduct,
            Complex.zero_re]
          rw [hs, hn, mul_zero]
        · exact (hcon b hzero).le
      · refine hcon p.2 fun hzero ↦ hp ?_
        simpa using congrFun hzero p.1
    linarith
  refine ⟨fun a ↦ Ψ (a, b), hb0, fun χ ↦ ?_⟩
  set φ : α → ℂ := fun a ↦ Ψ (a, b)
  set v : α × β → ℂ := fun p ↦ φ p.1 * χ p.2
  have hslice : ∀ b', (fun a ↦ v (a, b')) = χ b' • φ := by
    intro b'
    funext a
    simp only [v, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hconj : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  have hleft : (star v ⬝ᵥ ((M ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ v)).re =
      ∑ b', ‖χ b'‖ ^ 2 * s b := by
    rw [star_dotProduct_kronecker_one_mulVec_eq_sum_slices, Complex.re_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [hslice, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, hconj, Complex.re_ofReal_mul]
  have hnorm : (star v ⬝ᵥ v).re = ∑ b', ‖χ b'‖ ^ 2 * n b := by
    rw [star_dotProduct_self_eq_sum_slices, Complex.re_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [hslice, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hconj, Complex.re_ofReal_mul]
  have hright : (star v ⬝ᵥ (N *ᵥ v)).re ≤ c * (star v ⬝ᵥ v).re := by
    have h := (Complex.nonneg_iff.mp (hN1.dotProduct_mulVec_nonneg v)).1
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul] at h
    linarith
  have hleft_le : (star v ⬝ᵥ ((M ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ v)).re ≤
      mu * (star v ⬝ᵥ v).re := by
    rw [hleft, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b' _ ↦ ?_
    have hχ : 0 ≤ ‖χ b'‖ ^ 2 := sq_nonneg _
    nlinarith
  rw [hsplit, Complex.add_re]
  linarith

end QuadraticWindow

namespace Submodule

/-- Monotonicity of a closed low-energy span, used in the finite cutoff
comparison in ALVV, arXiv:1602.08828v2, lines 955–968 and 1020. -/
theorem spectralSpanLE_mono_cutoff
    {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]
    (b : OrthonormalBasis ι ℂ F) (a : ι → ℝ) {c d : ℝ} (hcd : c ≤ d) :
    spectralSpanLE b a c ≤ spectralSpanLE b a d := by
  apply span_mono
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, hj.trans hcd, rfl⟩

end Submodule
