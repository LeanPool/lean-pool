/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.LiminfLimsup

/-!
# Selection of a good radius (`lem:good-radii#scale-selection`)

Lemma `lem:good-radii` (iii), as proved
in the paper: if `limsup_{r→0} r^{-γ} Ξ(B̄_r(x)) = ∞` with `γ > 0`, then for every `K ≥ 1`
and `r₀ > 0` some `r ∈ (0, r₀)` has `Ξ(B̄_r(x)) ≥ K r^γ` and
`Ξ(B̄_r(x)) ≤ 2·32^γ Ξ(B̄_{r/32}(x))`.

The proof argues by contradiction. Write `φ(r) = Ξ(B̄_r(x))`, monotone and at most
`M = Ξ(ℝⁿ) < ∞`. If every admissible `r ∈ (0, r₀)` (one with `φ(r) ≥ K r^γ`) has
`φ(r) > 2·32^γ φ(r/32)`, then `φ(ϱ) ≤ B ϱ^γ` on `(0, r₀)` with
`B = max (32^γ K) (M (32/r₀)^γ)`: by induction on `i`, for `ϱ ∈ [r₀/32^i, r₀)`. For
`ϱ ≥ r₀/32` the total mass bounds `φ(ϱ)`; for smaller `ϱ`, either `φ(ϱ) ≤ 32^γ K ϱ^γ`, or
`32ϱ` is admissible and `φ(ϱ) < φ(32ϱ)/(2·32^γ) ≤ B ϱ^γ/2`. Hence `r^{-γ} φ(r) ≤ B` near `0`,
against the infinite limsup. This is the route of the manuscript, with the factor `2^{-i}` of its
induction not needed: a uniform bound already contradicts the infinite limsup.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

section A4helpers

/-- The inductive step of `lem:good-radii#scale-selection`: if the doubling inequality fails
at every admissible radius of `(0, r₀)`, then the monotone, bounded `φ` satisfies
`φ(ϱ) ≤ B ϱ^γ` for `ϱ ∈ [r₀/32^i, r₀)`, with `B = max (32^γ K) (M (32/r₀)^γ)`. -/
theorem A4_le_of_forall_doubling (φ : ℝ → ENNReal) (hφ : Monotone φ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ r, φ r ≤ ENNReal.ofReal M) (γ K r₀ : ℝ) (hγ : 0 ≤ γ) (hr₀ : 0 < r₀)
    (h : ∀ r ∈ Set.Ioo 0 r₀, ENNReal.ofReal (K * r ^ γ) ≤ φ r →
      ENNReal.ofReal (2 * 32 ^ γ) * φ (r / 32) < φ r) (i : ℕ) :
    ∀ ϱ, r₀ / 32 ^ i ≤ ϱ → ϱ < r₀ →
      φ ϱ ≤ ENNReal.ofReal (max (32 ^ γ * K) (M * (32 / r₀) ^ γ) * ϱ ^ γ) := by
  set B := max (32 ^ γ * K) (M * (32 / r₀) ^ γ)
  have hB0 : 0 ≤ B := le_max_of_le_right (mul_nonneg hM0 (Real.rpow_nonneg (by positivity) _))
  have h32 : (0 : ℝ) ≤ 32 ^ γ := Real.rpow_nonneg (by norm_num) _
  induction i with
  | zero =>
    intro ϱ h1 h2
    simp only [pow_zero, div_one] at h1
    exact absurd h2 (not_lt.2 h1)
  | succ i ih =>
    intro ϱ h1 h2
    have hpow : (0 : ℝ) < 32 ^ (i + 1) := by positivity
    have hϱ : 0 < ϱ := lt_of_lt_of_le (div_pos hr₀ hpow) h1
    by_cases hbig : r₀ / 32 ≤ ϱ
    · refine (hM ϱ).trans (ENNReal.ofReal_le_ofReal ?_)
      have hone : 1 ≤ 32 / r₀ * ϱ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32)] at hbig
        linarith
      have h1le : 1 ≤ (32 / r₀ * ϱ) ^ γ := Real.one_le_rpow hone hγ
      rw [Real.mul_rpow (by positivity) hϱ.le] at h1le
      calc M ≤ M * ((32 / r₀) ^ γ * ϱ ^ γ) := le_mul_of_one_le_right hM0 h1le
        _ = M * (32 / r₀) ^ γ * ϱ ^ γ := by ring
        _ ≤ B * ϱ ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hϱ.le _)
    · push Not at hbig
      have h32ϱ : 32 * ϱ < r₀ := by
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 32)] at hbig
        linarith
      have hlow : r₀ / 32 ^ i ≤ 32 * ϱ := by
        rw [div_le_iff₀ hpow] at h1
        rw [div_le_iff₀ (by positivity)]
        rw [pow_succ] at h1
        linarith
      have hih := ih (32 * ϱ) hlow h32ϱ
      have hsplit : (32 * ϱ) ^ γ = 32 ^ γ * ϱ ^ γ :=
        Real.mul_rpow (by norm_num) hϱ.le
      by_contra hlt
      push Not at hlt
      have hadm : ENNReal.ofReal (K * (32 * ϱ) ^ γ) ≤ φ (32 * ϱ) := by
        refine le_trans ?_ (hlt.le.trans (hφ (by linarith)))
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hsplit]
        calc K * (32 ^ γ * ϱ ^ γ) = 32 ^ γ * K * ϱ ^ γ := by ring
          _ ≤ B * ϱ ^ γ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hϱ.le _)
      have hfail := h (32 * ϱ) ⟨by positivity, h32ϱ⟩ hadm
      have hdiv : 32 * ϱ / 32 = ϱ := by ring
      rw [hdiv] at hfail
      have hc : ENNReal.ofReal (2 * 32 ^ γ * (B * ϱ ^ γ)) < ENNReal.ofReal (B * (32 * ϱ) ^ γ) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        calc ENNReal.ofReal (2 * 32 ^ γ) * ENNReal.ofReal (B * ϱ ^ γ)
            ≤ ENNReal.ofReal (2 * 32 ^ γ) * φ ϱ := mul_le_mul_right hlt.le _
          _ < φ (32 * ϱ) := hfail
          _ ≤ ENNReal.ofReal (B * (32 * ϱ) ^ γ) := hih
      have hle : B * (32 * ϱ) ^ γ ≤ 2 * 32 ^ γ * (B * ϱ ^ γ) := by
        rw [hsplit]
        have : 0 ≤ B * (32 ^ γ * ϱ ^ γ) :=
          mul_nonneg hB0 (mul_nonneg h32 (Real.rpow_nonneg hϱ.le _))
        linarith
      exact absurd hc (not_lt.2 (ENNReal.ofReal_le_ofReal hle))

end A4helpers

/-- `lem:good-radii#scale-selection`: where the upper `γ`-density is
infinite, arbitrarily small radii satisfy both inequalities of (`eq:good-r`). -/
theorem lem_good_radii.scale_selection {n : ℕ} (Ξ : Measure (Fin n → ℝ)) [IsFiniteMeasure Ξ]
    (hΞ : ∃ K : Set (Fin n → ℝ), IsCompact K ∧ Ξ Kᶜ = 0)
    (x : Fin n → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hx : limsup (fun r : ℝ =>
      ENNReal.ofReal (r ^ (-γ)) * Ξ {y | len (y - x) ≤ r}) (𝓝[>] 0) = ⊤) :
    ∀ K : ℝ, 1 ≤ K → ∀ r₀ : ℝ, 0 < r₀ → ∃ r ∈ Set.Ioo 0 r₀,
      ENNReal.ofReal (K * r ^ γ) ≤ Ξ {y | len (y - x) ≤ r} ∧
      Ξ {y | len (y - x) ≤ r} ≤ ENNReal.ofReal (2 * 32 ^ γ) * Ξ {y | len (y - x) ≤ r / 32} := by
  -- The compact support of `Ξ` is not needed: finiteness of `Ξ` bounds every ball.
  obtain ⟨-, -, -⟩ := hΞ
  intro K _ r₀ hr₀
  by_contra hcon
  push Not at hcon
  set M := (Ξ Set.univ).toReal
  set B := max (32 ^ γ * K) (M * (32 / r₀) ^ γ)
  have hmono : Monotone (fun r : ℝ => Ξ {y | len (y - x) ≤ r}) :=
    fun a b hab => measure_mono (fun y (hy : len (y - x) ≤ a) => hy.trans hab)
  have hM : ∀ r : ℝ, Ξ {y | len (y - x) ≤ r} ≤ ENNReal.ofReal M := fun r =>
    (measure_mono (Set.subset_univ _)).trans (ENNReal.ofReal_toReal (measure_ne_top Ξ _)).ge
  have hbound : ∀ ϱ ∈ Set.Ioo 0 r₀,
      ENNReal.ofReal (ϱ ^ (-γ)) * Ξ {y | len (y - x) ≤ ϱ} ≤ ENNReal.ofReal B := by
    rintro ϱ ⟨hϱ, hϱr₀⟩
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (r₀ / ϱ) (by norm_num : (1 : ℝ) < 32)
    have hlow : r₀ / 32 ^ i ≤ ϱ := by
      rw [div_lt_iff₀ hϱ] at hi
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hle := A4_le_of_forall_doubling (fun r : ℝ => Ξ {y | len (y - x) ≤ r}) hmono M
      ENNReal.toReal_nonneg hM γ K r₀ hγ.le hr₀ hcon i ϱ hlow hϱr₀
    have hγpos : ϱ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hϱ γ).ne'
    calc ENNReal.ofReal (ϱ ^ (-γ)) * Ξ {y | len (y - x) ≤ ϱ}
        ≤ ENNReal.ofReal (ϱ ^ (-γ)) * ENNReal.ofReal (B * ϱ ^ γ) := mul_le_mul_right hle _
      _ = ENNReal.ofReal (ϱ ^ (-γ) * (B * ϱ ^ γ)) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg hϱ.le _)).symm
      _ = ENNReal.ofReal B := by
          rw [Real.rpow_neg hϱ.le]
          field_simp
  have hlim : limsup (fun r : ℝ =>
      ENNReal.ofReal (r ^ (-γ)) * Ξ {y | len (y - x) ≤ r}) (𝓝[>] 0) ≤ ENNReal.ofReal B :=
    limsup_le_of_le (h := Filter.mem_of_superset (Ioo_mem_nhdsGT hr₀) hbound)
  rw [hx] at hlim
  exact ENNReal.ofReal_ne_top (top_le_iff.1 hlim)

end PLaplace.Paper

end
