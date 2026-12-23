/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.DMOP.Predicates.Defs
public import LeanPool.SolaUnique.Library.DMOP.Products.Defs
public import LeanPool.SolaUnique.Library.DMOP.Products.Compact
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Narrow
public import LeanPool.SolaUnique.Library.DMOP.Predicates.Energy
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density
public import LeanPool.SolaUnique.Library.Sobolev.Product.BoundedZero
public import LeanPool.SolaUnique.Library.Sobolev.Product.Global
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
public import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityRepresentatives
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-!
# Recovery of the polar parts by bands

For a tail solution `(u, G, U)` (`IsTail`) and a sign `σ = ±1` with polar part `m` (`μp` for
`σ = 1`, `μm` for `σ = -1`), the band densities `b_t = t⁻¹ 1_{t ≤ σu < 2t} a(x,G)·G` are
nonnegative and integrable on `Ω`, and the measures `b_t dx` on `Ω` converge to `m` against every
bounded continuous test as `t → ∞` (`bands_of_isTail`).

Route.
* Nonnegativity is coercivity. For `t ≤ 0` the band is empty.
* The ramp `h_t(s) = min(1, max(0, (σs - t)/t))` (`DF3_ramp`) is written as the product of two
  truncation factors, `h_t(u) = z c` with `z = σ (T_{2t} u - T_t u)/t ∈ W^{1,p}_0(Ω)` and
  `c = 1/2 + σ T_t u/(2t) ∈ W^{1,p}(Ω)` (`DF3_ramp_prod`), where `T_k u` are the classes of
  `TruncationRep`. Bounded zero-trace products (`mul_memW10_of_bounded`) put `y = z c` and
  `w = y φ` in `W^{1,p}_0(Ω)`, for a smooth `φ` with bounded values and derivative
  (`exists_sobolev_of_memSobolev`, `memSobolev_of_bounded_smooth`), and give their gradients:
  `Dy = σ t⁻¹ 1_{t ≤ σu < 2t} G` exactly (`DF3_grad_coeff`), so no level-set argument is needed.
* `h_t(f) φ`, with `f` a quasi continuous version of `T_{2t} u`
(`exists_quasiContinuous_zeroTrace_rep`), is a quasi
  continuous version of `w`, equal to `h_t(T_{2t} U) φ` quasi everywhere on `Ω`, hence
  `|μd|`-a.e. The tail identity with `k = 2t` and partners `(1 ± σ) φ / 2` gives
  `∫ φ b_t = σ ∫ h_t(T_{2t} U) φ dμd - σ ∫ h_t(u) a(x,G)·Dφ + ∫ φ dm` (`DF3_identity`); with
  `φ = 1` it gives integrability of `b_t`.
* As `t → ∞` both correction terms tend to `0` by dominated convergence: `u` is real valued, and
  `U` is finite quasi everywhere on `Ω` (`energy_and_qe_finite_of_isTail`), hence `|μd|`-a.e.
  (`DF3_tendsto`). For a smooth test, `a(x,G)·Dφ` is integrable by the tail identity tested with
  `φ` itself (`DF3_hint`).
* The limit holds on the span of the smooth tests, dense in `C₀(Ω)` (`dense_smooth_testSpace`),
  and on the test `1`. An `ε/3` argument gives vague convergence of the finite measures
  `b_t dx`, and with the masses narrow convergence (`Radon.narrow_of_vague_mass`, `DF3_narrow`).

The proof uses `PLaplace.mul_memW10_of_bounded` (the bounded zero-trace product rule), since
the ramp `h_t(u)` is not odd in `u` and so is no combination of the truncation classes; and
`PLaplace.DMOP.energy_and_qe_finite_of_isTail` (the truncation energy and finiteness estimate),
since the limit of the bands is
`m + σ μd ⌊ {σU = +∞}` unless `U` is finite `|μd|`-a.e. The helper
`exists_quasiContinuous_zeroTrace_rep` uses `PLaplace.exists_zeroExtension` and
`PLaplace.Capacity.exists_preciseRep`.
Without a quasi continuous version of a truncation class the tail identity cannot be tested with
any test depending on `u`. The passage from quasi everywhere to `|μd|`-a.e. is proved here
`ae_of_isPolar_exception`.
-/

public section

section DF3Helpers

open MeasureTheory Filter Topology
open scoped ContDiff CompactlySupported BoundedContinuousFunction

namespace PLaplace.DMOP

/-- The signed ramp `h_t`: `0` for `σ s ≤ t`, `(σ s - t) / t` for `t ≤ σ s ≤ 2t`, `1` beyond. -/
noncomputable def DF3_ramp (σ t s : ℝ) : ℝ := max 0 (min 1 ((σ * s - t) / t))

/-- The ramp takes values in `[0, 1]`. -/
theorem DF3_abs_ramp_le (σ t s : ℝ) : |DF3_ramp σ t s| ≤ 1 := by
  unfold DF3_ramp
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

/-- The ramp is continuous. -/
theorem DF3_continuous_ramp (σ t : ℝ) : Continuous (DF3_ramp σ t) := by
  unfold DF3_ramp
  fun_prop

/-- The ramp vanishes where `σ s ≤ t`. -/
theorem DF3_ramp_eq_zero {σ t s : ℝ} (ht : 0 < t) (h : σ * s ≤ t) : DF3_ramp σ t s = 0 := by
  unfold DF3_ramp
  refine max_eq_left ((min_le_right _ _).trans ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le

/-- The ramp is `1` where `2t ≤ σ s`. -/
theorem DF3_ramp_eq_one {σ t s : ℝ} (ht : 0 < t) (h : 2 * t ≤ σ * s) : DF3_ramp σ t s = 1 := by
  unfold DF3_ramp
  rw [min_eq_left ((le_div_iff₀ ht).2 (by linarith)), max_eq_right zero_le_one]

/-- The ramp is `(σ s - t) / t` where `t ≤ σ s ≤ 2t`. -/
theorem DF3_ramp_eq_mid {σ t s : ℝ} (ht : 0 < t) (h1 : t ≤ σ * s) (h2 : σ * s ≤ 2 * t) :
    DF3_ramp σ t s = (σ * s - t) / t := by
  unfold DF3_ramp
  rw [min_eq_right ((div_le_iff₀ ht).2 (by linarith)),
    max_eq_right (div_nonneg (by linarith) ht.le)]

/-- The ramp vanishes on `[-t, t]`. -/
theorem DF3_ramp_eq_zero_of_abs {σ t s : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t) (hs : |s| ≤ t) :
    DF3_ramp σ t s = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  apply DF3_ramp_eq_zero ht
  rcases hσ with rfl | rfl <;> linarith

/-- Above `2t` the ramp is `(1 + σ) / 2`. -/
theorem DF3_ramp_of_gt {σ t s : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t) (hs : 2 * t < s) :
    DF3_ramp σ t s = (1 + σ) / 2 := by
  rcases hσ with rfl | rfl
  · rw [DF3_ramp_eq_one ht (by linarith)]
    norm_num
  · rw [DF3_ramp_eq_zero ht (by linarith)]
    norm_num

/-- Below `-2t` the ramp is `(1 - σ) / 2`. -/
theorem DF3_ramp_of_lt {σ t s : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t) (hs : s < -(2 * t)) :
    DF3_ramp σ t s = (1 - σ) / 2 := by
  rcases hσ with rfl | rfl
  · rw [DF3_ramp_eq_zero ht (by linarith)]
    norm_num
  · rw [DF3_ramp_eq_one ht (by linarith)]
    norm_num

/-- The ramp does not see the truncation at height `2t`. -/
theorem DF3_ramp_trunc {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t) (s : ℝ) :
    DF3_ramp σ t (max (-(2 * t)) (min s (2 * t))) = DF3_ramp σ t s := by
  rcases le_or_gt s (2 * t) with h1 | h1
  · rcases le_or_gt (-(2 * t)) s with h2 | h2
    · rw [min_eq_left h1, max_eq_right h2]
    · rw [min_eq_left h1, max_eq_left h2.le]
      rcases hσ with rfl | rfl
      · rw [DF3_ramp_eq_zero ht (by linarith), DF3_ramp_eq_zero ht (by linarith)]
      · rw [DF3_ramp_eq_one ht (by linarith), DF3_ramp_eq_one ht (by linarith)]
  · rw [min_eq_right h1.le, max_eq_right (by linarith)]
    rcases hσ with rfl | rfl
    · rw [DF3_ramp_eq_one ht (by linarith), DF3_ramp_eq_one ht (by linarith)]
    · rw [DF3_ramp_eq_zero ht (by linarith), DF3_ramp_eq_zero ht (by linarith)]

/-- The ramp as the product of the two truncation factors:
`σ (T_{2t} s - T_t s) / t · (1/2 + σ T_t s / (2t))`. -/
theorem DF3_ramp_prod {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t) (s : ℝ) :
    σ / t * (max (-(2 * t)) (min s (2 * t)) - max (-t) (min s t)) *
        (1 / 2 * 1 + σ / (2 * t) * max (-t) (min s t)) = DF3_ramp σ t s := by
  have ht' : t ≠ 0 := ht.ne'
  rcases le_or_gt s (-(2 * t)) with h1 | h1
  · rw [min_eq_left (by linarith), max_eq_left h1, min_eq_left (by linarith),
      max_eq_left (by linarith)]
    rcases hσ with rfl | rfl
    · rw [DF3_ramp_eq_zero ht (by linarith)]
      field_simp
      ring
    · rw [DF3_ramp_eq_one ht (by linarith)]
      field_simp
      ring
  rcases le_or_gt s (-t) with h2 | h2
  · rw [min_eq_left (by linarith), max_eq_right h1.le, min_eq_left (by linarith),
      max_eq_left h2]
    rcases hσ with rfl | rfl
    · rw [DF3_ramp_eq_zero ht (by linarith)]
      field_simp
      ring
    · rw [DF3_ramp_eq_mid ht (by linarith) (by linarith)]
      field_simp
      ring
  rcases le_or_gt s t with h3 | h3
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left h3,
      max_eq_right h2.le, sub_self, mul_zero, zero_mul]
    exact (DF3_ramp_eq_zero_of_abs hσ ht (abs_le.2 ⟨h2.le, h3⟩)).symm
  rcases le_or_gt s (2 * t) with h4 | h4
  · rw [min_eq_left h4, max_eq_right (by linarith), min_eq_right h3.le,
      max_eq_right (by linarith)]
    rcases hσ with rfl | rfl
    · rw [DF3_ramp_eq_mid ht (by linarith) (by linarith)]
      field_simp
      ring
    · rw [DF3_ramp_eq_zero ht (by linarith)]
      field_simp
      ring
  · rw [min_eq_right h4.le, max_eq_right (by linarith), min_eq_right h3.le,
      max_eq_right (by linarith)]
    rcases hσ with rfl | rfl
    · rw [DF3_ramp_eq_one ht (by linarith)]
      field_simp
      ring
    · rw [DF3_ramp_eq_zero ht (by linarith)]
      field_simp
      ring

/-- The gradient coefficient of the ramp written as the product of the two truncation factors:
`z Dc + c Dz = σ t⁻¹ 1_{t ≤ σ s < 2t} g`. -/
theorem DF3_grad_coeff {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t) (s g : ℝ) :
    σ / t * (max (-(2 * t)) (min s (2 * t)) - max (-t) (min s t)) *
        (1 / 2 * 0 + σ / (2 * t) * (if |s| < t then g else 0)) +
      (1 / 2 * 1 + σ / (2 * t) * max (-t) (min s t)) *
        (σ / t * ((if |s| < 2 * t then g else 0) - (if |s| < t then g else 0))) =
      if t ≤ σ * s ∧ σ * s < 2 * t then σ / t * g else 0 := by
  have ht' : t ≠ 0 := ht.ne'
  by_cases h1 : |s| < t
  · obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
    have h2 : |s| < 2 * t := by linarith
    have hb : ¬ (t ≤ σ * s ∧ σ * s < 2 * t) := by
      rintro ⟨hb, -⟩
      rcases hσ with rfl | rfl <;> linarith
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right hb, min_eq_left (by linarith), max_eq_right
        (by linarith),
      min_eq_left h1b.le, max_eq_right h1a.le]
    ring
  · rw [ite_eq_right h1]
    have h1' := not_lt.1 h1
    by_cases h2 : |s| < 2 * t
    · obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
      rw [ite_eq_left h2, min_eq_left h2b.le, max_eq_right h2a.le]
      rcases le_or_gt 0 s with h0 | h0
      · rw [abs_of_nonneg h0] at h1'
        rw [min_eq_right h1', max_eq_right (by linarith)]
        rcases hσ with rfl | rfl
        · rw [ite_eq_left ⟨by linarith, by linarith⟩]
          field_simp
          ring
        · rw [ite_eq_right (by rintro ⟨h, -⟩; linarith)]
          field_simp
          ring
      · rw [abs_of_neg h0] at h1'
        rw [min_eq_left (by linarith), max_eq_left (by linarith)]
        rcases hσ with rfl | rfl
        · rw [ite_eq_right (by rintro ⟨h, -⟩; linarith)]
          field_simp
          ring
        · rw [ite_eq_left ⟨by linarith, by linarith⟩]
          field_simp
          ring
    · rw [ite_eq_right h2]
      have h2' := not_lt.1 h2
      have hb : ¬ (t ≤ σ * s ∧ σ * s < 2 * t) := by
        rintro ⟨hb1, hb2⟩
        rcases le_or_gt 0 s with h0 | h0
        · rw [abs_of_nonneg h0] at h2'
          rcases hσ with rfl | rfl <;> linarith
        · rw [abs_of_neg h0] at h2'
          rcases hσ with rfl | rfl <;> linarith
      rw [ite_eq_right hb]
      ring

/-- `|σ (T_{2t} s - T_t s) / t| ≤ 1`. -/
theorem DF3_abs_diff_le {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t) (s : ℝ) :
    |σ / t * (max (-(2 * t)) (min s (2 * t)) - max (-t) (min s t))| ≤ 1 := by
  have hd : |max (-(2 * t)) (min s (2 * t)) - max (-t) (min s t)| ≤ t := by
    rw [abs_le]
    rcases le_or_gt s (-(2 * t)) with h1 | h1
    · rw [min_eq_left (by linarith), max_eq_left h1, min_eq_left (by linarith),
        max_eq_left (by linarith)]
      constructor <;> linarith
    rcases le_or_gt s (-t) with h2 | h2
    · rw [min_eq_left (by linarith), max_eq_right h1.le, min_eq_left (by linarith),
        max_eq_left h2]
      constructor <;> linarith
    rcases le_or_gt s t with h3 | h3
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left h3,
        max_eq_right h2.le]
      constructor <;> linarith
    rcases le_or_gt s (2 * t) with h4 | h4
    · rw [min_eq_left h4, max_eq_right (by linarith), min_eq_right h3.le,
        max_eq_right (by linarith)]
      constructor <;> linarith
    · rw [min_eq_right h4.le, max_eq_right (by linarith), min_eq_right h3.le,
        max_eq_right (by linarith)]
      constructor <;> linarith
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [abs_mul, abs_div, hσ1, abs_of_pos ht, div_mul_eq_mul_div, one_mul, div_le_one ht]
  exact hd

/-- `|1/2 + σ T_t s / (2t)| ≤ 1`. -/
theorem DF3_abs_half_le {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t) (s : ℝ) :
    |1 / 2 * 1 + σ / (2 * t) * max (-t) (min s t)| ≤ 1 := by
  have h1 : -t ≤ max (-t) (min s t) := le_max_left _ _
  have h2 : max (-t) (min s t) ≤ t := max_le (by linarith) (min_le_right _ _)
  have ht2 : 0 < 2 * t := by positivity
  rw [abs_le]
  rcases hσ with rfl | rfl
  · constructor
    · have : -(1 : ℝ) / 2 ≤ 1 / (2 * t) * max (-t) (min s t) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ht2]
        linarith
      linarith
    · have : 1 / (2 * t) * max (-t) (min s t) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ht2]
        linarith
      linarith
  · constructor
    · have : -(1 : ℝ) / 2 ≤ -1 / (2 * t) * max (-t) (min s t) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ht2]
        linarith
      linarith
    · have : -1 / (2 * t) * max (-t) (min s t) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ ht2]
        linarith
      linarith

/-- The dot product is linear in its second argument. -/
theorem DF3_dot_add_smul {n : ℕ} (z d e : Fin n → ℝ) (α β : ℝ) :
    dot z (α • d + β • e) = α * dot z d + β * dot z e := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The dot product against a multiple. -/
theorem DF3_dot_smul {n : ℕ} (z g : Fin n → ℝ) (c : ℝ) : dot z (c • g) = c * dot z g := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The empty set has zero capacity. -/
theorem DF3_capacity_empty {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] :
    capacity p (∅ : Set (Fin n → ℝ)) = 0 := by
  have hp : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one Fact.out
  refine le_antisymm ((iInf₂_le (0 : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    ⟨∅, isOpen_empty, subset_rfl, by simp⟩).trans (le_of_eq ?_)) bot_le
  rw [norm_zero, Real.zero_rpow hp.ne', ENNReal.ofReal_zero]

/-- A function continuous on `S` is quasi continuous on `S`. -/
theorem DF3_isQuasiContinuousOn_of_continuousOn {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    {S : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f S) :
    IsQuasiContinuousOn p S f := fun ε hε =>
  ⟨∅, isOpen_empty, by rw [DF3_capacity_empty]; exact ENNReal.ofReal_pos.2 hε,
    by rw [Set.sdiff_empty]; exact hf⟩

private theorem DF3_scaled_smooth {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {r c' C : ℝ} (hr1 : 1 ≤ r)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc' : |c'| ≤ 1)
    (hbound : ∀ x, |c' * φ x| ≤ C) (hDφC : ∀ x, ‖fderiv ℝ φ x‖ ≤ C) :
    MemSobolev Ω r hr1 (fun x => c' * φ x)
      (fun x i => fderiv ℝ (fun x => c' * φ x) x (Pi.single i 1)) ∧
    MemLp (fun x => c' * φ x) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  refine ⟨memSobolev_of_bounded_smooth hΩ hr1 (contDiff_const.mul hφ) hbound ?_, ?_⟩
  · intro x
    rw [fderiv_const_mul (hφ.differentiable (by simp) x) c', norm_smul, Real.norm_eq_abs]
    calc |c'| * ‖fderiv ℝ φ x‖ ≤ 1 * C := mul_le_mul hc' (hDφC x) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  · exact memLp_top_of_bound ((continuous_const.mul hφ.continuous).aestronglyMeasurable) C
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hbound x)

private theorem DF3_integrable_summand {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {σ : ℝ} (hσσ : σ * σ = 1) {f g : X → ℝ}
    (hf : Integrable f μ) (hfg : Integrable (fun x => f x + σ * g x) μ) :
    Integrable g μ := by
  have hB2 : Integrable (fun x => σ * g x) μ :=
    (hfg.sub hf).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]
      ring)
  exact (hB2.const_mul σ).congr (Eventually.of_forall fun x => by
    change σ * (σ * g x) = g x
    rw [← mul_assoc, hσσ, one_mul])

/-- The band identity at one height `t > 0`, for a smooth `φ` with bounded values and derivative:
the tail formulation tested with `w = h_t(u) φ` (partners `φ` on the side of `σ`, `0` on the
other) gives `∫ φ b_t = σ ∫ h_t(T_{2t} U) φ dμd - σ ∫ h_t(u) a(x,G)·Dφ + ∫ φ dm`, where `b_t` is
the band density; the band density times `φ` is integrable. -/
theorem DF3_identity {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : IsTail hn Ω hΩ p hp a μd μp μm u G U)
    (σ : ℝ) (m : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hσm : (σ = 1 ∧ m = μp) ∨ (σ = -1 ∧ m = μm))
    {t : ℝ} (ht : 0 < t) {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) {C : ℝ}
    (hφC : ∀ x, |φ x| ≤ C) (hDφC : ∀ x, ‖fderiv ℝ φ x‖ ≤ C)
    (hint : Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Integrable (fun x => φ x * {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
        (fun y => dot (a y (G y)) (G y) / t) x) (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), φ x * {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
          (fun y => dot (a y (G y)) (G y) / t) x =
        σ * (∫ᵛ x, DF3_ramp σ t ((max ((-(2 * t) : ℝ) : EReal)
            (min ((2 * t : ℝ) : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x ∂<•μd) -
          σ * (∫ x in (Ω : Set (Fin n → ℝ)), DF3_ramp σ t (u x) *
            dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) +
          ∫ x, φ (x : Fin n → ℝ) ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)) := by
  obtain ⟨⟨hum, -, -, -, htr⟩, -, htest⟩ := hT
  have hσ : σ = 1 ∨ σ = -1 := hσm.imp (fun h => h.1) (fun h => h.1)
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hn0 : 0 < n := by omega
  have hp1 : (1 : ℝ) ≤ p := hp.le
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have ht2 : 0 < 2 * t := by positivity
  obtain ⟨v₁, hv₁0, hv₁v, hv₁g, -⟩ := htr t ht
  obtain ⟨v₂, hv₂0, hv₂v, hv₂g, hv₂qe⟩ := htr (2 * t) ht2
  -- the constant `1` and the factor `φ` as graph elements
  obtain ⟨one, hone_v, hone_g⟩ := exists_sobolev_of_memSobolev hp1
    (memSobolev_of_bounded_smooth hΩ hp1 (f := fun _ => (1 : ℝ)) contDiff_const (C := 1)
      (fun _ => by simp) (fun _ => by simp))
  have hone_g' : (fun x => WithLp.ofLp (one.grad x))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun _ => (0 : Fin n → ℝ) :=
    hone_g.trans (Eventually.of_forall fun x => by
      funext i
      simp)
  obtain ⟨b, hb_v, hb_g⟩ :=
    exists_sobolev_of_memSobolev hp1 (memSobolev_of_bounded_smooth hΩ hp1 hφ hφC hDφC)
  -- the two truncation factors `z = σ (T_{2t} u - T_t u) / t` and `c = 1/2 + σ T_t u / (2t)`
  let z : zeroTraceSubspace Ω p :=
    ⟨(σ / t) • (v₂ - v₁), Submodule.smul_mem _ _ (Submodule.sub_mem _ hv₂0 hv₁0)⟩
  let c : SobolevSpace Ω p := (1 / 2 : ℝ) • one + (σ / (2 * t)) • v₁
  have hzv : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), (z : SobolevSpace Ω p).value x =
      σ / t * (max (-(2 * t)) (min (u x) (2 * t)) - max (-t) (min (u x) t)) := by
    have e : (z : SobolevSpace Ω p).value = (σ / t) • (v₂.value - v₁.value) := rfl
    filter_upwards [Lp.coeFn_smul (σ / t) (v₂.value - v₁.value),
      Lp.coeFn_sub v₂.value v₁.value, hv₁v, hv₂v] with x h1 h2 h3 h4
    rw [e, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, smul_eq_mul]
    rfl
  have hzg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      WithLp.ofLp ((z : SobolevSpace Ω p).grad x) =
        (σ / t) • ((if |u x| < 2 * t then G x else 0) - (if |u x| < t then G x else 0)) := by
    have e : (z : SobolevSpace Ω p).grad = (σ / t) • (v₂.grad - v₁.grad) := rfl
    filter_upwards [Lp.coeFn_smul (σ / t) (v₂.grad - v₁.grad),
      Lp.coeFn_sub v₂.grad v₁.grad, hv₁g, hv₂g] with x h1 h2 h3 h4
    rw [e, h1, Pi.smul_apply, h2, Pi.sub_apply, WithLp.ofLp_smul, WithLp.ofLp_sub, h3, h4]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hcv : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      c.value x = 1 / 2 * 1 + σ / (2 * t) * max (-t) (min (u x) t) := by
    have e : c.value = (1 / 2 : ℝ) • one.value + (σ / (2 * t)) • v₁.value := rfl
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • one.value) ((σ / (2 * t)) • v₁.value),
      Lp.coeFn_smul (1 / 2 : ℝ) one.value, Lp.coeFn_smul (σ / (2 * t)) v₁.value, hone_v, hv₁v]
      with x h1 h2 h3 h4 h5
    rw [e, h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, smul_eq_mul,
      smul_eq_mul]
    rfl
  have hcg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      WithLp.ofLp (c.grad x) =
        (1 / 2 : ℝ) • (0 : Fin n → ℝ) + (σ / (2 * t)) • (if |u x| < t then G x else 0) := by
    have e : c.grad = (1 / 2 : ℝ) • one.grad + (σ / (2 * t)) • v₁.grad := rfl
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • one.grad) ((σ / (2 * t)) • v₁.grad),
      Lp.coeFn_smul (1 / 2 : ℝ) one.grad, Lp.coeFn_smul (σ / (2 * t)) v₁.grad, hone_g', hv₁g]
      with x h1 h2 h3 h4 h5
    rw [e, h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, WithLp.ofLp_smul, h4, h5]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hz_top : MemLp (z : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (hzv.mono fun x hx => by
      rw [hx, Real.norm_eq_abs]
      exact DF3_abs_diff_le hσ ht (u x))
  have hc_top : MemLp c.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (hcv.mono fun x hx => by
      rw [hx, Real.norm_eq_abs]
      exact DF3_abs_half_le hσ ht (u x))
  -- the ramp `y = h_t(u) = z c ∈ W^{1,p}_0(Ω)`
  obtain ⟨y, hy⟩ := mul_memW10_of_bounded z c hz_top hc_top
  have hyv : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (y : SobolevSpace Ω p).value x = DF3_ramp σ t (u x) := by
    filter_upwards [hy.1, hzv, hcv] with x h1 h2 h3
    rw [h1, h2, h3]
    exact DF3_ramp_prod hσ ht (u x)
  have hyg : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      WithLp.ofLp ((y : SobolevSpace Ω p).grad x) =
        if t ≤ σ * u x ∧ σ * u x < 2 * t then (σ / t) • G x else 0 := by
    filter_upwards [hy.2, hzv, hcv, hzg, hcg] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
    funext i
    have key := DF3_grad_coeff hσ ht (u x) (G x i)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply,
      ite_apply] at key ⊢
    exact key
  have hy_top : MemLp (y : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (hyv.mono fun x hx => by
      rw [hx, Real.norm_eq_abs]
      exact DF3_abs_ramp_le σ t (u x))
  have hb_top : MemLp b.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) C (hb_v.mono fun x hx => by
      rw [hx, Real.norm_eq_abs]
      exact hφC x)
  -- the test `w = h_t(u) φ ∈ W^{1,p}_0(Ω)`
  obtain ⟨w, hw⟩ := mul_memW10_of_bounded y b hy_top hb_top
  have hwv : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      (w : SobolevSpace Ω p).value x = DF3_ramp σ t (u x) * φ x := by
    filter_upwards [hw.1, hyv, hb_v] with x h1 h2 h3
    rw [h1, h2, h3]
  have hbound : ∀ c' : ℝ, |c'| ≤ 1 → ∀ x, |c' * φ x| ≤ C := fun c' hc' x => by
    rw [abs_mul]
    calc |c'| * |φ x| ≤ 1 * C := mul_le_mul hc' (hφC x) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hw_top : MemLp (w : SobolevSpace Ω p).value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) C (hwv.mono fun x hx => by
      rw [hx, Real.norm_eq_abs]
      exact hbound _ (DF3_abs_ramp_le σ t (u x)) x)
  set B : (Fin n → ℝ) → ℝ := {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
    (fun y => dot (a y (G y)) (G y) / t) with hB
  have hdot : (fun x => dot (a x (G x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x)))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => DF3_ramp σ t (u x) *
        dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) + σ * (φ x * B x) := by
    filter_upwards [hw.2, hyv, hb_v, hb_g, hyg] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, DF3_dot_add_smul]
    congr 1
    simp only [hB, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs
    · rw [DF3_dot_smul]
      ring
    · simp [dot]
  -- a quasi continuous version of `w` on `Ω`
  obtain ⟨f, hfq, hff⟩ := exists_quasiContinuous_zeroTrace_rep hn0 hp Ω v₂ hv₂0
  have hfU := hv₂qe f hfq hff
  set wt : (Fin n → ℝ) → ℝ := fun x => DF3_ramp σ t (f x) * φ x with hwt_def
  have hwtq : IsQuasiContinuousOn p (Ω : Set (Fin n → ℝ)) wt := by
    intro ε hε
    obtain ⟨O, hO, hOc, hfc⟩ := hfq ε hε
    exact ⟨O, hO, hOc, ((DF3_continuous_ramp σ t).comp_continuousOn hfc).mul
      hφ.continuous.continuousOn⟩
  have hwtw : wt =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (w : SobolevSpace Ω p).value := by
    filter_upwards [hff, hv₂v, hwv] with x h1 h2 h3
    rw [h3, hwt_def]
    change DF3_ramp σ t (f x) * φ x = _
    rw [h1, h2]
    change DF3_ramp σ t (max (-(2 * t)) (min (u x) (2 * t))) * φ x = _
    rw [DF3_ramp_trunc hσ ht]
  -- the tail identity for `w`, with partners `(1 + σ) φ / 2` and `(1 - σ) φ / 2`
  have hr : (n : ℝ) < n + 1 := by linarith
  have hr1 : (1 : ℝ) ≤ n + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hpart := fun c' hc' => (DF3_scaled_smooth hΩ hr1 hφ hc' (hbound c' hc') hDφC).1
  have htopc := fun c' hc' => (DF3_scaled_smooth hΩ hr1 hφ hc' (hbound c' hc') hDφC).2
  have hσp : |(1 + σ) / 2| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : |(1 - σ) / 2| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hI, -, -, -, heq⟩ := htest (w : SobolevSpace Ω p) w.2 hw_top (2 * t) ((n : ℝ) + 1)
    (fun x => (1 + σ) / 2 * φ x) (fun x => (1 - σ) / 2 * φ x) ht2 hr
    ⟨_, hpart _ hσp⟩ ⟨_, hpart _ hσn⟩ (htopc _ hσp) (htopc _ hσn)
    (continuous_const.mul hφ.continuous).continuousOn
    (continuous_const.mul hφ.continuous).continuousOn
    (by
      filter_upwards [hwv] with x hx hux
      rw [hx, DF3_ramp_of_gt hσ ht hux])
    (by
      filter_upwards [hwv] with x hx hux
      rw [hx, DF3_ramp_of_lt hσ ht hux])
    wt hwtq hwtw
  -- splitting the left side
  have hI1 : Integrable (fun x => DF3_ramp σ t (u x) *
      dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hint.bdd_mul (((DF3_continuous_ramp σ t).measurable.comp_aemeasurable hum).aestronglyMeasurable)
      (c := 1) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact DF3_abs_ramp_le σ t (u x))
  have hsum := hI.congr hdot
  have hBi := DF3_integrable_summand hσσ hI1 hsum
  refine ⟨hBi, ?_⟩
  have hL : (∫ x in (Ω : Set (Fin n → ℝ)),
      dot (a x (G x)) (WithLp.ofLp ((w : SobolevSpace Ω p).grad x))) =
      (∫ x in (Ω : Set (Fin n → ℝ)), DF3_ramp σ t (u x) *
        dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) +
        σ * ∫ x in (Ω : Set (Fin n → ℝ)), φ x * B x := by
    rw [integral_congr_ae hdot, integral_add hI1 (hBi.const_mul σ), integral_const_mul]
  -- from quasi everywhere on `Ω` to `|μd|`-a.e.
  have hae : (fun x : ↥(Problem.dirichlet.carrier Ω) => wt x) =ᵐ[μd.variation]
      fun x => DF3_ramp σ t ((max ((-(2 * t) : ℝ) : EReal)
        (min ((2 * t : ℝ) : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x := by
    have hvar : μd.variation = μd.totalVariation :=
      (SignedMeasure.totalVariation_eq_variation μd).symm
    have hset : Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
        ¬ f x = (max ((-(2 * t) : ℝ) : EReal)
          (min ((2 * t : ℝ) : EReal) (U (x : Fin n → ℝ)))).toReal} =
        {y | y ∈ (Ω : Set (Fin n → ℝ)) ∧
          ¬ f y = (max ((-(2 * t) : ℝ) : EReal) (min ((2 * t : ℝ) : EReal) (U y))).toReal} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
      · rintro ⟨hy, hne⟩
        exact ⟨⟨y, hy⟩, hne, rfl⟩
    have hq : IsPolar p (Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
        ¬ f x = (max ((-(2 * t) : ℝ) : EReal)
          (min ((2 * t : ℝ) : EReal) (U (x : Fin n → ℝ)))).toReal}) := by
      rw [hset]
      exact hfU
    have hae0 := ae_of_isPolar_exception (ρ := μd.totalVariation) hd.2.1 hq
    rw [hvar]
    filter_upwards [hae0] with x hx
    change DF3_ramp σ t (f x) * φ x = _
    rw [hx]
  rw [VectorMeasure.integral_congr_ae hae, hL] at heq
  simp only [integral_const_mul] at heq
  rcases hσm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linear_combination heq
  · linear_combination (-1 : ℝ) * heq

/-- For a smooth `φ` with bounded values and derivative and integrable `a(x,G)·Dφ`, the band
integrals `∫_Ω φ b_t` converge to `∫ φ dm` as `t → ∞`: in `DF3_identity` the diffuse term tends to
`0` by dominated convergence, since `U` is finite quasi everywhere on `Ω`, hence `|μd|`-a.e., and
the term `∫ h_t(u) a(x,G)·Dφ` tends to `0` by dominated convergence, since `u` is real valued. -/
theorem DF3_tendsto {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : IsTail hn Ω hΩ p hp a μd μp μm u G U)
    (σ : ℝ) (m : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hσm : (σ = 1 ∧ m = μp) ∨ (σ = -1 ∧ m = μm))
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) {C : ℝ}
    (hφC : ∀ x, |φ x| ≤ C) (hDφC : ∀ x, ‖fderiv ℝ φ x‖ ≤ C)
    (hint : Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    Tendsto (fun t : ℝ => ∫ x in (Ω : Set (Fin n → ℝ)),
        φ x * {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
          (fun y => dot (a y (G y)) (G y) / t) x) atTop
      (𝓝 (∫ x, φ (x : Fin n → ℝ) ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
  have hσ : σ = 1 ∨ σ = -1 := hσm.imp (fun h => h.1) (fun h => h.1)
  have hfin := (energy_and_qe_finite_of_isTail hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield
    μ μd μp μm hd hT).2
  have hum := hT.1.1
  have hUm := hT.1.2.2.1
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  have hrb : ∀ r : ℝ, |r| ≤ 1 → ∀ x, |r * φ x| ≤ C := fun r hr x => by
    rw [abs_mul]
    calc |r| * |φ x| ≤ 1 * C := mul_le_mul hr (hφC x) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  -- the diffuse term
  have hA : Tendsto (fun t : ℝ => ∫ᵛ x, DF3_ramp σ t ((max ((-(2 * t) : ℝ) : EReal)
      (min ((2 * t : ℝ) : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x ∂<•μd) atTop (𝓝 0) := by
    have : IsFiniteMeasure μd.variation := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      infer_instance
    have hset : Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
        ¬ (U (x : Fin n → ℝ) ≠ ⊥ ∧ U (x : Fin n → ℝ) ≠ ⊤)} =
        {y | y ∈ (Ω : Set (Fin n → ℝ)) ∧ ¬ (U y ≠ ⊥ ∧ U y ≠ ⊤)} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
      · rintro ⟨hy, hne⟩
        exact ⟨⟨y, hy⟩, hne, rfl⟩
    have hq : IsPolar p (Subtype.val '' {x : ↥(Problem.dirichlet.carrier Ω) |
        ¬ (U (x : Fin n → ℝ) ≠ ⊥ ∧ U (x : Fin n → ℝ) ≠ ⊤)}) := by
      rw [hset]
      exact hfin
    have hfinae : ∀ᵐ x : ↥(Problem.dirichlet.carrier Ω) ∂μd.variation,
        U (x : Fin n → ℝ) ≠ ⊥ ∧ U (x : Fin n → ℝ) ≠ ⊤ := by
      rw [← SignedMeasure.totalVariation_eq_variation]
      exact ae_of_isPolar_exception hd.2.1 hq
    have h : Tendsto (fun t : ℝ => ∫ᵛ x, DF3_ramp σ t ((max ((-(2 * t) : ℝ) : EReal)
        (min ((2 * t : ℝ) : EReal) (U (x : Fin n → ℝ)))).toReal) * φ x ∂<•μd) atTop
        (𝓝 (∫ᵛ _x : ↥(Problem.dirichlet.carrier Ω), (0 : ℝ) ∂<•μd)) := by
      refine VectorMeasure.tendsto_integral_filter_of_norm_le_const
        (Eventually.of_forall fun t => ?_) ⟨C, Eventually.of_forall fun t =>
          Eventually.of_forall fun x => ?_⟩ ?_
      · exact (((DF3_continuous_ramp σ t).measurable.comp
          ((measurable_const.max (measurable_const.min
            (hUm.comp measurable_subtype_coe))).ereal_toReal)).mul
          (hφ.continuous.measurable.comp measurable_subtype_coe)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact hrb _ (DF3_abs_ramp_le _ _ _) _
      · filter_upwards [hfinae] with x hx
        have hUr : U (x : Fin n → ℝ) = ((U (x : Fin n → ℝ)).toReal : EReal) :=
          (EReal.coe_toReal hx.2 hx.1).symm
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop
          (|(U (x : Fin n → ℝ)).toReal| + 1)).mono fun t ht => ?_)
        have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
        have hr1 := abs_le.1 (show |(U (x : Fin n → ℝ)).toReal| ≤ t by linarith)
        beta_reduce
        rw [hUr, ← EReal.coe_strictMono.monotone.map_min,
          ← EReal.coe_strictMono.monotone.map_max, EReal.toReal_coe,
          min_eq_right (by linarith), max_eq_right (by linarith),
          DF3_ramp_eq_zero_of_abs hσ ht0 (by linarith), zero_mul]
    rwa [VectorMeasure.integral_zero] at h
  -- the term `∫ h_t(u) a(x,G)·Dφ`
  have hI : Tendsto (fun t : ℝ => ∫ x in (Ω : Set (Fin n → ℝ)), DF3_ramp σ t (u x) *
      dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (μ := volume.restrict (Ω : Set (Fin n → ℝ)))
      (F := fun (t : ℝ) x => DF3_ramp σ t (u x) *
        dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) (f := fun _ => (0 : ℝ))
      (fun x => ‖dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))‖)
      (Eventually.of_forall fun t =>
        ((DF3_continuous_ramp σ t).measurable.comp_aemeasurable hum).aestronglyMeasurable.mul
          hint.aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun x => by
        rw [norm_mul]
        calc ‖DF3_ramp σ t (u x)‖ * ‖dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))‖
            ≤ 1 * ‖dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1))‖ := by
              gcongr
              rw [Real.norm_eq_abs]
              exact DF3_abs_ramp_le _ _ _
          _ = _ := one_mul _)
      hint.norm
      (Eventually.of_forall fun x => tendsto_const_nhds.congr'
        ((eventually_ge_atTop (|u x| + 1)).mono fun t ht => by
          have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
          beta_reduce
          rw [DF3_ramp_eq_zero_of_abs hσ ht0 (by linarith), zero_mul]))
    rwa [integral_zero] at h
  -- the identity at every height `t > 0`
  have key := (eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
    (DF3_identity hn Ω hΩ p hp a μ μd μp μm hd hT σ m hσm ht hφ hφC hDφC hint).2
  have hlim := ((hA.const_mul σ).sub (hI.const_mul σ)).add_const
    (∫ x, φ (x : Fin n → ℝ) ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)))
  simp only [mul_zero, sub_self, zero_add] at hlim
  exact hlim.congr' (key.mono fun t ht => ht.symm)

/-- For a smooth test `φ` with compact support in `Ω`, `a(x,G)·Dφ` is integrable on `Ω`: the tail
formulation tested with the class of `φ` itself, which is quasi continuous since continuous. -/
theorem DF3_hint {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : IsTail hn Ω hΩ p hp a μd μp μm u G U)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (Ω : Set (Fin n → ℝ))) {C : ℝ}
    (hφC : ∀ x, |φ x| ≤ C) (hDφC : ∀ x, ‖fderiv ℝ φ x‖ ≤ C) :
    Integrable (fun x => dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
  obtain ⟨-, -, htest⟩ := hT
  have hp1 : (1 : ℝ) ≤ p := hp.le
  obtain ⟨b, hb_v, hb_g⟩ :=
    exists_sobolev_of_memSobolev hp1 (memSobolev_of_bounded_smooth hΩ hp1 hφ hφC hDφC)
  have hb0 : b ∈ zeroTraceSubspace Ω p :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, hc, hs, hb_v, hb_g⟩)
  have hr : (n : ℝ) < n + 1 := by linarith
  have hr1 : (1 : ℝ) ≤ n + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hφtop : MemLp φ ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    memLp_top_of_bound hφ.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hφC x)
  have hb_top : MemLp b.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hφtop.ae_eq hb_v.symm
  obtain ⟨hI, -⟩ := htest b hb0 hb_top 1 ((n : ℝ) + 1) φ φ one_pos hr
    ⟨_, memSobolev_of_bounded_smooth hΩ hr1 hφ hφC hDφC⟩ ⟨_, memSobolev_of_bounded_smooth hΩ hr1
        hφ hφC hDφC⟩
    hφtop hφtop hφ.continuous.continuousOn hφ.continuous.continuousOn
    (hb_v.mono fun x hx _ => hx) (hb_v.mono fun x hx _ => hx) φ
    (DF3_isQuasiContinuousOn_of_continuousOn hφ.continuous.continuousOn) hb_v.symm
  refine hI.congr ?_
  filter_upwards [hb_g] with x hx
  rw [hx]

/-- The finite measures `D_t ν₀` with nonnegative integrable densities `D_t` converge narrowly to
`m` as `t → ∞` when their masses converge to that of `m` and every compactly supported continuous
test is uniformly approximated by bounded continuous tests along which the integrals converge:
vague convergence by an `ε/3` argument, then `PLaplace.Radon.narrow_of_vague_mass`. -/
theorem DF3_narrow {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (ν₀ : Measure X)
    (D : ℝ → X → ℝ) (hD0 : ∀ t, ∀ᵐ x ∂ν₀, 0 ≤ D t x) (hDi : ∀ t, Integrable (D t) ν₀)
    (m : FiniteMeasure X)
    (happrox : ∀ φ : C_c(X, ℝ), ∀ δ : ℝ, 0 < δ → ∃ ψ : X →ᵇ ℝ, (∀ x, |φ x - ψ x| ≤ δ) ∧
      Tendsto (fun t => ∫ x, ψ x * D t x ∂ν₀) atTop (𝓝 (∫ x, ψ x ∂(m : Measure X))))
    (hmass : Tendsto (fun t => ∫ x, D t x ∂ν₀) atTop (𝓝 ((m : Measure X).real Set.univ))) :
    ∀ φ : X →ᵇ ℝ, Tendsto (fun t => ∫ x, φ x * D t x ∂ν₀) atTop
      (𝓝 (∫ x, φ x ∂(m : Measure X))) := by
  intro φ
  let β : ℝ → FiniteMeasure X := fun t =>
    ⟨ν₀.withDensity (fun x => ENNReal.ofReal (D t x)),
      isFiniteMeasure_withDensity_ofReal (hDi t).2⟩
  have hβ : ∀ t (g : X → ℝ), ∫ x, g x ∂(β t : Measure X) = ∫ x, g x * D t x ∂ν₀ := by
    intro t g
    change ∫ x, g x ∂(ν₀.withDensity fun x => ENNReal.ofReal (D t x)) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hDi t).1.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ((hD0 t).mono fun x hx => ?_)
    change (ENNReal.ofReal (D t x)).toReal • g x = g x * D t x
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  have hmr : ∀ μ' : FiniteMeasure X, (μ'.mass : ℝ) = (μ' : Measure X).real Set.univ :=
    fun μ' => by
      rw [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  have hmassβ : Tendsto (fun t => (β t).mass) atTop (𝓝 m.mass) := by
    have h1 : ∀ t, ∫ x, D t x ∂ν₀ = ((β t).mass : ℝ) := fun t => by
      have h := hβ t (fun _ => 1)
      simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
      rw [hmr, h]
    rw [← NNReal.tendsto_coe, hmr m]
    exact hmass.congr h1
  have hvague : ∀ φ : C_c(X, ℝ), Tendsto (fun t => ∫ x, φ x ∂(β t : Measure X)) atTop
      (𝓝 (∫ x, φ x ∂(m : Measure X))) := by
    intro φ
    simp only [hβ]
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M := (m : Measure X).real Set.univ with hM
    have hM0 : 0 ≤ M := measureReal_nonneg
    have hδ : 0 < ε / (3 * (M + 2)) := by positivity
    obtain ⟨ψ, hψ, hψt⟩ := happrox φ _ hδ
    obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    filter_upwards [Metric.tendsto_nhds.1 hψt (ε / 3) (by positivity),
      hmass.eventually (gt_mem_nhds (show M < M + 1 by linarith))] with t h1 h2
    have hφi : Integrable (fun x => φ x * D t x) ν₀ :=
      (hDi t).bdd_mul φ.continuous.aestronglyMeasurable (c := Cφ) (Eventually.of_forall hCφ)
    have hψi : Integrable (fun x => ψ x * D t x) ν₀ :=
      (hDi t).bdd_mul ψ.continuous.aestronglyMeasurable (c := ‖ψ‖)
        (Eventually.of_forall fun x => ψ.norm_coe_le_norm x)
    have hφm : Integrable (fun x => φ x) (m : Measure X) :=
      (integrable_const Cφ).mono' φ.continuous.aestronglyMeasurable (Eventually.of_forall hCφ)
    have hψm : Integrable (fun x => ψ x) (m : Measure X) :=
      (integrable_const ‖ψ‖).mono' ψ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => ψ.norm_coe_le_norm x)
    have e1 : |∫ x, φ x * D t x ∂ν₀ - ∫ x, ψ x * D t x ∂ν₀| ≤
        ε / (3 * (M + 2)) * (M + 1) := by
      rw [← integral_sub hφi hψi]
      have h := norm_integral_le_of_norm_le ((hDi t).const_mul (ε / (3 * (M + 2))))
        (f := fun x => φ x * D t x - ψ x * D t x) ((hD0 t).mono fun x hx => by
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hx]
          exact mul_le_mul_of_nonneg_right (hψ x) hx)
      rw [integral_const_mul, Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left h2.le hδ.le)
    have e2 : |∫ x, ψ x ∂(m : Measure X) - ∫ x, φ x ∂(m : Measure X)| ≤
        ε / (3 * (M + 2)) * M := by
      rw [← integral_sub hψm hφm]
      have h := norm_integral_le_of_norm_le_const (μ := (m : Measure X))
        (f := fun x => ψ x - φ x) (C := ε / (3 * (M + 2)))
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact hψ x)
      rwa [Real.norm_eq_abs] at h
    have e3 : ε / (3 * (M + 2)) * (M + 1) + ε / (3 * (M + 2)) * M < 2 * ε / 3 := by
      rw [← mul_add, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [Real.dist_eq] at h1 ⊢
    have t1 := abs_sub_le (∫ x, φ x * D t x ∂ν₀) (∫ x, ψ x * D t x ∂ν₀)
      (∫ x, φ x ∂(m : Measure X))
    have t2 := abs_sub_le (∫ x, ψ x * D t x ∂ν₀) (∫ x, ψ x ∂(m : Measure X))
      (∫ x, φ x ∂(m : Measure X))
    linarith
  have hn := Radon.narrow_of_vague_mass hvague hmassβ
  exact ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hn) φ).congr fun t => hβ t φ

end PLaplace.DMOP

end DF3Helpers

open MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction NNReal

namespace PLaplace.DMOP

/-- For a tail solution and each sign `σ = ±1` with its polar part `m` (`μp` for `σ = 1`, `μm` for
`σ = -1`), the band densities `t⁻¹ 1_{t ≤ σ u < 2t} a(x, G) · G` are nonnegative and integrable on
`Ω` for every `t > 0`, and the measures they define converge to `m` against every bounded
continuous test on `Ω` as `t → ∞`. -/
theorem bands_of_isTail {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p ≤ (n : ℝ))
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν Λ : ℝ) (k₀ : (Fin n → ℝ) → ℝ)
    (ha : IsCaratheodory Ω a) (hν : 0 < ν) (hΛ : 0 < Λ)
    (hk₀ : MemLp k₀ (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hfield : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), 0 ≤ k₀ x ∧
      (∀ z : Fin n → ℝ, ν * len z ^ p ≤ dot (a x z) z ∧
        len (a x z) ≤ Λ * (k₀ x + len z ^ (p - 1))) ∧
      ∀ z y : Fin n → ℝ, z ≠ y → 0 < dot (a x z - a x y) (z - y))
    (μ μd : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (μp μm : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hd : IsCapacitaryDecomposition p Problem.dirichlet Ω hΩ μ μd μp μm)
    {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)} {U : (Fin n → ℝ) → EReal}
    (hT : IsTail hn Ω hΩ p hp a μd μp μm u G U)
    (σ : ℝ) (m : FiniteMeasure ↥(Problem.dirichlet.carrier Ω))
    (hσm : (σ = 1 ∧ m = μp) ∨ (σ = -1 ∧ m = μm)) :
    (∀ t : ℝ, 0 < t →
      (∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        0 ≤ {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
          (fun y => dot (a y (G y)) (G y) / t) x) ∧
      Integrable ({y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
          (fun y => dot (a y (G y)) (G y) / t)) (volume.restrict (Ω : Set (Fin n → ℝ)))) ∧
      ∀ φ : ↥(Problem.dirichlet.carrier Ω) →ᵇ ℝ,
        Tendsto (fun t : ℝ => ∫ x, φ x * {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
            (fun y => dot (a y (G y)) (G y) / t) (x : Fin n → ℝ)
            ∂(Measure.comap Subtype.val volume)) atTop
          (𝓝 (∫ x, φ x ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
  have hΩm : MeasurableSet (Ω : Set (Fin n → ℝ)) := Ω.isOpen.measurableSet
  -- nonnegativity of the band densities, at every height
  have hB0 : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), ∀ t : ℝ,
      0 ≤ {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
        (fun y => dot (a y (G y)) (G y) / t) x := by
    filter_upwards [hfield] with x hx t
    by_cases h : x ∈ {y | t ≤ σ * u y ∧ σ * u y < 2 * t}
    · rw [Set.indicator_of_mem h]
      have h1 := h.1
      have h2 := h.2
      have htpos : 0 < t := by linarith
      have hlen : 0 ≤ ν * len (G x) ^ p :=
        mul_nonneg hν.le (Real.rpow_nonneg (Real.sqrt_nonneg _) p)
      exact div_nonneg (hlen.trans (hx.2.1 (G x)).1) htpos.le
    · rw [Set.indicator_of_notMem h]
  -- the band density vanishes for `t ≤ 0`
  have hBneg : ∀ t : ℝ, t ≤ 0 → {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
      (fun y => dot (a y (G y)) (G y) / t) = 0 := by
    intro t ht
    funext x
    refine Set.indicator_of_notMem (fun h => ?_) _
    have h1 := h.1
    have h2 := h.2
    linarith
  -- the test `1`
  have hint1 : Integrable (fun x => dot (a x (G x))
      (fun i => fderiv ℝ (fun _ : Fin n → ℝ => (1 : ℝ)) x (Pi.single i 1)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    simp [dot]
  have hBi : ∀ t : ℝ, 0 < t → Integrable ({y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
      (fun y => dot (a y (G y)) (G y) / t)) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    fun t ht => (DF3_identity hn Ω hΩ p hp a μ μd μp μm hd hT σ m hσm ht
      (φ := fun _ => (1 : ℝ)) contDiff_const (C := 1) (fun _ => by simp) (fun _ => by simp)
      hint1).1.congr (Eventually.of_forall fun x => one_mul _)
  refine ⟨fun t ht => ⟨hB0.mono fun x hx => hx t, hBi t ht⟩, ?_⟩
  -- narrow convergence
  have : LocallyCompactSpace ↥(Problem.dirichlet.carrier Ω) := Ω.isOpen.locallyCompactSpace
  have hDi : ∀ t : ℝ, Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) =>
      {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator (fun y => dot (a y (G y)) (G y) / t)
        (x : Fin n → ℝ)) (Measure.comap Subtype.val volume) := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · rw [hBneg t ht]
      exact integrable_zero _ _ _
    · exact (integrableOn_iff_comap_subtypeVal hΩm).1 (hBi t ht)
  have hgi : ∀ (g : ZeroAtInftyContinuousMap ↥(Problem.dirichlet.carrier Ω) ℝ) (t : ℝ),
      Integrable (fun x => g x * {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
        (fun y => dot (a y (G y)) (G y) / t) (x : Fin n → ℝ))
        (Measure.comap Subtype.val volume) := fun g t =>
    (hDi t).bdd_mul g.continuous.aestronglyMeasurable (c := ‖g.toBCF‖)
      (Eventually.of_forall fun x => g.toBCF.norm_coe_le_norm x)
  have hgm : ∀ g : ZeroAtInftyContinuousMap ↥(Problem.dirichlet.carrier Ω) ℝ,
      Integrable (fun x => g x) (m : Measure ↥(Problem.dirichlet.carrier Ω)) := fun g =>
    (integrable_const ‖g.toBCF‖).mono' g.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => g.toBCF.norm_coe_le_norm x)
  -- convergence on the span of the smooth tests
  have hS : ∀ ψ ∈ smoothTestSubmodule Problem.dirichlet Ω hΩ,
      Tendsto (fun t : ℝ => ∫ x, ψ x * {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
          (fun y => dot (a y (G y)) (G y) / t) (x : Fin n → ℝ)
          ∂(Measure.comap Subtype.val volume)) atTop
        (𝓝 (∫ x, ψ x ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)))) := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨φ', hsm, hgφ⟩ := hg
      obtain ⟨hφ', hc, hs⟩ := hsm
      obtain ⟨C₁, hC₁⟩ := hφ'.continuous.bounded_above_of_compact_support hc
      obtain ⟨C₂, hC₂⟩ := (hφ'.continuous_fderiv (by simp)).bounded_above_of_compact_support
        (hc.fderiv (𝕜 := ℝ))
      have hφC : ∀ x, |φ' x| ≤ max C₁ C₂ := fun x =>
        ((Real.norm_eq_abs _).symm.le.trans (hC₁ x)).trans (le_max_left _ _)
      have hDC : ∀ x, ‖fderiv ℝ φ' x‖ ≤ max C₁ C₂ := fun x => (hC₂ x).trans (le_max_right _ _)
      have h := DF3_tendsto hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield μ μd μp μm hd hT σ m
        hσm hφ' hφC hDC (DF3_hint hn Ω hΩ p hp a μd μp μm hT hφ' hc hs hφC hDC)
      have e2 : ∫ x, φ' (x : Fin n → ℝ) ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)) =
          ∫ x, g x ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)) := by
        simp only [hgφ]
      rw [e2] at h
      refine h.congr fun t => ?_
      rw [← integral_subtype_comap hΩm]
      simp only [hgφ]
      rfl
    | zero => simp
    | add g₁ g₂ _ _ h₁ h₂ =>
      have e : ∫ x, (g₁ + g₂) x ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)) =
          (∫ x, g₁ x ∂(m : Measure ↥(Problem.dirichlet.carrier Ω))) +
            ∫ x, g₂ x ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)) := by
        rw [← integral_add (hgm g₁) (hgm g₂)]
        rfl
      rw [e]
      refine (h₁.add h₂).congr fun t => ?_
      rw [← integral_add (hgi g₁ t) (hgi g₂ t)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [FunLike.coe_add, Pi.add_apply]
      ring
    | smul c g _ h =>
      have e : ∫ x, (c • g) x ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)) =
          c * ∫ x, g x ∂(m : Measure ↥(Problem.dirichlet.carrier Ω)) := by
        rw [← integral_const_mul]
        rfl
      rw [e]
      refine (h.const_mul c).congr fun t => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
  refine DF3_narrow (Measure.comap Subtype.val volume)
    (fun t x => {y | t ≤ σ * u y ∧ σ * u y < 2 * t}.indicator
      (fun y => dot (a y (G y)) (G y) / t) (x : Fin n → ℝ))
    (fun t => (ae_restrict_iff_subtype hΩm).1 (hB0.mono fun x hx => hx t)) hDi m ?_ ?_
  · -- uniform approximation of compactly supported tests by the span of the smooth tests
    intro φ δ hδ
    let φ₀ : ZeroAtInftyContinuousMap ↥(Problem.dirichlet.carrier Ω) ℝ :=
      ⟨φ.toContinuousMap, ZeroAtInftyContinuousMapClass.zero_at_infty φ⟩
    obtain ⟨ψ, hψS, hψd⟩ := (dense_smooth_testSpace Problem.dirichlet Ω hΩ).exists_dist_lt φ₀ hδ
    refine ⟨ψ.toBCF, fun x => ?_, hS ψ hψS⟩
    have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := φ₀.toBCF) (g := ψ.toBCF) x
    rw [ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, Real.dist_eq] at h1
    exact h1.trans hψd.le
  · -- the masses
    have h := DF3_tendsto hn Ω hΩ p hp hpn a ν Λ k₀ ha hν hΛ hk₀ hfield μ μd μp μm hd hT σ m
      hσm (φ := fun _ => (1 : ℝ)) contDiff_const (C := 1) (fun _ => by simp) (fun _ => by simp)
      hint1
    simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h
    refine h.congr fun t => ?_
    exact (integral_subtype_comap hΩm _).symm

end PLaplace.DMOP

end
