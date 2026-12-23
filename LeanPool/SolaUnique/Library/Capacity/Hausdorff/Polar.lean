/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.MeanPoincare
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Algebra.Order.Field.GeomSum
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Polar sets are `(n-1)`-Hausdorff null

For `1 < p < n`, `hausdorff_zero_of_polar` shows that every polar set `E ⊆ ℝⁿ`
(`capacity p E = 0`) has `μH[n-1] (WithLp.toLp 2 '' E) = 0` in `EuclideanSpace ℝ (Fin n)`
(Evans–Gariepy §4.7.2, Theorem 4).

The proof follows the textbook route with one simplification: instead of summing a sequence of
test functions into one `g` whose ball means diverge on `E`, it uses, for each scale `δ`, a single
admissible test function `w` of small norm. Fix `R = δ / 5` and an energy threshold `M` with
`C' M^{1/p} R^{1 - 1/p} < 1/2`; then take `w ≥ 1` a.e. on an open `G ⊇ E` with `‖w‖` so small
that `|avg_{B(x, R)} w| ≤ 1/2` for every `x`.

* `PH2_restrict`, `PH2_poincare`: the restriction of a whole-space element to a ball, and the ball
  Poincaré inequality with the mean (`poincare_ball_mean`) for whole-space elements;
* `PH2_mean_sub_le`, `PH2_lintegral_le_eLpNorm`, `PH2_avg_half_sub`: if
  `∫_{B(x, r)} |Dw|^p ≤ M r^{n-1}`, the means on `B(x, r / 2)` and `B(x, r)` differ by at most
  `2ⁿ C ω^{-1/p} M^{1/p} r^{1 - 1/p}`, `ω` the volume of the unit ball (`PH2_volume_euclidBall`);
* `PH2_exists_bad`: at `x ∈ E` the dyadic means climb from `≤ 1/2` (radius `R`) to `≥ 1` (a ball
  inside `G`), and the steps are summable, so some `B(x, ρ)`, `ρ ≤ R`, has
  `∫_{B(x, ρ)} |Dw|^p > M ρ^{n-1}`;
* `PH2_hausdorff_zero`: Vitali's `5r` covering of these balls gives a countable cover of the image
  of `E` by balls `B(b, 5 ρ_b)`, `5 ρ_b ≤ δ`, with `∑ (5 ρ_b)^{n-1} ≤ 5^{n-1} ‖w‖^p / M`, small;
  `PH2_hausdorff_eq_zero` turns such covers into `μH[n-1] = 0`.

`p > 1` enters only through the summability of the dyadic steps.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PLaplace.Capacity

section PH2Helpers

open Set Filter Topology Function

variable {n : ℕ}

/-! ### Euclidean balls -/

theorem PH2_euclidBall_eq (x : Fin n → ℝ) (r : ℝ) :
    (euclidBall x r : Set (Fin n → ℝ)) =
      WithLp.toLp 2 ⁻¹' Metric.ball (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) r := by
  ext y
  rw [mem_preimage, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub, ←
      PLaplace.len_eq_euclideanNorm]
  rfl

theorem PH2_euclidBall_mono (x : Fin n → ℝ) {r s : ℝ} (h : r ≤ s) :
    (euclidBall x r : Set (Fin n → ℝ)) ⊆ euclidBall x s := by
  rw [PH2_euclidBall_eq, PH2_euclidBall_eq]
  exact preimage_mono (Metric.ball_subset_ball h)

theorem PH2_euclidBall_subset (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    (euclidBall x r : Set (Fin n → ℝ)) ⊆ Metric.ball x r := by
  intro y hy
  rw [PH2_euclidBall_eq, mem_preimage, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub] at hy
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq]
  have := PiLp.norm_apply_le (WithLp.toLp 2 (y - x) : EuclideanSpace ℝ (Fin n)) i
  rw [Real.norm_eq_abs] at this
  exact this.trans_lt hy

/-- The volume of the Euclidean unit ball. -/
noncomputable def PH2_omega (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

theorem PH2_omega_pos : 0 < PH2_omega n :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume
    ⟨0, Metric.mem_ball_self one_pos⟩).ne' measure_ball_lt_top.ne

theorem PH2_volume_euclidBall (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (euclidBall x r : Set (Fin n → ℝ)) = ENNReal.ofReal (r ^ n * PH2_omega n) := by
  rw [PH2_euclidBall_eq, (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    measurableSet_ball.nullMeasurableSet, Measure.addHaar_ball_of_pos _ _ hr,
    finrank_euclideanSpace_fin, ENNReal.ofReal_mul (pow_nonneg hr.le n), PH2_omega,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-! ### Restriction of a whole-space Sobolev element to an open set -/

theorem PH2_restrict {p : ℝ} [Fact (1 ≤ p)]
    (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
    (U : TopologicalSpace.Opens (Fin n → ℝ)) :
    ∃ v : SobolevSpace U p,
      (⇑v.value : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] ⇑w.value ∧
      (⇑v.grad : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] ⇑w.grad := by
  have hle : volume.restrict (U : Set (Fin n → ℝ)) ≤
      volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (by simp) le_rfl
  have h1 : MemLp (⇑w.value) (ENNReal.ofReal p) (volume.restrict (U : Set (Fin n → ℝ))) :=
    (Lp.memLp w.value).mono_measure hle
  have h2 : MemLp (⇑w.grad) (ENNReal.ofReal p) (volume.restrict (U : Set (Fin n → ℝ))) :=
    (Lp.memLp w.grad).mono_measure hle
  have e1 := h1.coeFn_toLp
  have e2 := h2.coeFn_toLp
  have hT : ∀ f : (Fin n → ℝ) → ℝ,
      ∫ y in ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)), f y = ∫ y, f y :=
    fun f => setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => absurd (by simp) hy
  have hU : ∀ f : (Fin n → ℝ) → ℝ, (∀ y, y ∉ (U : Set (Fin n → ℝ)) → f y = 0) →
      ∫ y in (U : Set (Fin n → ℝ)), f y = ∫ y, f y :=
    fun f hf => setIntegral_eq_integral_of_forall_compl_eq_zero hf
  refine ⟨⟨WithLp.toLp _ (MemLp.toLp _ h1, MemLp.toLp _ h2), fun i φ hφ hc hs => ?_⟩, e1, e2⟩
  · obtain ⟨I1, I2, I3⟩ := w.2 i φ hφ hc (by simp)
    have hvan : ∀ y, y ∉ (U : Set (Fin n → ℝ)) → φ y = 0 ∧ fderiv ℝ φ y = 0 := fun y hy =>
      have hy' : y ∉ tsupport φ := fun h => hy (hs h)
      ⟨image_eq_zero_of_notMem_tsupport hy', fderiv_of_notMem_tsupport ℝ hy'⟩
    have ea : (fun y => (MemLp.toLp _ h1 : Lp ℝ (ENNReal.ofReal p)
          (volume.restrict (U : Set (Fin n → ℝ)))) y * fderiv ℝ φ y (Pi.single i 1))
        =ᵐ[volume.restrict (U : Set (Fin n → ℝ))]
        fun y => w.value y * fderiv ℝ φ y (Pi.single i 1) :=
      e1.mono fun y hy => by simp only [hy]
    have eb : (fun y => (MemLp.toLp _ h2 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
          (volume.restrict (U : Set (Fin n → ℝ)))) y i * φ y)
        =ᵐ[volume.restrict (U : Set (Fin n → ℝ))] fun y => w.grad y i * φ y :=
      e2.mono fun y hy => by simp only [hy]
    refine ⟨(I1.mono_measure hle).congr ea.symm, (I2.mono_measure hle).congr eb.symm, ?_⟩
    rw [integral_congr_ae ea, integral_congr_ae eb,
      hU _ fun y hy => by simp [(hvan y hy).2], hU _ fun y hy => by simp [(hvan y hy).1],
      ← hT, ← hT]
    exact I3

/-- The Poincaré inequality with the mean, on balls, for a whole-space Sobolev element. -/
theorem PH2_poincare (hn : 1 ≤ n) (p : ℝ) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p)
      (x₀ : Fin n → ℝ) (R : ℝ), 0 < R →
        eLpNorm (fun x => w.value x -
            (volume.real (euclidBall x₀ R : Set (Fin n → ℝ)))⁻¹ *
              ∫ y in (euclidBall x₀ R : Set (Fin n → ℝ)), w.value y)
            (ENNReal.ofReal p) (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal (C * R) * eLpNorm (⇑w.grad) (ENNReal.ofReal p)
            (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) := by
  obtain ⟨C, hC, H⟩ := poincare_ball_mean hn p
  refine ⟨C, hC, fun w x₀ R hR => ?_⟩
  obtain ⟨v, hv1, hv2⟩ := PH2_restrict w (euclidBall x₀ R)
  have h := H x₀ R hR v
  rw [integral_congr_ae hv1, eLpNorm_congr_ae hv2] at h
  refine le_of_eq_of_le (eLpNorm_congr_ae ?_) h
  filter_upwards [hv1] with x hx
  rw [hx]

/-! ### Means on balls -/

/-- The mean of `u` on the ball `B(x, r)`. -/
noncomputable def PH2_avg (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (r : ℝ) : ℝ :=
  (volume.real (euclidBall x r : Set (Fin n → ℝ)))⁻¹ *
    ∫ y in (euclidBall x r : Set (Fin n → ℝ)), u y

theorem PH2_mean_sub_le {S T : Set (Fin n → ℝ)} (hST : S ⊆ T) (hS0 : volume S ≠ 0)
    (hS : volume S ≠ ⊤) {u : (Fin n → ℝ) → ℝ} (hu : IntegrableOn u S) (c : ℝ) :
    ‖(volume.real S)⁻¹ * (∫ y in S, u y) - c‖ₑ ≤ (volume S)⁻¹ * ∫⁻ y in T, ‖u y - c‖ₑ := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS
  have hSr : volume.real S ≠ 0 := by
    rw [measureReal_def]; exact ENNReal.toReal_ne_zero.2 ⟨hS0, hS⟩
  have e : (volume.real S)⁻¹ * (∫ y in S, u y) - c =
      (volume.real S)⁻¹ * ∫ y in S, (u y - c) := by
    rw [integral_sub hu (integrable_const c), setIntegral_const, smul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hSr, one_mul]
  rw [e, eNorm_mul]
  have hinv : ‖(volume.real S)⁻¹‖ₑ = (volume S)⁻¹ := by
    rw [measureReal_def, ← ENNReal.toReal_inv, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hS0)]
  rw [hinv]
  gcongr
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set hST)

theorem PH2_lintegral_le_eLpNorm {p : ℝ} (hp : 1 ≤ p) {T : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict T)) :
    ∫⁻ y in T, ‖f y‖ₑ ≤
      eLpNorm f (ENNReal.ofReal p) (volume.restrict T) * volume T ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.one_le_ofReal.2 hp) hf
  rwa [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le,
    one_div_one, eLpNorm_one_eq_lintegral_eNorm] at h

theorem PH2_eLpNorm_le_of_lintegral {p : ℝ} (hp : 0 < p) {T : Set (Fin n → ℝ)}
    {G : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} (hG : AEStronglyMeasurable G (volume.restrict T))
    {A : ℝ≥0∞} (h : ∫⁻ y in T, ‖G y‖ₑ ^ p ≤ A) :
    eLpNorm G (ENNReal.ofReal p) (volume.restrict T) ≤ A ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hG,
    ENNReal.toReal_ofReal hp.le]
  exact ENNReal.rpow_le_rpow h (one_div_nonneg.2 hp.le)

theorem PH2_real_identity {r ω M p : ℝ} (hr : 0 < r) (hω : 0 < ω) (hM : 0 < M) (C : ℝ) :
    ((r / 2) ^ n * ω)⁻¹ *
        (C * r * (M * r ^ ((n : ℝ) - 1)) ^ (1 / p) * (r ^ n * ω) ^ (1 - 1 / p)) =
      2 ^ n * C * ω ^ (-(1 / p)) * M ^ (1 / p) * r ^ (1 - 1 / p) := by
  have h1 : (M * r ^ ((n : ℝ) - 1)) ^ (1 / p) =
      M ^ (1 / p) * r ^ (((n : ℝ) - 1) * (1 / p)) := by
    rw [Real.mul_rpow hM.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  have h2 : (r ^ n * ω) ^ (1 - 1 / p) = r ^ ((n : ℝ) * (1 - 1 / p)) * ω ^ (1 - 1 / p) := by
    rw [Real.mul_rpow (pow_nonneg hr.le n) hω.le, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  have h3 : ω ^ (-(1 / p)) = ω ^ (1 - 1 / p) * ω⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hω]; congr 1; ring
  have h4 : r ^ (1 - 1 / p) =
      r * r ^ (((n : ℝ) - 1) * (1 / p)) * r ^ ((n : ℝ) * (1 - 1 / p)) * (r ^ n)⁻¹ := by
    conv_lhs => rw [show (1 : ℝ) - 1 / p =
      1 + ((n : ℝ) - 1) * (1 / p) + (n : ℝ) * (1 - 1 / p) + -(n : ℝ) by ring]
    rw [Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one,
      Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [h1, h2, h3, h4, div_pow]
  field_simp

/-- One dyadic step of the means, controlled by the Poincaré inequality and an energy bound. -/
theorem PH2_avg_half_sub {p : ℝ} (hp : 1 ≤ p) {u : (Fin n → ℝ) → ℝ}
    {Du : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} {C : ℝ} (hC : 0 < C) {x : Fin n → ℝ}
    {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hu : IntegrableOn u (euclidBall x r : Set (Fin n → ℝ)))
    (hDu : AEStronglyMeasurable Du (volume.restrict (euclidBall x r : Set (Fin n → ℝ))))
    (hP : eLpNorm (fun y => u y - PH2_avg u x r) (ENNReal.ofReal p)
        (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (C * r) * eLpNorm Du (ENNReal.ofReal p)
        (volume.restrict (euclidBall x r : Set (Fin n → ℝ))))
    (hbad : ∫⁻ y in (euclidBall x r : Set (Fin n → ℝ)), ‖Du y‖ₑ ^ p ≤
      ENNReal.ofReal (M * r ^ ((n : ℝ) - 1))) :
    |PH2_avg u x (r / 2) - PH2_avg u x r| ≤
      2 ^ n * C * PH2_omega n ^ (-(1 / p)) * M ^ (1 / p) * r ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hω : 0 < PH2_omega n := PH2_omega_pos
  have hr2 : 0 < r / 2 := by linarith
  have hB'B : (euclidBall x (r / 2) : Set (Fin n → ℝ)) ⊆ euclidBall x r :=
    PH2_euclidBall_mono x (by linarith)
  have hvB := PH2_volume_euclidBall x hr
  have hvB' := PH2_volume_euclidBall x hr2
  have hpos : 0 < r ^ n * PH2_omega n := by positivity
  have hpos' : 0 < (r / 2) ^ n * PH2_omega n := by positivity
  have hB'0 : volume (euclidBall x (r / 2) : Set (Fin n → ℝ)) ≠ 0 := by
    rw [hvB']; exact (ENNReal.ofReal_pos.2 hpos').ne'
  have hB't : volume (euclidBall x (r / 2) : Set (Fin n → ℝ)) ≠ ⊤ := by
    rw [hvB']; exact ENNReal.ofReal_ne_top
  have h1 := PH2_mean_sub_le hB'B hB'0 hB't (hu.mono_set hB'B) (PH2_avg u x r)
  rw [← PH2_avg.eq_1 u x (r / 2)] at h1
  have h2 := PH2_lintegral_le_eLpNorm hp (T := (euclidBall x r : Set (Fin n → ℝ)))
    (f := fun y => u y - PH2_avg u x r) (hu.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have h3 := PH2_eLpNorm_le_of_lintegral hp0 hDu hbad
  have key : ‖PH2_avg u x (r / 2) - PH2_avg u x r‖ₑ ≤
      (ENNReal.ofReal ((r / 2) ^ n * PH2_omega n))⁻¹ *
        (ENNReal.ofReal (C * r) * ENNReal.ofReal (M * r ^ ((n : ℝ) - 1)) ^ (1 / p) *
          ENNReal.ofReal (r ^ n * PH2_omega n) ^ (1 - 1 / p)) := by
    rw [← hvB', ← hvB]
    refine h1.trans ?_
    gcongr
    refine h2.trans ?_
    gcongr
    exact hP.trans (by gcongr)
  have hq : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp0]; exact hp
  have hMr : 0 ≤ M * r ^ ((n : ℝ) - 1) := mul_nonneg hM.le (Real.rpow_nonneg hr.le _)
  have ha : 0 ≤ ((r / 2) ^ n * PH2_omega n)⁻¹ := inv_nonneg.2 hpos'.le
  have hb : 0 ≤ C * r := mul_nonneg hC.le hr.le
  have hc : 0 ≤ (M * r ^ ((n : ℝ) - 1)) ^ (1 / p) := Real.rpow_nonneg hMr _
  have hE : ENNReal.ofReal (((r / 2) ^ n * PH2_omega n)⁻¹ *
        (C * r * (M * r ^ ((n : ℝ) - 1)) ^ (1 / p) * (r ^ n * PH2_omega n) ^ (1 - 1 / p))) =
      (ENNReal.ofReal ((r / 2) ^ n * PH2_omega n))⁻¹ *
        (ENNReal.ofReal (C * r) * ENNReal.ofReal (M * r ^ ((n : ℝ) - 1)) ^ (1 / p) *
          ENNReal.ofReal (r ^ n * PH2_omega n) ^ (1 - 1 / p)) := by
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (mul_nonneg hb hc), ENNReal.ofReal_mul hb,
      ENNReal.ofReal_inv_of_pos hpos',
      ← ENNReal.ofReal_rpow_of_nonneg hMr (one_div_nonneg.2 hp0.le),
      ← ENNReal.ofReal_rpow_of_nonneg hpos.le hq]
  rw [← hE, PH2_real_identity hr hω hM C, Real.eNorm_eq_ofReal_abs] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

theorem PH2_one_le_avg {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hu : IntegrableOn u (euclidBall x r : Set (Fin n → ℝ)))
    (h1 : ∀ᵐ y ∂(volume.restrict (euclidBall x r : Set (Fin n → ℝ))), 1 ≤ u y) :
    1 ≤ PH2_avg u x r := by
  have hv := PH2_volume_euclidBall x hr
  have hω : 0 < PH2_omega n := PH2_omega_pos
  have hpos : 0 < volume.real (euclidBall x r : Set (Fin n → ℝ)) := by
    rw [measureReal_def, hv, ENNReal.toReal_ofReal (by positivity)]; positivity
  have : IsFiniteMeasure (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 (by rw [hv]; exact ENNReal.ofReal_ne_top)
  have hI : volume.real (euclidBall x r : Set (Fin n → ℝ)) ≤
      ∫ y in (euclidBall x r : Set (Fin n → ℝ)), u y := by
    have := integral_mono_ae (integrable_const (1 : ℝ)) hu h1
    rwa [setIntegral_const, smul_eq_mul, mul_one] at this
  unfold PH2_avg
  rw [le_inv_mul_iff₀ hpos, mul_one]
  exact hI

theorem PH2_abs_avg_le {p : ℝ} (hp : 1 ≤ p) {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {R : ℝ}
    (hR : 0 < R) (hu : IntegrableOn u (euclidBall x R : Set (Fin n → ℝ))) {s : ℝ} (hs : 0 ≤ s)
    (hus : eLpNorm u (ENNReal.ofReal p) (volume.restrict (euclidBall x R : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal s) :
    |PH2_avg u x R| ≤ (R ^ n * PH2_omega n)⁻¹ * s * (R ^ n * PH2_omega n) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  have hv := PH2_volume_euclidBall x hR
  have hω : 0 < PH2_omega n := PH2_omega_pos
  have hpos : 0 < R ^ n * PH2_omega n := by positivity
  have h0 : volume (euclidBall x R : Set (Fin n → ℝ)) ≠ 0 := by
    rw [hv]; exact (ENNReal.ofReal_pos.2 hpos).ne'
  have ht : volume (euclidBall x R : Set (Fin n → ℝ)) ≠ ⊤ := by
    rw [hv]; exact ENNReal.ofReal_ne_top
  have h1 := PH2_mean_sub_le subset_rfl h0 ht hu 0
  rw [← PH2_avg.eq_1 u x R] at h1
  have h2 := PH2_lintegral_le_eLpNorm hp (T := (euclidBall x R : Set (Fin n → ℝ))) (f := u)
    hu.aestronglyMeasurable
  simp only [sub_zero] at h1
  have key : ‖PH2_avg u x R‖ₑ ≤ (ENNReal.ofReal (R ^ n * PH2_omega n))⁻¹ *
      (ENNReal.ofReal s * ENNReal.ofReal (R ^ n * PH2_omega n) ^ (1 - 1 / p)) := by
    rw [← hv]
    refine h1.trans ?_
    gcongr
    exact h2.trans (by gcongr)
  have hq : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp0]; exact hp
  rw [ENNReal.ofReal_rpow_of_nonneg hpos.le hq, ← ENNReal.ofReal_mul hs,
    ← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le),
    Real.eNorm_eq_ofReal_abs] at key
  rw [mul_assoc]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

/-! ### A ball with large energy at every point where the means climb to `1` -/

/-- If the mean of `u` on `B(x, R)` is at most `1/2` and `u ≥ 1` near `x`, the dyadic means climb
by at least `1/2`, so some ball `B(x, ρ)`, `ρ ≤ R`, carries energy more than `M ρ^{n-1}`. -/
theorem PH2_exists_bad {p : ℝ} (hp : 1 < p) {u : (Fin n → ℝ) → ℝ}
    {Du : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)} {C : ℝ} (hC : 0 < C) {x : Fin n → ℝ}
    (hu : ∀ r, 0 < r → IntegrableOn u (euclidBall x r : Set (Fin n → ℝ)))
    (hDu : AEStronglyMeasurable Du volume)
    (hP : ∀ r, 0 < r → eLpNorm (fun y => u y - PH2_avg u x r) (ENNReal.ofReal p)
        (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (C * r) * eLpNorm Du (ENNReal.ofReal p)
        (volume.restrict (euclidBall x r : Set (Fin n → ℝ))))
    {G : Set (Fin n → ℝ)} (hG : IsOpen G) (hxG : x ∈ G)
    (hG1 : ∀ᵐ y ∂(volume.restrict G), 1 ≤ u y)
    {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hsmall : 2 ^ n * C * PH2_omega n ^ (-(1 / p)) * M ^ (1 / p) * R ^ (1 - 1 / p) <
      (1 - (2 : ℝ) ^ (-(1 - 1 / p))) / 2)
    (hmean : PH2_avg u x R ≤ 1 / 2) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ R ∧ ENNReal.ofReal (M * ρ ^ ((n : ℝ) - 1)) <
      ∫⁻ y in (euclidBall x ρ : Set (Fin n → ℝ)), ‖Du y‖ₑ ^ p := by
  by_contra! H
  have hp0 : 0 < p := by linarith
  have hθ : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]; exact hp
  have hq0 : 0 ≤ (2 : ℝ) ^ (-(1 - 1 / p)) := Real.rpow_nonneg (by norm_num) _
  have hq1 : (2 : ℝ) ^ (-(1 - 1 / p)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set K := 2 ^ n * C * PH2_omega n ^ (-(1 / p)) * M ^ (1 / p) with hK
  have hstep : ∀ j : ℕ, |PH2_avg u x (R / 2 ^ (j + 1)) - PH2_avg u x (R / 2 ^ j)| ≤
      K * R ^ (1 - 1 / p) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ j := by
    intro j
    have hrj : 0 < R / 2 ^ j := by positivity
    have e : R / 2 ^ (j + 1) = R / 2 ^ j / 2 := by rw [pow_succ, div_div]
    have hle : R / 2 ^ j ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
    rw [e]
    refine (PH2_avg_half_sub hp.le hC hrj hM (hu _ hrj) hDu.restrict (hP _ hrj)
      (H _ hrj hle)).trans (le_of_eq ?_)
    have e1 : ((2 : ℝ) ^ j) ^ (1 - 1 / p) = (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / p)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have e2 : ((2 : ℝ) ^ (-(1 - 1 / p))) ^ j = ((2 : ℝ) ^ ((j : ℝ) * (1 - 1 / p)))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    rw [Real.div_rpow hR.le (by positivity), e1, e2, hK]
    ring
  obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hG x hxG
  obtain ⟨k, hk⟩ : ∃ k : ℕ, R / 2 ^ k < ε := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / ε) (by norm_num : (1 : ℝ) < 2)
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ hε] at hk
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hrk : 0 < R / 2 ^ k := by positivity
  have hBG : (euclidBall x (R / 2 ^ k) : Set (Fin n → ℝ)) ⊆ G :=
    (PH2_euclidBall_subset x hrk).trans ((Metric.ball_subset_ball hk.le).trans hεG)
  have hone : 1 ≤ PH2_avg u x (R / 2 ^ k) :=
    PH2_one_le_avg hrk (hu _ hrk) (ae_restrict_of_ae_restrict_of_subset hBG hG1)
  have htel := Finset.sum_range_sub (fun j => PH2_avg u x (R / 2 ^ j)) k
  simp only [pow_zero, div_one] at htel
  have hgeom : ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (-(1 - 1 / p))) ^ j ≤
      1 / (1 - (2 : ℝ) ^ (-(1 - 1 / p))) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := k) hq0 hq1
    rwa [pow_zero, ← Finset.range_eq_Ico] at this
  have hK0 : 0 ≤ K * R ^ (1 - 1 / p) := by
    have := PH2_omega_pos (n := n)
    positivity
  have hsum : ∑ j ∈ Finset.range k,
      (PH2_avg u x (R / 2 ^ (j + 1)) - PH2_avg u x (R / 2 ^ j)) ≤
      K * R ^ (1 - 1 / p) * (1 / (1 - (2 : ℝ) ^ (-(1 - 1 / p)))) := by
    calc _ ≤ ∑ j ∈ Finset.range k, K * R ^ (1 - 1 / p) * ((2 : ℝ) ^ (-(1 - 1 / p))) ^ j :=
          Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hstep j)
      _ = K * R ^ (1 - 1 / p) * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ (-(1 - 1 / p))) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeom hK0
  have hlt : K * R ^ (1 - 1 / p) * (1 / (1 - (2 : ℝ) ^ (-(1 - 1 / p)))) < 1 / 2 := by
    rw [mul_one_div, div_lt_iff₀ (by linarith)]
    linarith
  linarith

/-! ### Whole-space Sobolev elements -/

theorem PH2_integrableOn_value {p : ℝ} [Fact (1 ≤ p)]
    (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) (x : Fin n → ℝ) {r : ℝ}
    (hr : 0 < r) : IntegrableOn (⇑w.value) (euclidBall x r : Set (Fin n → ℝ)) := by
  have : IsFiniteMeasure (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 (by rw [PH2_volume_euclidBall x hr]; exact ENNReal.ofReal_ne_top)
  exact ((Lp.memLp w.value).mono_measure (Measure.restrict_mono (by simp) le_rfl)).integrable
    (ENNReal.one_le_ofReal.2 Fact.out)

theorem PH2_aestronglyMeasurable_grad {p : ℝ} [Fact (1 ≤ p)]
    (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) :
    AEStronglyMeasurable (⇑w.grad) volume := by
  have hvol : (volume : Measure (Fin n → ℝ)) ≤
      volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  exact (Lp.aestronglyMeasurable w.grad).mono_measure hvol

theorem PH2_eLpNorm_value_le {p : ℝ} [Fact (1 ≤ p)]
    (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) (S : Set (Fin n → ℝ)) :
    eLpNorm (⇑w.value) (ENNReal.ofReal p) (volume.restrict S) ≤ ENNReal.ofReal ‖w‖ := by
  have hle : volume.restrict S ≤
      volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (by simp) le_rfl
  refine (eLpNorm_mono_measure _ hle).trans ?_
  rw [← Lp.eNorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (WithLp.norm_fst_le _ _)

theorem PH2_lintegral_grad_le {p : ℝ} [Fact (1 ≤ p)]
    (w : SobolevSpace (⊤ : TopologicalSpace.Opens (Fin n → ℝ)) p) (S : Set (Fin n → ℝ)) :
    ∫⁻ y in S, ‖w.grad y‖ₑ ^ p ≤ ENNReal.ofReal (‖w‖ ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos Fact.out
  have hle : volume.restrict S ≤
      volume.restrict ((⊤ : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ)) :=
    Measure.restrict_mono (by simp) le_rfl
  have h1 : eLpNorm (⇑w.grad) (ENNReal.ofReal p) (volume.restrict S) ≤ ENNReal.ofReal ‖w‖ := by
    refine (eLpNorm_mono_measure _ hle).trans ?_
    rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (WithLp.norm_snd_le _ _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
    ((Lp.aestronglyMeasurable w.grad).mono_measure hle), ENNReal.toReal_ofReal hp0.le] at h1
  calc ∫⁻ y in S, ‖w.grad y‖ₑ ^ p = ((∫⁻ y in S, ‖w.grad y‖ₑ ^ p) ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (ENNReal.ofReal ‖w‖) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
    _ = ENNReal.ofReal (‖w‖ ^ p) := ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le

/-! ### Hausdorff measure from fine ball covers -/

theorem PH2_ediam_ball_le {X : Type*} [PseudoMetricSpace X] (b : X) (ρ : ℝ) :
    Metric.ediam (Metric.ball b ρ) ≤ ENNReal.ofReal (2 * ρ) :=
  Metric.ediam_le_of_forall_dist_le fun a ha c hc => by
    rw [Metric.mem_ball] at ha hc
    linarith [dist_triangle_right a c b]

/-- A set has zero `d`-dimensional Hausdorff measure if, for all `δ, η > 0`, it has a countable
cover by balls of radii at most `δ` with `∑ ρᵢ^d ≤ η`. -/
theorem PH2_hausdorff_eq_zero {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {d : ℝ} (hd : 0 ≤ d) (s : Set X)
    (H : ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∃ (u : Set X) (ρ : X → ℝ), u.Countable ∧
      s ⊆ ⋃ b ∈ u, Metric.ball b (ρ b) ∧ (∀ b ∈ u, 0 < ρ b ∧ ρ b ≤ δ) ∧
      ∑' b : u, ENNReal.ofReal (ρ b ^ d) ≤ ENNReal.ofReal η) :
    Measure.hausdorffMeasure d s = 0 := by
  choose u ρ hu hcov hρ hsum using fun m : ℕ =>
    H (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
  have : ∀ m, Countable (u m) := fun m => (hu m).to_subtype
  have hr : Tendsto (fun m : ℕ => ENNReal.ofReal (2 * (1 / ((m : ℝ) + 1)))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (X := X) d s
    (fun m : ℕ => ENNReal.ofReal (2 * (1 / ((m : ℝ) + 1)))) hr
    (fun m (i : u m) => Metric.ball (i : X) (ρ m i))
    (Eventually.of_forall fun m i => (PH2_ediam_ball_le _ _).trans
      (ENNReal.ofReal_le_ofReal (by linarith [(hρ m i i.2).2])))
    (Eventually.of_forall fun m y hy => by
      obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 (hcov m hy)
      exact mem_iUnion.2 ⟨⟨b, hb⟩, hyb⟩)
  have hbound : ∀ m : ℕ, ∑' i : u m, Metric.ediam (Metric.ball (i : X) (ρ m i)) ^ d ≤
      ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    intro m
    calc ∑' i : u m, Metric.ediam (Metric.ball (i : X) (ρ m i)) ^ d
        ≤ ∑' i : u m, ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (ρ m i ^ d) := by
          refine tsum_le_tsum fun i => ?_
          have hρi := (hρ m i i.2).1
          calc Metric.ediam (Metric.ball (i : X) (ρ m i)) ^ d
              ≤ ENNReal.ofReal (2 * ρ m i) ^ d := ENNReal.rpow_le_rpow (PH2_ediam_ball_le _ _) hd
            _ = ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (ρ m i ^ d) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hd,
                Real.mul_rpow (by norm_num) hρi.le, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 ^ d) * ∑' i : u m, ENNReal.ofReal (ρ m i ^ d) :=
          ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact hsum m
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (1 / ((m : ℝ) + 1)))
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat)) (Or.inr (ENNReal.ofReal_ne_top (r := 2 ^ d)))
    simpa using this
  refine nonpos_iff_eq_zero.1 ?_
  calc Measure.hausdorffMeasure d s ≤ _ := hle
    _ ≤ liminf (fun m : ℕ => ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (1 / ((m : ℝ) + 1)))
        atTop := liminf_le_liminf (Eventually.of_forall hbound)
    _ = 0 := hlim.liminf_eq

/-! ### The main argument -/

/-- The statement of `hausdorff_zero_of_polar`, proved by the dyadic-means and Vitali argument. -/
theorem PH2_hausdorff_zero {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p < (n : ℝ)) {E : Set (Fin n → ℝ)} (hE : IsPolar p E) :
    (Measure.hausdorffMeasure ((n : ℝ) - 1) : Measure (EuclideanSpace ℝ (Fin n)))
      (WithLp.toLp 2 '' E) = 0 := by
  have hp0 : 0 < p := by linarith
  have hn1 : 1 ≤ n := by
    have h : (1 : ℝ) < n := hp.trans hpn
    exact_mod_cast h.le
  have hd : 0 < (n : ℝ) - 1 := by linarith
  have hω : 0 < PH2_omega n := PH2_omega_pos
  obtain ⟨C, hC, hPw⟩ := PH2_poincare hn1 p
  have hθ : 0 < 1 - 1 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hq1 : (2 : ℝ) ^ (-(1 - 1 / p)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine PH2_hausdorff_eq_zero hd.le _ fun δ hδ η hη => ?_
  have hR : 0 < δ / 5 := by positivity
  -- the energy threshold `M`
  obtain ⟨M, hM, hsmall⟩ : ∃ M : ℝ, 0 < M ∧
      2 ^ n * C * PH2_omega n ^ (-(1 / p)) * M ^ (1 / p) * (δ / 5) ^ (1 - 1 / p) <
        (1 - (2 : ℝ) ^ (-(1 - 1 / p))) / 2 := by
    obtain ⟨a, ha, ha0⟩ : ∃ a : ℝ,
        a = 2 ^ n * C * PH2_omega n ^ (-(1 / p)) * (δ / 5) ^ (1 - 1 / p) ∧ 0 < a :=
      ⟨_, rfl, by positivity⟩
    obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ, t = (1 - (2 : ℝ) ^ (-(1 - 1 / p))) / 4 ∧ 0 < t :=
      ⟨_, rfl, by linarith⟩
    refine ⟨(t / a) ^ p, Real.rpow_pos_of_pos (div_pos ht0 ha0) p, ?_⟩
    rw [← Real.rpow_mul (div_pos ht0 ha0).le, mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hC0 : C ≠ 0 := hC.ne'
    have h1 : PH2_omega n ^ (-(1 / p)) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
    have h2 : (δ / 5) ^ (1 - 1 / p) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
    have e : 2 ^ n * C * PH2_omega n ^ (-(1 / p)) * (t / a) * (δ / 5) ^ (1 - 1 / p) = t := by
      rw [ha]; field_simp
    rw [e, ht]; linarith
  -- the size `ε` of the test function
  obtain ⟨ε, hε, hεP⟩ : ∃ ε > 0, ∀ s : ℝ, 0 ≤ s → s < ε →
      ((δ / 5) ^ n * PH2_omega n)⁻¹ * s * ((δ / 5) ^ n * PH2_omega n) ^ (1 - 1 / p) < 1 / 2 ∧
      5 ^ ((n : ℝ) - 1) * (s ^ p / M) < η := by
    have hc1 : ContinuousAt (fun s : ℝ => ((δ / 5) ^ n * PH2_omega n)⁻¹ * s *
        ((δ / 5) ^ n * PH2_omega n) ^ (1 - 1 / p)) 0 := by fun_prop
    have hc2 : ContinuousAt (fun s : ℝ => 5 ^ ((n : ℝ) - 1) * (s ^ p / M)) 0 :=
      continuousAt_const.mul ((Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).div_const M)
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ((δ / 5) ^ n * PH2_omega n)⁻¹ * s *
        ((δ / 5) ^ n * PH2_omega n) ^ (1 - 1 / p) < 1 / 2 :=
      hc1.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 / 2 : ℝ)) 0)
        (by norm_num)
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), 5 ^ ((n : ℝ) - 1) * (s ^ p / M) < η :=
      hc2.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => η) 0)
        (by simp [Real.zero_rpow hp0.ne', hη])
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    exact ⟨ε, hε, fun s hs hsε => H (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hs])⟩
  -- an admissible test function of norm less than `ε`
  have hcap : capacity p E < ENNReal.ofReal (ε ^ p) := by
    rw [show capacity p E = 0 from hE]
    exact ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hε p)
  rw [capacity, iInf_lt_iff] at hcap
  obtain ⟨w, hw⟩ := hcap
  rw [iInf_lt_iff] at hw
  obtain ⟨⟨G, hGo, hEG, hG1⟩, hwε⟩ := hw
  have hwε' : ‖w‖ < ε := by
    have := (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε p)).1 hwε
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp0).1 this
  obtain ⟨hA, hB⟩ := hεP ‖w‖ (norm_nonneg _) hwε'
  -- at every point of `E`, a small ball with large energy
  have hbad : ∀ y ∈ WithLp.toLp 2 '' E, ∃ ρ, 0 < ρ ∧ ρ ≤ δ / 5 ∧
      ENNReal.ofReal (M * ρ ^ ((n : ℝ) - 1)) <
        ∫⁻ z in WithLp.toLp 2 ⁻¹' Metric.ball y ρ, ‖w.grad z‖ₑ ^ p := by
    rintro _ ⟨x, hx, rfl⟩
    have hmean : PH2_avg (⇑w.value) x (δ / 5) ≤ 1 / 2 := by
      have := PH2_abs_avg_le hp.le hR (PH2_integrableOn_value w x hR) (norm_nonneg w)
        (PH2_eLpNorm_value_le w _)
      linarith [le_abs_self (PH2_avg (⇑w.value) x (δ / 5))]
    obtain ⟨ρ, hρ0, hρR, hρ⟩ := PH2_exists_bad hp hC (fun r hr => PH2_integrableOn_value w x hr)
      (PH2_aestronglyMeasurable_grad w) (fun r hr => hPw w x r hr) hGo (hEG hx) hG1 hR hM
      hsmall hmean
    refine ⟨ρ, hρ0, hρR, ?_⟩
    rwa [← PH2_euclidBall_eq]
  choose! ρ hρ0 hρR hρbad using hbad
  -- Vitali's covering lemma
  obtain ⟨u, huE, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (WithLp.toLp 2 '' E) id ρ (δ / 5) hρR 5 (by norm_num)
  have hcount : u.Countable := hdisj.countable_of_isOpen (fun a _ => Metric.isOpen_ball)
    (fun a ha => ⟨a, Metric.mem_ball_self (hρ0 a (huE ha))⟩)
  refine ⟨u, fun b => 5 * ρ b, hcount, ?_,
    fun b hb => ⟨by linarith [hρ0 b (huE hb)], by linarith [hρR b (huE hb)]⟩, ?_⟩
  · intro y hy
    obtain ⟨b, hb, hsub⟩ := hcov y hy
    exact mem_iUnion₂.2 ⟨b, hb, hsub (Metric.mem_ball_self (hρ0 y hy))⟩
  · have : Countable u := hcount.to_subtype
    have hdisj' : Pairwise (Disjoint on fun b : u =>
        (WithLp.toLp 2 ⁻¹' Metric.ball (b : EuclideanSpace ℝ (Fin n)) (ρ b) :
          Set (Fin n → ℝ))) :=
      fun i j hij => (hdisj i.2 j.2 (fun h => hij (Subtype.ext h))).preimage _
    have hmeas : ∀ b : u, MeasurableSet
        (WithLp.toLp 2 ⁻¹' Metric.ball (b : EuclideanSpace ℝ (Fin n)) (ρ b) :
          Set (Fin n → ℝ)) :=
      fun b => (PiLp.continuous_toLp 2 _).measurable Metric.isOpen_ball.measurableSet
    have hE1 : ENNReal.ofReal M * ∑' b : u, ENNReal.ofReal (ρ b ^ ((n : ℝ) - 1)) ≤
        ENNReal.ofReal (‖w‖ ^ p) := by
      rw [← ENNReal.tsum_mul_left]
      calc ∑' b : u, ENNReal.ofReal M * ENNReal.ofReal (ρ b ^ ((n : ℝ) - 1))
          ≤ ∑' b : u, ∫⁻ z in WithLp.toLp 2 ⁻¹' Metric.ball (b : EuclideanSpace ℝ (Fin n)) (ρ b),
              ‖w.grad z‖ₑ ^ p := by
            refine tsum_le_tsum fun b => ?_
            rw [← ENNReal.ofReal_mul hM.le]
            exact (hρbad b (huE b.2)).le
        _ = ∫⁻ z in ⋃ b : u, WithLp.toLp 2 ⁻¹' Metric.ball (b : EuclideanSpace ℝ (Fin n)) (ρ b),
              ‖w.grad z‖ₑ ^ p := (lintegral_iUnion hmeas hdisj' _).symm
        _ ≤ _ := PH2_lintegral_grad_le w _
    calc ∑' b : u, ENNReal.ofReal ((5 * ρ b) ^ ((n : ℝ) - 1))
        = ENNReal.ofReal (5 ^ ((n : ℝ) - 1)) *
            ∑' b : u, ENNReal.ofReal (ρ b ^ ((n : ℝ) - 1)) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun b => ?_
          rw [Real.mul_rpow (by norm_num) (hρ0 b (huE b.2)).le,
            ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (5 ^ ((n : ℝ) - 1)) * ENNReal.ofReal (‖w‖ ^ p / M) := by
          gcongr
          rw [ENNReal.ofReal_div_of_pos hM, ENNReal.le_div_iff_mul_le
            (Or.inl (by simpa using hM)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact hE1
      _ = ENNReal.ofReal (5 ^ ((n : ℝ) - 1) * (‖w‖ ^ p / M)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hB.le

end PH2Helpers

/-- For `1 < p < n`, every polar set (zero Sobolev `p`-capacity) has zero Euclidean
`(n-1)`-dimensional Hausdorff measure. -/
theorem hausdorff_zero_of_polar {n : ℕ} {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpn : p < (n : ℝ)) {E : Set (Fin n → ℝ)} (hE : IsPolar p E) :
    (Measure.hausdorffMeasure ((n : ℝ) - 1) : Measure (EuclideanSpace ℝ (Fin n)))
      (WithLp.toLp 2 '' E) = 0 := by
  exact PH2_hausdorff_zero hp hpn hE

end PLaplace.Capacity

end
