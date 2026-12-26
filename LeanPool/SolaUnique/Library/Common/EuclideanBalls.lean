/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs

/-!
# Coordinate Euclidean balls and their measures
-/

public section

namespace PLaplace

section

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

/-- The closed Euclidean ball on the coordinate carrier is compact. -/
theorem isCompact_euclidClosedBall {n : ℕ} (x : Fin n → ℝ) (R : ℝ) :
    IsCompact {y : Fin n → ℝ | len (y - x) ≤ R} :=
  (isCompact_closedBall x R).of_isClosed_subset
    (isClosed_le (PLaplace.continuous_len.comp (continuous_id.sub continuous_const))
        continuous_const)
    fun y hy => mem_closedBall.2 ((dist_eq_norm y x).symm ▸ (PLaplace.norm_le_len _).trans hy)

/-- The coordinate Euclidean ball is the preimage of a metric ball under the Euclidean equivalence.
-/
theorem euclidBall_eq_preimage {n : ℕ} (x : Fin n → ℝ) (s : ℝ) :
    (euclidBall x s : Set (Fin n → ℝ)) =
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
        Metric.ball (WithLp.toLp 2 x) s := by
  ext y
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, ← WithLp.toLp_sub, PLaplace.norm_toLp_eq_len]
  exact Iff.rfl

/-- A suitable smaller supremum-norm ball lies in a Euclidean ball. -/
theorem ball_subset_euclidBall {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) (R : ℝ) :
    ball z (R / n) ⊆ (euclidBall z R : Set (Fin n → ℝ)) := fun y hy => by
  rw [mem_ball, dist_eq_norm] at hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  change len (y - z) < R
  calc len (y - z) ≤ n * ‖y - z‖ := PLaplace.len_le _
    _ < n * (R / n) := mul_lt_mul_of_pos_left hy hn0
    _ = R := by field_simp

/-- A Euclidean ball lies in the supremum-norm ball with the same radius. -/
theorem euclidBall_subset_ball {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    (euclidBall x r : Set (Fin n → ℝ)) ⊆ Metric.ball x r := fun y hy => by
  rw [Metric.mem_ball, dist_eq_norm]
  exact lt_of_le_of_lt (PLaplace.norm_le_len _) (show len (y - x) < r from hy)

/-- Increasing the radius enlarges a Euclidean ball. -/
theorem euclidBall_mono {n : ℕ} (x : Fin n → ℝ) {r s : ℝ} (h : r ≤ s) :
    (euclidBall x r : Set (Fin n → ℝ)) ⊆ euclidBall x s :=
  fun y hy => lt_of_lt_of_le (show len (y - x) < r from hy) h

/-- A bound on the centre displacement gives inclusion of one Euclidean ball in another. -/
theorem euclidBall_sub {n : ℕ} {y z : Fin n → ℝ} {a s ρ : ℝ}
    (hz : z ∈ (euclidBall y a : Set (Fin n → ℝ))) (has : a + s ≤ ρ) :
    (euclidBall z s : Set (Fin n → ℝ)) ⊆ euclidBall y ρ := fun x hx => by
  change len (x - y) < ρ
  have e : x - y = (x - z) + (z - y) := by abel
  have h1 : len (x - z) < s := hx
  have h2 : len (z - y) < a := hz
  rw [e]
  linarith [PLaplace.len_add_le (x - z) (z - y)]

/-- An open neighbourhood of a point contains a Euclidean ball centred at that point. -/
theorem exists_euclidBall_sub {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {z : Fin n → ℝ} (hz : z ∈ U) : ∃ t > 0, (euclidBall z t : Set (Fin n → ℝ)) ⊆ U := by
  obtain ⟨t, ht, htU⟩ := Metric.isOpen_iff.1 hU z hz
  refine ⟨t, ht, fun x hx => htU ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (PLaplace.norm_le_len _).trans_lt hx

/-- The centre lies in every Euclidean ball of positive radius. -/
theorem mem_euclidBall_self {n : ℕ} (z : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    z ∈ (euclidBall z s : Set (Fin n → ℝ)) := by
  change len (z - z) < s
  rw [sub_self, PLaplace.len_zero]
  exact hs

/-- Euclidean balls of positive radius are preconnected. -/
theorem isPreconnected_ball {n : ℕ} (y : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (euclidBall y r : Set (Fin n → ℝ)) := by
  have hy : y ∈ (euclidBall y r : Set (Fin n → ℝ)) := by
    change len (y - y) < r
    have h0 : len (y - y) = 0 := by simp [len, dot]
    rw [h0]
    exact hr
  have hs : StarConvex ℝ y (euclidBall y r : Set (Fin n → ℝ)) := by
    intro z hz a c ha hc hac
    have hz' : len (z - y) < r := hz
    change len (a • y + c • z - y) < r
    have e : a • y + c • z - y = c • (z - y) := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (y i) * hac
    rw [e, PLaplace.len_smul_of_nonneg hc]
    have hL : 0 ≤ len (z - y) := Real.sqrt_nonneg _
    have hc1 : c ≤ 1 := by linarith
    calc c * len (z - y) ≤ 1 * len (z - y) := mul_le_mul_of_nonneg_right hc1 hL
      _ = len (z - y) := one_mul _
      _ < r := hz'
  exact (hs.isPathConnected hy).isConnected.isPreconnected

/-- At least half of a Euclidean ball centred on a coordinate cube's boundary lies outside the cube.
-/
theorem half_outside {n : ℕ} {c x0 : Fin n → ℝ} {R : ℝ} (hR : 0 < R)
    (hx0 : x0 ∈ Metric.sphere c R) (r : ℝ) :
    volume.real (euclidBall x0 r : Set (Fin n → ℝ)) ≤
      2 * volume.real ((euclidBall x0 r : Set (Fin n → ℝ)) \ Metric.ball c R) := by
  set E : Set (Fin n → ℝ) := (euclidBall x0 r : Set (Fin n → ℝ)) with hE
  have hEm : MeasurableSet E := (euclidBall x0 r).isOpen.measurableSet
  have hEfin : volume E ≠ ⊤ := by
    refine ((measure_mono fun y hy => ?_).trans_lt
      (measure_closedBall_lt_top (x := x0) (r := r))).ne
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact ((PLaplace.norm_le_len _).trans (le_of_lt hy))
  -- a coordinate where `x0` is on the face
  obtain ⟨i, hi⟩ : ∃ i, R ≤ |x0 i - c i| := by
    by_contra hcon
    push Not at hcon
    have h1 : ‖x0 - c‖ < R := (pi_norm_lt_iff hR).2 fun i => by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact hcon i
    rw [mem_sphere_iff_norm] at hx0
    linarith
  set σ : (Fin n → ℝ) → (Fin n → ℝ) := fun y => (2 : ℝ) • x0 + (-1 : ℝ) • y with hσ
  have hpre : σ ⁻¹' (E ∩ Metric.ball c R) ⊆ E \ Metric.ball c R := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hσy : σ y - x0 = -(y - x0) := by
      rw [hσ]
      funext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      ring
    refine ⟨?_, fun hyB => ?_⟩
    · change len (y - x0) < r
      have : len (σ y - x0) < r := hy1
      rwa [hσy, PLaplace.len_neg] at this
    · have h1 : |σ y i - c i| < R := by
        have := (pi_norm_lt_iff hR).1 (mem_ball_iff_norm.1 hy2) i
        rwa [Pi.sub_apply, Real.norm_eq_abs] at this
      have h2 : |y i - c i| < R := by
        have := (pi_norm_lt_iff hR).1 (mem_ball_iff_norm.1 hyB) i
        rwa [Pi.sub_apply, Real.norm_eq_abs] at this
      have e : σ y i - c i = 2 * (x0 i - c i) - (y i - c i) := by
        rw [hσ]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e] at h1
      rcases le_total 0 (x0 i - c i) with hs | hs
      · rw [abs_of_nonneg hs] at hi
        have := abs_lt.1 h1
        have := abs_lt.1 h2
        linarith
      · rw [abs_of_nonpos hs] at hi
        have := abs_lt.1 h1
        have := abs_lt.1 h2
        linarith
  have hσm : volume (σ ⁻¹' (E ∩ Metric.ball c R)) = volume (E ∩ Metric.ball c R) := by
    have e : σ ⁻¹' (E ∩ Metric.ball c R) =
        (fun y => (-1 : ℝ) • y) ⁻¹' ((fun h => (2 : ℝ) • x0 + h) ⁻¹' (E ∩ Metric.ball c R)) := rfl
    rw [e, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0),
      measure_preimage_add]
    simp
  have h1 : volume (E ∩ Metric.ball c R) ≤ volume (E \ Metric.ball c R) :=
    hσm ▸ measure_mono hpre
  have h2 : volume E ≤ volume (E ∩ Metric.ball c R) + volume (E \ Metric.ball c R) :=
    measure_le_inter_add_sdiff _ _ _
  have h3 : volume E ≤ 2 * volume (E \ Metric.ball c R) := by
    calc volume E ≤ volume (E \ Metric.ball c R) + volume (E \ Metric.ball c R) :=
          h2.trans (add_le_add h1 le_rfl)
      _ = 2 * volume (E \ Metric.ball c R) := by rw [two_mul]
  have hfin2 : volume (E \ Metric.ball c R) ≠ ⊤ :=
    measure_ne_top_of_subset Set.sdiff_subset hEfin
  rw [measureReal_def, measureReal_def]
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin2) h3
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this

/-- An interior closed Euclidean ball has compact preimage in the open subtype. -/
theorem isCompact_preimage {n : ℕ} (D : TopologicalSpace.Opens (Fin n → ℝ))
    (x : Fin n → ℝ) (t : ℝ) (hB : {y | len (y - x) ≤ t} ⊆ (D : Set (Fin n → ℝ))) :
    IsCompact ((Subtype.val : D → Fin n → ℝ) ⁻¹' {y | len (y - x) ≤ t}) := by
  rw [Subtype.isCompact_iff,
    Set.image_preimage_eq_of_subset fun y hy => ⟨⟨y, hB hy⟩, rfl⟩]
  exact isCompact_euclidClosedBall x t

/-- The Lebesgue volume of a Euclidean ball is given by the unit ball volume and radius scaling. -/
theorem volume_euclidBall {n : ℕ} (x : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    volume (euclidBall x s : Set (Fin n → ℝ)) =
      ENNReal.ofReal (s ^ n) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [euclidBall_eq_preimage, (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    Measure.addHaar_ball_of_pos _ _ hs, finrank_euclideanSpace_fin]

/-- The volume of a Euclidean ball is bounded below by the volume of the inscribed coordinate ball.
-/
theorem volume_euclidBall_ge {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal ((2 * (R / n)) ^ n) ≤ volume (euclidBall z R : Set (Fin n → ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.volume_pi_ball z (div_pos hR hn0)
  rw [Fintype.card_fin] at h
  rw [← h]
  exact measure_mono (ball_subset_euclidBall hn z R)

/-- The volume of a Euclidean ball is bounded above by the volume of the enclosing coordinate ball.
-/
theorem volume_euclidBall_le {n : ℕ} (z : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    volume (euclidBall z R : Set (Fin n → ℝ)) ≤ ENNReal.ofReal ((2 * R) ^ n) := by
  have h := Real.volume_pi_ball z hR
  rw [Fintype.card_fin] at h
  rw [← h]
  exact measure_mono (euclidBall_subset_ball z R)

/-- An almost-everywhere property on a positive-radius Euclidean ball holds at some point in it. -/
theorem exists_mem_euclidBall_of_ae {n : ℕ} {z : Fin n → ℝ} {s : ℝ} (hs : 0 < s) {P : (Fin n →
    ℝ) → Prop}
    (h : ∀ᵐ x ∂(volume.restrict (euclidBall z s : Set (Fin n → ℝ))), P x) : ∃ x, P x := by
  have : (ae (volume.restrict (euclidBall z s : Set (Fin n → ℝ)))).NeBot := by
    rw [ae_restrict_neBot]
    exact ((euclidBall z s).isOpen.measure_pos volume ⟨z, mem_euclidBall_self z hs⟩).ne'
  exact h.exists

/-- The real-valued volume of a Euclidean ball is the unit volume scaled by the radius to the
dimension. -/
theorem volume_real_euclidBall {n : ℕ} (x : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    volume.real (euclidBall x s : Set (Fin n → ℝ)) =
      s ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [measureReal_def, measureReal_def, volume_euclidBall x hs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- Every coordinate Euclidean ball has finite Lebesgue volume. -/
theorem volume_euclidBall_lt_top {n : ℕ} (z : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    volume (euclidBall z R : Set (Fin n → ℝ)) < ⊤ :=
  (volume_euclidBall_le z hR).trans_lt ENNReal.ofReal_lt_top

/-- The enclosing coordinate ball gives an upper bound for real Euclidean ball volume. -/
theorem real_volume_euclidBall_le {n : ℕ} (z : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    volume.real (euclidBall z R : Set (Fin n → ℝ)) ≤ (2 * R) ^ n := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_euclidBall_le z hR)

/-- The inscribed coordinate ball gives a lower bound for real Euclidean ball volume. -/
theorem real_volume_euclidBall_ge {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    (2 * (R / n)) ^ n ≤ volume.real (euclidBall z R : Set (Fin n → ℝ)) := by
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (volume_euclidBall_lt_top z hR).ne).1
    (volume_euclidBall_ge hn z hR)

end

section

section

open MeasureTheory Filter Topology Set
variable {n : ℕ}

/-- The sup distance is bounded by the Euclidean length. -/
theorem dist_le_len_sub (x y : Fin n → ℝ) : dist y x ≤ len (y - x) := by
  refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.dist_eq]
  exact abs_apply_le_len (y - x) i

/-- The Lebesgue measure of a Euclidean ball is not infinite. -/
theorem volume_euclidBall_ne_top (x : Fin n → ℝ) (r : ℝ) :
    volume (euclidBall x r : Set (Fin n → ℝ)) ≠ ⊤ :=
  ((measure_mono (euclidBall_subset_ball x r)).trans_lt measure_ball_lt_top).ne

/-- An `Lᵖ` function with `p ≥ 1` is integrable on every Euclidean ball. -/
theorem integrableOn_euclidBall {p : ℝ} (hp : 1 ≤ p) {u : (Fin n → ℝ) → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) (x : Fin n → ℝ) (r : ℝ) :
    IntegrableOn u (euclidBall x r : Set (Fin n → ℝ)) volume := by
  have : IsFiniteMeasure (volume.restrict (euclidBall x r : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 (volume_euclidBall_ne_top x r)
  exact (hu.restrict _).integrable (ENNReal.one_le_ofReal.2 hp)

end

section

open MeasureTheory Filter Topology Set
variable {n : ℕ}

/-- A Euclidean ball of positive radius has nonzero Lebesgue measure. -/
theorem volume_euclidBall_ne_zero (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (euclidBall x r : Set (Fin n → ℝ)) ≠ 0 :=
  ((euclidBall x r).isOpen.measure_pos volume ⟨x, mem_euclidBall_self x hr⟩).ne'

/-- A Euclidean ball is Lebesgue measurable. -/
theorem measurableSet_euclidBall (x : Fin n → ℝ) (r : ℝ) :
    MeasurableSet (euclidBall x r : Set (Fin n → ℝ)) :=
  (euclidBall x r).isOpen.measurableSet

end

end

/-- Membership in a coordinate Euclidean ball is strict distance from its center. -/
theorem mem_euclidBall_iff {n : ℕ} {x y : Fin n → ℝ} {r : ℝ} :
    y ∈ (euclidBall x r : Set (Fin n → ℝ)) ↔ len (y - x) < r := Iff.rfl

end PLaplace
