/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Definitions
public import LeanPool.SolaUnique.Library.Classical.Vitali.Strong
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Vitali convergence, weak endpoint

Under a uniform Euclidean `Lʳ` bound, `1 < r`, coordinate fields converging in measure on a
finite-volume set have an `Lʳ` limit, and their pairings `∫ dot (Fj j) G` against every Euclidean
`Lʳ'` test `G`, `r' = r / (r - 1)`, converge to `∫ dot F G` (`vec_weak_limit_at_exponent`).

The limit bound comes from `eLpNorm_le_of_tendstoInMeasure`: the lengths converge in `L¹` by the
strong Vitali theorem with `s = 1` (`vec_vitali_below_exponent`), hence in measure. For the
pairings, split the length of `G` at a height `M`: the part below `M` is controlled by `M` times
the `L¹` distance, the part above `M` by Hölder's inequality, the uniform bound and
`MemLp.eLpNorm_indicator_norm_ge_pos_le`.
-/

public section

section V2_helpers

open MeasureTheory Filter Topology

namespace PLaplace

/-- The Euclidean length is nonnegative. -/
theorem V2_len_nonneg {m : ℕ} (z : Fin m → ℝ) : 0 ≤ len z :=
  Real.sqrt_nonneg _

/-- Triangle inequality for the Euclidean length of a difference. -/
theorem V2_len_sub_le {m : ℕ} (z w : Fin m → ℝ) : len (z - w) ≤ len z + len w := by
  rw [← norm_toLp_eq_len (z - w), ← norm_toLp_eq_len z, ← norm_toLp_eq_len w, WithLp.toLp_sub]
  exact norm_sub_le _ _

/-- Reverse triangle inequality for the Euclidean length. -/
theorem V2_abs_len_sub_len_le {m : ℕ} (z w : Fin m → ℝ) : |len z - len w| ≤ len (z - w) := by
  rw [← norm_toLp_eq_len (z - w), ← norm_toLp_eq_len z, ← norm_toLp_eq_len w, WithLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

/-- Cauchy–Schwarz for the frozen dot product and length. -/
theorem V2_abs_dot_le {m : ℕ} (z w : Fin m → ℝ) : |dot z w| ≤ len z * len w := by
  have hz : 0 ≤ dot z z := Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
  rw [len, len, ← Real.sqrt_mul hz]
  refine Real.abs_le_sqrt ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z w
  simpa only [dot, sq] using h

/-- The dot product is additive in its first argument. -/
theorem V2_dot_sub_left {m : ℕ} (z z' w : Fin m → ℝ) :
    dot (z - z') w = dot z w - dot z' w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The dot product is jointly continuous. -/
theorem V2_continuous_dot {m : ℕ} :
    Continuous fun p : (Fin m → ℝ) × (Fin m → ℝ) => dot p.1 p.2 := by
  unfold dot
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

/-- Hölder: the pairing of fields with lengths in conjugate Lebesgue spaces is integrable. -/
theorem V2_integrable_dot {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
    {p q : ENNReal} [ENNReal.HolderTriple p q 1] {U V : α → (Fin m → ℝ)}
    (hU : AEStronglyMeasurable U μ) (hV : AEStronglyMeasurable V μ)
    (hUp : eLpNorm (fun x => len (U x)) p μ < ⊤) (hVq : eLpNorm (fun x => len (V x)) q μ < ⊤) :
    Integrable (fun x => dot (U x) (V x)) μ := by
  refine memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 ?_)
  calc eLpNorm (fun x => dot (U x) (V x)) 1 μ
      ≤ eLpNorm (fun x => len (U x) * len (V x)) 1 μ :=
        eLpNorm_mono_real (V2_continuous_dot.comp_aestronglyMeasurable (hU.prodMk hV))
          fun x => (Real.norm_eq_abs _).trans_le (V2_abs_dot_le _ _)
    _ ≤ ((1 : NNReal) : ENNReal) * eLpNorm (fun x => len (U x)) p μ *
          eLpNorm (fun x => len (V x)) q μ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun s t : ℝ => s * t) 1 continuous_mul
          (f := fun x => len (U x)) (g := fun x => len (V x))
          (ae_of_all _ fun x => by simp [norm_mul]) one_pos
    _ < ⊤ := by
        rw [ENNReal.coe_one, one_mul]
        exact ENNReal.mul_lt_top hUp hVq

end PLaplace

end V2_helpers

open MeasureTheory Filter Topology

namespace PLaplace

/-- Under the same hypotheses the limit is in `Lʳ` and the full sequence converges weakly
against every Euclidean `Lʳ'` test, `r' = r / (r - 1)`. -/
theorem vec_weak_limit_at_exponent {n m : ℕ} {D : Set (Fin n → ℝ)}
    (hD : NullMeasurableSet D volume) (hfin : volume.restrict D Set.univ < ⊤)
    (Fj : ℕ → (Fin n → ℝ) → (Fin m → ℝ)) (F : (Fin n → ℝ) → (Fin m → ℝ))
    (hmeas : ∀ j, AEStronglyMeasurable (Fj j) (volume.restrict D))
    (hc : TendstoInMeasure (volume.restrict D) Fj atTop F) (r : ℝ) (hr : 1 < r) (C : NNReal)
    (hb : ∀ j, eLpNorm (fun x => len (Fj j x)) (ENNReal.ofReal r) (volume.restrict D) ≤
      (C : ENNReal)) :
    (AEStronglyMeasurable F (volume.restrict D) ∧
      MemLp (fun x => len (F x)) (ENNReal.ofReal r) (volume.restrict D)) ∧
    ∀ G : (Fin n → ℝ) → (Fin m → ℝ),
      AEStronglyMeasurable G (volume.restrict D) →
      MemLp (fun x => len (G x)) (ENNReal.ofReal (r / (r - 1))) (volume.restrict D) →
      Tendsto (fun j => ∫ x, dot (Fj j x) (G x) ∂volume.restrict D) atTop
        (𝓝 (∫ x, dot (F x) (G x) ∂volume.restrict D)) := by
  have hr1 : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr.le
  obtain ⟨-, ⟨hFm, -⟩, hL1⟩ :=
    vec_vitali_below_exponent hD hfin Fj F hmeas hc r hr C hb 1 le_rfl hr
  simp only [ENNReal.ofReal_one] at hL1
  have hlm : ∀ {U : (Fin n → ℝ) → (Fin m → ℝ)}, AEStronglyMeasurable U (volume.restrict D) →
      AEStronglyMeasurable (fun x => len (U x)) (volume.restrict D) :=
    fun hU => continuous_len.comp_aestronglyMeasurable hU
  -- the limit inherits the uniform `Lʳ` bound
  have hFr : eLpNorm (fun x => len (F x)) (ENNReal.ofReal r) (volume.restrict D) ≤ C := by
    refine eLpNorm_le_of_tendstoInMeasure (u := atTop) (Eventually.of_forall hb) ?_
      fun j => hlm (hmeas j)
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 (fun _ => zero_le)
      fun j => ?_
    refine eLpNorm_mono_real ((hlm (hmeas j)).sub (hlm hFm)) fun x => ?_
    rw [Real.norm_eq_abs]
    exact V2_abs_len_sub_len_le _ _
  have hFLr : eLpNorm (fun x => len (F x)) (ENNReal.ofReal r) (volume.restrict D) < ⊤ :=
    hFr.trans_lt ENNReal.coe_lt_top
  refine ⟨⟨hFm, (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hr1)).2 hFLr⟩, fun G hGm hGq => ?_⟩
  have : ENNReal.HolderTriple (ENNReal.ofReal r) (ENNReal.ofReal (r / (r - 1))) 1 :=
    (Real.HolderConjugate.conjExponent hr).ennrealOfReal
  have ham : ∀ j, AEStronglyMeasurable (fun x => len (Fj j x - F x)) (volume.restrict D) :=
    fun j => hlm ((hmeas j).sub hFm)
  -- the differences are uniformly bounded in `Lʳ`
  have haC : ∀ j, eLpNorm (fun x => len (Fj j x - F x)) (ENNReal.ofReal r) (volume.restrict D) ≤
      C + C := by
    intro j
    calc eLpNorm (fun x => len (Fj j x - F x)) (ENNReal.ofReal r) (volume.restrict D)
        ≤ eLpNorm ((fun x => len (Fj j x)) + fun x => len (F x)) (ENNReal.ofReal r)
            (volume.restrict D) :=
          eLpNorm_mono_real (ham j) fun x => by
            rw [Real.norm_of_nonneg (V2_len_nonneg _)]
            exact V2_len_sub_le _ _
      _ ≤ eLpNorm (fun x => len (Fj j x)) (ENNReal.ofReal r) (volume.restrict D) +
            eLpNorm (fun x => len (F x)) (ENNReal.ofReal r) (volume.restrict D) :=
          eLpNorm_add_le hr1
      _ ≤ C + C := add_le_add (hb j) hFr
  rw [tendsto_iff_edist_tendsto_0]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_cases hεt : ε = ⊤
  · subst hεt
    exact Eventually.of_forall fun _ => le_top
  have hK0 : ((C : ENNReal) + C + 1) ≠ 0 := by simp
  have hKt : ((C : ENNReal) + C + 1) ≠ ⊤ := by simp
  have hη : 0 < ε / 2 / ((C : ENNReal) + C + 1) :=
    ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' hKt
  -- cut the length of `G` at a height `M` with a small `Lʳ'` tail
  obtain ⟨M, hM0, hM⟩ := hGq.eLpNorm_indicator_norm_ge_pos_le hη
  set g2 := {x | M ≤ ‖len (G x)‖₊}.indicator (fun x => len (G x)) with hg2
  have hg20 : ∀ x, 0 ≤ g2 x := fun x =>
    Set.indicator_nonneg (fun x _ => V2_len_nonneg (G x)) x
  have hg2m : AEStronglyMeasurable g2 (volume.restrict D) :=
    (hlm hGm).indicator₀
      (nullMeasurableSet_le aemeasurable_const (hlm hGm).nnNorm.aemeasurable.coe_nnreal_real)
  -- pointwise: below the cut by `M`, above it by the tail
  have hpt : ∀ j x, ‖dot (Fj j x) (G x) - dot (F x) (G x)‖ₑ ≤
      ‖M * len (Fj j x - F x)‖ₑ + ‖len (Fj j x - F x) * g2 x‖ₑ := by
    intro j x
    have ha0 := V2_len_nonneg (Fj j x - F x)
    have hg0 := V2_len_nonneg (G x)
    rw [← V2_dot_sub_left, Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal (mul_nonneg hM0.le ha0), Real.eNorm_eq_ofReal (mul_nonneg ha0 (hg20 x)),
      ← ENNReal.ofReal_add (mul_nonneg hM0.le ha0) (mul_nonneg ha0 (hg20 x))]
    refine ENNReal.ofReal_le_ofReal ((V2_abs_dot_le _ _).trans ?_)
    have hn : (‖len (G x)‖₊ : ℝ) = len (G x) := by
      rw [coe_nnNorm, Real.norm_of_nonneg hg0]
    by_cases hx : M ≤ (‖len (G x)‖₊ : ℝ)
    · rw [hg2, Set.indicator_of_mem (show x ∈ {x | M ≤ (‖len (G x)‖₊ : ℝ)} from hx)]
      linarith [mul_nonneg hM0.le ha0]
    · rw [hg2, Set.indicator_of_notMem (show x ∉ {x | M ≤ (‖len (G x)‖₊ : ℝ)} from hx),
        mul_zero, add_zero, mul_comm M]
      rw [hn] at hx
      exact mul_le_mul_of_nonneg_left (not_le.1 hx).le ha0
  have hbound : ∀ j, edist (∫ x, dot (Fj j x) (G x) ∂volume.restrict D)
      (∫ x, dot (F x) (G x) ∂volume.restrict D) ≤
      eLpNorm (fun x => M * len (Fj j x - F x)) 1 (volume.restrict D) +
        eLpNorm (fun x => len (Fj j x - F x) * g2 x) 1 (volume.restrict D) := by
    intro j
    have hFjr : eLpNorm (fun x => len (Fj j x)) (ENNReal.ofReal r) (volume.restrict D) < ⊤ :=
      (hb j).trans_lt ENNReal.coe_lt_top
    rw [eDist_eq_eNorm_sub, ← integral_sub (V2_integrable_dot (hmeas j) hGm hFjr hGq.eLpNorm_lt_top)
      (V2_integrable_dot hFm hGm hFLr hGq.eLpNorm_lt_top),
      eLpNorm_one_eq_lintegral_eNorm ((ham j).const_mul M),
      eLpNorm_one_eq_lintegral_eNorm (f := fun x => len (Fj j x - F x) * g2 x)
        ((ham j).mul hg2m),
      ← lintegral_add_left' ((ham j).const_mul M).eNorm]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x => hpt j x)
  -- the part below the cut tends to zero
  have hT1 : Tendsto (fun j => eLpNorm (fun x => M * len (Fj j x - F x)) 1 (volume.restrict D))
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ‖M‖ₑ) hL1 (Or.inr eNorm_ne_top)
    rw [mul_zero] at h
    refine h.congr fun j => ?_
    exact (eLpNorm_const_smul M (fun x => len (Fj j x - F x)) 1 _).symm
  -- the part above the cut is small by Hölder
  have hT2 : ∀ j, eLpNorm (fun x => len (Fj j x - F x) * g2 x) 1 (volume.restrict D) ≤ ε / 2 := by
    intro j
    calc eLpNorm (fun x => len (Fj j x - F x) * g2 x) 1 (volume.restrict D)
        ≤ ((1 : NNReal) : ENNReal) *
            eLpNorm (fun x => len (Fj j x - F x)) (ENNReal.ofReal r) (volume.restrict D) *
            eLpNorm g2 (ENNReal.ofReal (r / (r - 1))) (volume.restrict D) :=
          eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun s t : ℝ => s * t) 1 continuous_mul
            (f := fun x => len (Fj j x - F x)) (g := g2)
            (ae_of_all _ fun x => by simp [norm_mul]) one_pos
      _ ≤ ((1 : NNReal) : ENNReal) * ((C : ENNReal) + C + 1) *
            (ε / 2 / ((C : ENNReal) + C + 1)) := by
          gcongr
          exact (haC j).trans le_self_add
      _ = ε / 2 := by
          rw [ENNReal.coe_one, one_mul, ENNReal.mul_div_cancel hK0 hKt]
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hT1 (ε / 2) (ENNReal.half_pos hε.ne')] with j hj
  calc edist (∫ x, dot (Fj j x) (G x) ∂volume.restrict D)
        (∫ x, dot (F x) (G x) ∂volume.restrict D)
      ≤ eLpNorm (fun x => M * len (Fj j x - F x)) 1 (volume.restrict D) +
          eLpNorm (fun x => len (Fj j x - F x) * g2 x) 1 (volume.restrict D) := hbound j
    _ ≤ ε / 2 + ε / 2 := add_le_add hj (hT2 j)
    _ = ε := ENNReal.add_halves ε

end PLaplace

end
