/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Loads.SliceMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import LeanPool.SolaUnique.Paper.Loads.Slices.UnitMass
import LeanPool.SolaUnique.Library.Common.Sobolev.DualLoads
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Energy and singularity of slice measures (`lem:slices#energy`)
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Interval

namespace PLaplace.Paper

private theorem carrier_measurable {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) : MeasurableSet (P.carrier Ω) := by
  cases P
  · exact Ω.isOpen.measurableSet
  · exact isClosed_closure.measurableSet

private theorem subset_carrier {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) : (Ω : Set (Fin n → ℝ)) ⊆ P.carrier Ω := by
  cases P
  · exact Subset.rfl
  · exact subset_closure

private noncomputable def hausdorffSlice {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (t : ℝ) : Measure (Fin n → ℝ) :=
  (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict ((Ω : Set (Fin n → ℝ)) ∩ {x | x 0 = t})

private theorem hausdorffSlice_map {m : ℕ} (Ω : TopologicalSpace.Opens (Fin (m + 1) → ℝ))
    (t : ℝ) :
    hausdorffSlice Ω t = Measure.map (Fin.cons t)
      (volume.restrict (Fin.cons t ⁻¹' (Ω : Set (Fin (m + 1) → ℝ)))) := by
  have he := (A20_isometry_cons m t).continuous.measurable
  have hd : ((m + 1 : ℕ) : ℝ) - 1 = m := by push_cast; ring
  ext A hA
  rw [hausdorffSlice, hd, Measure.restrict_apply hA, ← inter_assoc,
    A20_hausdorff_inter_hyperplane m t, Measure.map_apply he hA,
    Measure.restrict_apply (he hA), preimage_inter]

private theorem hausdorffSlice_restrict_carrier {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (t : ℝ) :
    (hausdorffSlice Ω t).restrict (P.carrier Ω) = hausdorffSlice Ω t := by
  rw [hausdorffSlice, Measure.restrict_restrict (carrier_measurable P Ω),
    inter_eq_right.mpr (inter_subset_left.trans (subset_carrier P Ω))]

private theorem line_trace {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {f d : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (d s) s) (hd : Continuous d) :
    |f t| ≤ (b - a)⁻¹ * (∫ s in Icc a b, |f s|) + ∫ s in Icc a b, |d s| := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  have hpoint : ∀ s ∈ Icc a b, |f t| ≤ |f s| + ∫ u in Icc a b, |d u| := by
    intro s hs
    have hexact : ∫ u in s..t, d u = f t - f s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u) (hd.intervalIntegrable _ _)
    have hdelta : |f t - f s| ≤ ∫ u in Icc a b, |d u| := by
      rw [← hexact, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
      refine setIntegral_mono_set (hd.norm.continuousOn.integrableOn_compact isCompact_Icc)
        (ae_of_all _ fun u => norm_nonneg (d u)) (Eventually.of_forall fun u hu => ?_)
      exact ⟨le_trans (le_min hs.1 ht.1) hu.1.le, hu.2.trans (max_le hs.2 ht.2)⟩
    calc |f t| = |f s + (f t - f s)| := by congr 1; ring
      _ ≤ |f s| + |f t - f s| := abs_add_le _ _
      _ ≤ _ := add_le_add_right hdelta _
  let D := ∫ u in Icc a b, |d u|
  have hfi : IntegrableOn (fun s => |f s|) (Icc a b) volume :=
    hfc.abs.continuousOn.integrableOn_compact isCompact_Icc
  have haverage : (b - a) * |f t| ≤ (∫ s in Icc a b, |f s|) + (b - a) * D := by
    have h := setIntegral_mono_on (μ := (volume : Measure ℝ)) (f := fun _ => |f t|)
      (g := fun s => |f s| + D)
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      (hfi.add (continuous_const.continuousOn.integrableOn_compact isCompact_Icc))
      measurableSet_Icc hpoint
    simpa [integral_add hfi (continuous_const.continuousOn.integrableOn_compact isCompact_Icc),
      measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),
      mul_comm D] using h
  have hlength : 0 < b - a := sub_pos.mpr hab
  rw [inv_mul_eq_div, ← sub_le_iff_le_add, le_div_iff₀ hlength]
  change (|f t| - D) * (b - a) ≤ _
  rw [sub_mul]
  linarith only [haverage, mul_comm (b - a) |f t|, mul_comm (b - a) D]

private theorem cons_hasDerivAt {m : ℕ} (y : Fin m → ℝ) (s : ℝ) :
    HasDerivAt (fun u => (Fin.cons u y : Fin (m + 1) → ℝ)) (Pi.single 0 1) s := by
  have he : Function.update (Fin.cons 0 y : Fin (m + 1) → ℝ) 0 =
      fun u : ℝ => (Fin.cons u y : Fin (m + 1) → ℝ) :=
    funext fun u => @Fin.update_cons_zero m (fun _ => ℝ) 0 y u
  rw [← he]
  exact hasDerivAt_update (Fin.cons 0 y) 0 s

private theorem tube_integral {m : ℕ} {a b : ℝ} {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    {g : (Fin (m + 1) → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn (fun y => ∫ s in Icc a b, g (Fin.cons s y)) K volume ∧
    (∫ y in K, ∫ s in Icc a b, g (Fin.cons s y)) =
      ∫ x in (fun z : ℝ × (Fin m → ℝ) => Fin.cons z.1 z.2) '' (Icc a b ×ˢ K), g x := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have he (z : ℝ × (Fin m → ℝ)) : e z = Fin.cons z.1 z.2 :=
    Fin.insertNth_zero' _ _
  have hvol : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  let L := Icc a b ×ˢ K
  have hL : IsCompact L := isCompact_Icc.prod hK
  have hcont : Continuous fun z : ℝ × (Fin m → ℝ) => g (e z) := by
    simp only [he]
    exact hg.comp (continuous_pi fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using continuous_fst
      · simpa only [Fin.cons_succ, Function.comp_def] using
          (continuous_apply j).comp (continuous_snd : Continuous (Prod.snd : ℝ × (Fin m → ℝ) → _)))
  have hi : Integrable (fun z => g (e z))
      ((volume.restrict (Icc a b)).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hcont.continuousOn.integrableOn_compact hL
  have hp := hvol.restrict_preimage (e.measurableSet_image.mpr hL.measurableSet)
  rw [preimage_image_eq _ e.injective] at hp
  have hEq := hp.integral_comp' g
  rw [show ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))).restrict L =
      (volume.restrict (Icc a b)).prod (volume.restrict K) from
    (Measure.prod_restrict _ _).symm, integral_prod_symm _ hi] at hEq
  refine ⟨?_, by simpa only [he] using hEq⟩
  change Integrable _ (volume.restrict K)
  simpa only [he] using hi.integral_prod_right

/-- The box trace argument over a compact cross-section, using one common interval in the
first coordinate. -/
private theorem trace_on_slice {m : ℕ} (Ω : TopologicalSpace.Opens (Fin (m + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (m + 1) → ℝ))) (t : ℝ)
    {K : Set (Fin m → ℝ)} (hK : IsCompact K)
    (hKΩ : ∀ y ∈ K, Fin.cons t y ∈ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : (Fin (m + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ →
      (∫ y in K, |φ (Fin.cons t y)|) ≤
        C * (∫ x in (Ω : Set (Fin (m + 1) → ℝ)), |φ x|) +
          ∫ x in (Ω : Set (Fin (m + 1) → ℝ)), |fderiv ℝ φ x (Pi.single 0 1)| := by
  let L := (fun y : Fin m → ℝ => (Fin.cons t y : Fin (m + 1) → ℝ)) '' K
  have hL : IsCompact L := hK.image (A20_isometry_cons m t).continuous
  obtain ⟨r, hr, hΩr⟩ := hL.exists_cthickening_subset_open Ω.isOpen (image_subset_iff.mpr hKΩ)
  let a := t - r
  let b := t + r
  have hab : a < b := by dsimp [a, b]; linarith
  have ht : t ∈ Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have htube : (fun z : ℝ × (Fin m → ℝ) => (Fin.cons z.1 z.2 : Fin (m + 1) → ℝ)) ''
      (Icc a b ×ˢ K) ⊆ (Ω : Set (Fin (m + 1) → ℝ)) := by
    rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    refine hΩr (Metric.mem_cthickening_of_dist_le _ (Fin.cons t y) _ _ ⟨y, hy, rfl⟩ ?_)
    refine (dist_pi_le_iff hr.le).2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, Real.dist_eq, abs_le]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · simpa only [Fin.cons_succ, dist_self] using hr.le
  have hfubini {g : (Fin (m + 1) → ℝ) → ℝ} (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x) :
      IntegrableOn (fun y => ∫ s in Icc a b, g (Fin.cons s y)) K volume ∧
        (∫ y in K, ∫ s in Icc a b, g (Fin.cons s y)) ≤
          ∫ x in (Ω : Set (Fin (m + 1) → ℝ)), g x := by
    obtain ⟨hi, hI⟩ := tube_integral (a := a) (b := b) hK hg
    refine ⟨hi, hI.le.trans (setIntegral_mono_set ?_ (ae_of_all _ hg₀) (ae_of_all _ htube))⟩
    exact (hg.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
  refine ⟨(b - a)⁻¹, inv_pos.mpr (sub_pos.mpr hab), fun φ hφ => ?_⟩
  let d := fun x => fderiv ℝ φ x (Pi.single 0 1)
  have hd : Continuous d := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨hi, hI⟩ := hfubini hφ.continuous.abs (fun _ => abs_nonneg _)
  obtain ⟨hdi, hdI⟩ := hfubini hd.abs (fun _ => abs_nonneg _)
  have htrace : (∫ y in K, |φ (Fin.cons t y)|) ≤
      (b - a)⁻¹ * (∫ y in K, ∫ s in Icc a b, |φ (Fin.cons s y)|) +
        ∫ y in K, ∫ s in Icc a b, |d (Fin.cons s y)| := by
    rw [← integral_const_mul, ← integral_add (hi.const_mul _) hdi]
    refine setIntegral_mono_on
      ((hφ.continuous.comp (A20_isometry_cons m
          t).continuous).abs.continuousOn.integrableOn_compact hK)
      ((hi.const_mul _).add hdi) hK.measurableSet fun y _ => ?_
    have hline : Continuous fun s : ℝ => (Fin.cons s y : Fin (m + 1) → ℝ) :=
      continuous_iff_continuousAt.2 fun s => (cons_hasDerivAt y s).continuousAt
    refine line_trace hab ht (f := fun s => φ (Fin.cons s y))
      (d := fun s => d (Fin.cons s y)) (fun s => ?_) (hd.comp hline)
    exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (cons_hasDerivAt y s)
  exact htrace.trans (add_le_add (mul_le_mul_of_nonneg_left hI (by positivity)) hdI)

private theorem exists_sobolev_smooth {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {p : ℝ} [Fact (1 ≤ p)]
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ w : SobolevSpace Ω p, w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x i => fderiv ℝ φ x (Pi.single i 1) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have mem {E : Type} [NormedAddCommGroup E] {f : (Fin n → ℝ) → E} (hf : Continuous f) :
      MemLp f (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := by
    obtain ⟨M, hM⟩ := hΩb.isCompact_closure.bddAbove_image hf.norm.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable M ?_
    exact (ae_restrict_iff' Ω.isOpen.measurableSet).2
      (ae_of_all _ fun x hx => hM (mem_image_of_mem _ (subset_closure hx)))
  have hgrad : Continuous (fun x i => fderiv ℝ φ x (Pi.single i 1) : (Fin n → ℝ) → Fin n → ℝ) :=
    continuous_pi fun _ => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact exists_sobolev_of_memSobolev_fact ⟨mem hφ.continuous, mem hgrad,
      hasWeakGradient_of_contDiff hφ⟩

private theorem abs_integrals_le_sobolev {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : (Fin n → ℝ) → ℝ) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      (∫ x in (Ω : Set (Fin n → ℝ)), |φ x|) ≤ B * ‖w‖ ∧
      (∫ x in (Ω : Set (Fin n → ℝ)), |fderiv ℝ φ x (Pi.single 0 1)|) ≤ B * ‖w‖ := by
  obtain ⟨B, hB, hLp⟩ := exists_integral_abs_le_Lp_norm (Ω := Ω) hΩb.measure_lt_top.ne p
  refine ⟨B, hB, fun φ w hv hg => ⟨?_, ?_⟩⟩
  · have hI : (∫ x in (Ω : Set (Fin n → ℝ)), |φ x|) =
        ∫ x in (Ω : Set (Fin n → ℝ)), |w.value x| := by
      exact integral_congr_ae (by filter_upwards [hv] with x hx; rw [hx])
    rw [hI]
    exact (hLp w.value).trans (mul_le_mul_of_nonneg_left (sobolev_norm_value_le w) hB)
  · let π := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)
    have hπ : ‖π‖ ≤ 1 :=
      π.opNorm_le_bound zero_le_one fun x => by
        rw [one_mul]
        change ‖WithLp.ofLp x (0 : Fin n)‖ ≤ ‖x‖
        exact PiLp.norm_apply_le (p := 2) x _
    have hL := π.coeFn_compLp' w.grad
    have hde : (π.compLp w.grad : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => fderiv ℝ φ x (Pi.single 0 1) := by
      filter_upwards [hL, hg] with x hx hG
      exact hx.trans (congrFun hG 0)
    have hI : (∫ x in (Ω : Set (Fin n → ℝ)), |fderiv ℝ φ x (Pi.single 0 1)|) =
        ∫ x in (Ω : Set (Fin n → ℝ)), |π.compLp w.grad x| := by
      exact integral_congr_ae (by filter_upwards [hde] with x hx; rw [hx])
    rw [hI]
    refine (hLp (π.compLp w.grad)).trans (mul_le_mul_of_nonneg_left ?_ hB)
    calc ‖π.compLp w.grad‖ ≤ ‖π‖ * ‖w.grad‖ := π.norm_compLp_le _
      _ ≤ ‖w.grad‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ (norm_nonneg
          w.grad)
      _ ≤ ‖w‖ := WithLp.norm_snd_le (x := w.1)

private theorem integrable_smooth_carrier {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (γ : SignedMeasure ↥(P.carrier Ω)) {φ : (Fin n → ℝ) → ℝ} (hφ : Continuous φ) :
    γ.Integrable (fun x => φ (x : Fin n → ℝ)) := by
  have : IsFiniteMeasure γ.variation := by
    rw [← γ.totalVariation_eq_variation]
    infer_instance
  have hsub : P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
    cases P
    · exact subset_closure
    · exact Subset.rfl
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.bddAbove_image hφ.norm.continuousOn
  exact (integrable_const (1 : ℝ)).bdd_mul
    (c := C) (hφ.comp continuous_subtype_val).aestronglyMeasurable
    (ae_of_all _ fun x => hC (mem_image_of_mem _ (hsub x.property))) |>.congr
      (ae_of_all _ fun _ => mul_one _)

private theorem norm_signedIntegral_le {X : Type*} [MeasurableSpace X] (γ : SignedMeasure X)
    (f : X → ℝ) :
    |∫ᵛ x, f x ∂<•γ| ≤ ∫ x, ‖f x‖ ∂γ.variation := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun x => ?_
    rw [one_mul]
    exact (L x).opNorm_le_bound (norm_nonneg _) fun y => by
      change ‖y * x‖ ≤ ‖x‖ * ‖y‖
      rw [norm_mul, mul_comm]
  rw [← Real.norm_eq_abs]
  exact (VectorMeasure.norm_integral_le_integral_norm (B := L)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (integral_nonneg (fun _ =>
        norm_nonneg _)))

/-- The weighted slice acts continuously on smooth functions in the ambient Sobolev norm. -/
private theorem slice_energy_bound {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (t : ℝ) {φ₀ : (Fin n → ℝ) → ℝ}
    (hφ₀ : ContDiff ℝ ∞ φ₀) (hφ₀c : HasCompactSupport φ₀)
    (hφ₀Ω : tsupport φ₀ ⊆ (Ω : Set (Fin n → ℝ))) :
    ∃ C : ℝ, ∀ (φ : (Fin n → ℝ) → ℝ) (w : SobolevSpace Ω p), ContDiff ℝ ∞ φ →
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      |∫ᵛ x : P.carrier Ω, φ (x : Fin n → ℝ) ∂<•sliceMeasure P Ω t φ₀ hφ₀ hφ₀c hφ₀Ω| ≤
        C * ‖w‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let e : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun y => Fin.cons t y
  let K := e ⁻¹' tsupport φ₀
  let U := e ⁻¹' (Ω : Set (Fin (m + 1) → ℝ))
  have he := (A20_isometry_cons m t).isClosedEmbedding
  have hK : IsCompact K := he.isCompact_preimage hφ₀c
  have hKU : K ⊆ U := preimage_mono hφ₀Ω
  have hφ₀_out (y : Fin m → ℝ) (hy : y ∉ K) : φ₀ (e y) = 0 :=
    image_eq_zero_of_notMem_tsupport hy
  let μ := hausdorffSlice Ω t
  let ν := μ.comap (Subtype.val : P.carrier Ω → Fin (m + 1) → ℝ)
  let F : P.carrier Ω → ℝ := fun x => φ₀ x
  have hμ : μ = Measure.map e (volume.restrict U) := hausdorffSlice_map Ω t
  have hφ₀i : Integrable F ν := by
    have hi₀ : IntegrableOn (φ₀ ∘ e) K volume :=
      (hφ₀.continuous.comp he.continuous).continuousOn.integrableOn_compact hK
    have hi₁ : Integrable (φ₀ ∘ e) volume :=
      (integrableOn_iff_integrable_of_support_subset (fun _ hx => by
        by_contra hy
        exact hx (hφ₀_out _ hy))).1 hi₀
    have hi₂ : Integrable φ₀ μ := hμ ▸ he.measurableEmbedding.integrable_map_iff.2 hi₁.restrict
    exact (integrableOn_iff_comap_subtypeVal (carrier_measurable P Ω)).1 hi₂.integrableOn
  obtain ⟨M, hM⟩ := hφ₀.continuous.bounded_above_of_compact_support hφ₀c
  have hM₀ : 0 ≤ M := (norm_nonneg (φ₀ 0)).trans (hM 0)
  obtain ⟨A, hA, htrace⟩ := trace_on_slice Ω hΩb t hK (fun _ hy => hKU hy)
  obtain ⟨B, hB, hsob⟩ := abs_integrals_le_sobolev Ω hΩb p
  refine ⟨M * (A * B + B), fun φ w hφ hv hg => ?_⟩
  let γ := sliceMeasure P Ω t φ₀ hφ₀ hφ₀c hφ₀Ω
  have hvar : γ.variation = ν.withDensity (fun x => ‖F x‖ₑ) :=
    Measure.variation_withDensityᵥ hφ₀i
  let G : (Fin (m + 1) → ℝ) → ℝ := fun x => |φ₀ x| * |φ x|
  have hGc : Continuous G := hφ₀.continuous.abs.mul hφ.continuous.abs
  have hweight :
      (∫ x : P.carrier Ω, ‖φ (x : Fin (m + 1) → ℝ)‖ ∂γ.variation) =
        ∫ y in K, G (e y) := by
    have hF : Continuous F := hφ₀.continuous.comp continuous_subtype_val
    rw [hvar, integral_withDensity_eq_integral_toReal_smul hF.eNorm.measurable
      (ae_of_all _ fun _ => by simp)]
    simp only [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, smul_eq_mul, Real.norm_eq_abs]
    change (∫ x : P.carrier Ω, G x ∂ν) = _
    rw [show ν = μ.comap Subtype.val from rfl, integral_subtype_comap (carrier_measurable P Ω),
      hausdorffSlice_restrict_carrier P Ω, hausdorffSlice_map Ω t,
          he.measurableEmbedding.integral_map]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (Ω.isOpen.measurableSet.preimage he.continuous.measurable) hKU
      (fun y hy => by
        change |φ₀ (e y)| * |φ (e y)| = 0
        rw [hφ₀_out y hy.2, abs_zero, zero_mul])
  have hweighted : (∫ y in K, G (e y)) ≤ M * ∫ y in K, |φ (e y)| := by
    have hi : IntegrableOn (fun y => |φ (e y)|) K volume :=
      (hφ.continuous.comp he.continuous).abs.continuousOn.integrableOn_compact hK
    rw [← integral_const_mul]
    exact setIntegral_mono_on
      ((hGc.comp he.continuous).continuousOn.integrableOn_compact hK) (hi.const_mul M)
      hK.measurableSet (fun y _ => mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using hM (e y)) (abs_nonneg _))
  obtain ⟨hvalue, hgrad⟩ := hsob φ w hv hg
  calc |∫ᵛ x : P.carrier Ω, φ (x : Fin (m + 1) → ℝ) ∂<•γ| ≤
      ∫ x : P.carrier Ω, ‖φ (x : Fin (m + 1) → ℝ)‖ ∂γ.variation :=
    norm_signedIntegral_le γ _
    _ = ∫ y in K, G (e y) := hweight
    _ ≤ M * ∫ y in K, |φ (e y)| := hweighted
    _ ≤ M * (A * (∫ x in (Ω : Set (Fin (m + 1) → ℝ)), |φ x|) +
          ∫ x in (Ω : Set (Fin (m + 1) → ℝ)), |fderiv ℝ φ x (Pi.single 0 1)|) :=
      mul_le_mul_of_nonneg_left (htrace φ hφ) hM₀
    _ ≤ M * (A * (B * ‖w‖) + B * ‖w‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hvalue hA.le) hgrad) hM₀
    _ = M * (A * B + B) * ‖w‖ := by ring

private theorem slice_mutuallySingular {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (ϑ₀ : Measure ↥(P.carrier Ω))
    (t : ℝ) (ht : ϑ₀ {x | (x : Fin n → ℝ) 0 = t} = 0)
    {φ₀ : (Fin n → ℝ) → ℝ} (hφ₀ : ContDiff ℝ ∞ φ₀) (hφ₀c : HasCompactSupport φ₀)
    (hφ₀Ω : tsupport φ₀ ⊆ (Ω : Set (Fin n → ℝ))) :
    (sliceMeasure P Ω t φ₀ hφ₀ hφ₀c hφ₀Ω).totalVariation ⟂ₘ ϑ₀ := by
  let γ := sliceMeasure P Ω t φ₀ hφ₀ hφ₀c hφ₀Ω
  let ν := (hausdorffSlice Ω t).comap (Subtype.val : P.carrier Ω → Fin n → ℝ)
  let H : Set ↥(P.carrier Ω) := {x | (x : Fin n → ℝ) 0 = t}
  have hp : Measurable fun x : P.carrier Ω => (x : Fin n → ℝ) 0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hH : MeasurableSet H := hp (measurableSet_singleton t)
  have hac : γ.totalVariation ≪ ν := by
    simpa only [VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] using
      (γ.absolutelyContinuous_ennreal_iff ν.toENNRealVectorMeasure).1
        (ν.withDensityᵥ_absolutelyContinuous (fun x : P.carrier Ω => φ₀ x))
  have hz : ν Hᶜ = 0 := by
    let e := MeasurableEmbedding.subtype_coe (carrier_measurable P Ω)
    rw [show ν = (hausdorffSlice Ω t).comap Subtype.val from rfl, e.comap_apply,
      hausdorffSlice, Measure.restrict_apply (e.measurableSet_image.mpr hH.compl)]
    have hempty : Subtype.val '' Hᶜ ∩ ((Ω : Set (Fin n → ℝ)) ∩ {x | x 0 = t}) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨y, hy, rfl⟩, _, hx⟩
      exact hy hx
    rw [hempty, measure_empty]
  exact ⟨Hᶜ, hH.compl, hac hz, by simpa only [compl_compl] using ht⟩

/-- `lem:slices#energy`. The span of the weighted
slices at admissible heights consists of energy measures on each problem's carrier. On the chosen
carrier the total variation of every element of the span is singular to the datum. -/
theorem lem_slices.energy {n : ℕ} [NeZero n] (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ))) (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (_hpn : p < n)
    (ϑ₀ : Measure ↥(P.carrier Ω)) [IsFiniteMeasure ϑ₀] (T : Set ℝ) (_hTd : Dense T)
    (hT : ∀ t ∈ T, ϑ₀ {x | (x : Fin n → ℝ) 0 = t} = 0) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    let S (Q : Problem) := Submodule.span ℝ {γ : SignedMeasure ↥(Q.carrier Ω) | ∃ t ∈ T,
      ∃ (φ₀ : (Fin n → ℝ) → ℝ) (hφ₀ : ContDiff ℝ ∞ φ₀) (hφ₀c : HasCompactSupport φ₀)
        (hφ₀Ω : tsupport φ₀ ⊆ (Ω : Set (Fin n → ℝ))), γ = sliceMeasure Q Ω t φ₀ hφ₀ hφ₀c hφ₀Ω}
    (∀ (Q : Problem) (γ : SignedMeasure ↥(Q.carrier Ω)), γ ∈ S Q → IsEnergyMeasure Q Ω hΩb p γ) ∧
      (∀ (γ : SignedMeasure ↥(P.carrier Ω)), γ ∈ S P → SignedMeasure.totalVariation γ ⟂ₘ ϑ₀) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  dsimp only
  constructor
  · intro Q γ hγ
    let Bound (μ : SignedMeasure ↥(Q.carrier Ω)) : Prop :=
      ∃ C : ℝ, ∀ (φ : (Fin n → ℝ) → ℝ) (w : SobolevSpace Ω p), ContDiff ℝ ∞ φ →
        w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
        (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
          (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
        |∫ᵛ x : Q.carrier Ω, φ (x : Fin n → ℝ) ∂<•μ| ≤ C * ‖w‖
    have hBound : Bound γ := by
      induction hγ using Submodule.span_induction with
      | mem μ hμ =>
        obtain ⟨t, _, φ₀, hφ₀, hφ₀c, hφ₀Ω, rfl⟩ := hμ
        exact slice_energy_bound Q Ω hΩb p t hφ₀ hφ₀c hφ₀Ω
      | zero =>
        exact ⟨0, fun _ _ _ _ _ => by simp⟩
      | add μ ν _ _ hμ hν =>
        obtain ⟨C, hC⟩ := hμ
        obtain ⟨D, hD⟩ := hν
        refine ⟨C + D, fun φ w hφ hv hg => ?_⟩
        rw [VectorMeasure.integral_add_vectorMeasure
          (integrable_smooth_carrier Q Ω hΩb μ hφ.continuous)
          (integrable_smooth_carrier Q Ω hΩb ν hφ.continuous), add_mul]
        exact (abs_add_le _ _).trans (add_le_add (hC φ w hφ hv hg) (hD φ w hφ hv hg))
      | smul a μ _ hμ =>
        obtain ⟨C, hC⟩ := hμ
        refine ⟨|a| * C, fun φ w hφ hv hg => ?_⟩
        rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC φ w hφ hv hg) (abs_nonneg _)
    obtain ⟨C, hC⟩ := hBound
    refine ⟨C, fun φ htest => ?_⟩
    have hφ : ContDiff ℝ ∞ φ := by
      cases Q
      · exact htest.1
      · exact htest
    obtain ⟨w, hv, hg⟩ := exists_sobolev_smooth (p := p) hΩb hφ
    exact ⟨w, hv, integrable_smooth_carrier Q Ω hΩb γ hφ.continuous, hC φ w hφ hv hg⟩
  · intro γ hγ
    induction hγ using Submodule.span_induction with
    | mem μ hμ =>
      obtain ⟨t, ht, φ₀, hφ₀, hφ₀c, hφ₀Ω, rfl⟩ := hμ
      exact slice_mutuallySingular P Ω ϑ₀ t (hT t ht) hφ₀ hφ₀c hφ₀Ω
    | zero =>
      rw [SignedMeasure.totalVariation_zero]
      exact Measure.MutuallySingular.zero_left
    | add μ ν _ _ hμ hν =>
      simp only [SignedMeasure.totalVariation_eq_variation] at hμ hν ⊢
      exact (hμ.add_left hν).mono VectorMeasure.variation_add_le le_rfl
    | smul a μ _ hμ =>
      simp only [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_smul] at hμ ⊢
      exact hμ.mono_ac (Measure.AbsolutelyContinuous.smul_left .rfl _) .rfl

end PLaplace.Paper

end
